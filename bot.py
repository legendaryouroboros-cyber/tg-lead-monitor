#!/usr/bin/env python3
"""
Пассивный мониторинг Telegram-чатов по ключевым словам.
Несколько Telegram-аккаунтов, несколько бизнесов (свои ключи, минус-слова, чаты и почты).
Сервис только читает входящие сообщения и ничего не отправляет в Telegram.

Запуск мониторинга:   python bot.py
Авторизация аккаунта: python bot.py --login <имя_аккаунта>
Вход по QR (если код не приходит): python bot.py --login-qr <имя_аккаунта>
"""
import argparse
import asyncio
import json
import logging
import os
import re
import smtplib
import ssl
import sys
import time
import webbrowser
from collections import OrderedDict, deque
from dataclasses import dataclass
from email.message import EmailMessage
from email.utils import formatdate, make_msgid
from pathlib import Path
from zoneinfo import ZoneInfo

from dotenv import load_dotenv
from telethon import TelegramClient, events
from telethon.errors import AuthKeyUnregisteredError, PasswordHashInvalidError, SessionPasswordNeededError
from telethon.tl.types import Channel

load_dotenv()

BASE = Path(__file__).resolve().parent
DATA_DIR = BASE / "data"
CONFIG_PATH = Path(os.getenv("CONFIG_PATH", BASE / "config" / "keywords.json"))
TZ = ZoneInfo(os.getenv("TZ", "UTC"))

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
logging.getLogger("telethon").setLevel(logging.WARNING)
log = logging.getLogger("tg-monitor")


# ───────────────────────── утилиты ─────────────────────────

def norm(text: str) -> str:
    """Нижний регистр, ё -> е, схлопывание пробелов."""
    return re.sub(r"\s+", " ", text.lower().replace("ё", "е")).strip()


def compile_phrases(phrases):
    """
    Фразы -> [(исходная_строка, regex)].
    Поиск по границам слов. Звёздочка в конце слова = любое окончание:
    «ремонт*» найдёт «ремонт», «ремонта», «ремонтом»; «натяжн* потол*» найдёт «натяжные потолки».
    """
    out = []
    for raw in phrases:
        p = norm(str(raw))
        if not p:
            continue
        parts = []
        for w in p.split(" "):
            if w.endswith("*"):
                w = w.rstrip("*")
                if not w:
                    continue
                parts.append(re.escape(w) + r"\w*")
            else:
                parts.append(re.escape(w))
        if not parts:
            continue
        out.append((str(raw), re.compile(r"(?<!\w)" + r"\s+".join(parts) + r"(?!\w)")))
    return out


def norm_id(n) -> int:
    """-1001234567890 / 1234567890 -> 1234567890 (убирает префикс -100)."""
    s = str(abs(int(n)))
    if s.startswith("100") and len(s) >= 13:
        s = s[3:]
    return int(s)


def parse_chat_specs(items, where=""):
    """@username, ссылка t.me/username или числовой ID -> (set ID, set username)."""
    ids, names = set(), set()
    for it in items or []:
        s = str(it).strip()
        if re.fullmatch(r"-?\d+", s):
            ids.add(norm_id(s))
            continue
        m = re.match(r"(?:https?://)?(?:t|telegram)\.me/([A-Za-z0-9_]{4,})", s)
        if m and m.group(1).lower() not in ("c", "joinchat"):
            names.add(m.group(1).lower())
            continue
        if s.startswith("@") and len(s) > 1:
            names.add(s[1:].lower())
            continue
        log.warning("%s: не удалось разобрать чат «%s» (для приватных чатов укажите числовой ID)", where, s)
    return ids, names


def chat_usernames(chat) -> set:
    names = set()
    u = getattr(chat, "username", None)
    if u:
        names.add(u.lower())
    for x in getattr(chat, "usernames", None) or []:
        if getattr(x, "active", True) and getattr(x, "username", None):
            names.add(x.username.lower())
    return names


def describe_sender(s) -> str:
    if s is None:
        return "неизвестен (анонимный админ или скрытый отправитель)"
    name = " ".join(filter(None, [getattr(s, "first_name", None), getattr(s, "last_name", None)]))
    name = name or getattr(s, "title", None) or "без имени"
    parts = [name]
    if getattr(s, "username", None):
        parts.append(f"@{s.username}")
    parts.append(f"ID {s.id}")
    return ", ".join(parts)


def build_link(chat, cid: int, msg):
    """Ссылка на сообщение (с учётом топиков форума) или None, если для чата её не существует."""
    if not isinstance(chat, Channel):  # старые мини-группы ссылок не имеют
        return None
    topic = None
    rt = getattr(msg, "reply_to", None)
    if rt is not None and getattr(rt, "forum_topic", False):
        topic = getattr(rt, "reply_to_top_id", None) or getattr(rt, "reply_to_msg_id", None)
    names = sorted(chat_usernames(chat))
    base = f"https://t.me/{getattr(chat, 'username', None) or names[0]}" if names else f"https://t.me/c/{cid}"
    return f"{base}/{topic}/{msg.id}" if topic else f"{base}/{msg.id}"


class Dedup:
    """Кэш обработанных сообщений с ограничением по размеру и времени."""

    def __init__(self, limit=50000, ttl=24 * 3600):
        self.limit, self.ttl, self._d = limit, ttl, OrderedDict()

    def seen(self, key) -> bool:
        now = time.monotonic()
        while self._d:
            _, t = next(iter(self._d.items()))
            if now - t > self.ttl or len(self._d) > self.limit:
                self._d.popitem(last=False)
            else:
                break
        if key in self._d:
            return True
        self._d[key] = now
        return False


GLOBAL = "__global__"


class RateLimiter:
    """Лимиты на письма: по каждому бизнесу (письма) и общий (получатели, как считает Gmail).
    0 = без лимита. Лиды сверх лимита пропускаются, а в следующее письмо добавляется пометка."""

    def __init__(self):
        self._hour, self._day, self.skipped = {}, {}, {}

    def _get(self, key, now):
        h = self._hour.setdefault(key, deque())
        d = self._day.setdefault(key, deque())
        while h and now - h[0] > 3600:
            h.popleft()
        while d and now - d[0] > 86400:
            d.popleft()
        return h, d

    def check(self, name, per_hour, per_day, g_hour, g_day, recipients=1):
        """None, если письмо можно отправлять (и оно учтено), иначе причина отказа."""
        now = time.monotonic()
        scopes = ((name, per_hour, per_day, 1, "лимит бизнеса"),
                  (GLOBAL, g_hour, g_day, recipients, "общий суточный лимит почты"))
        for key, ph, pd, w, label in scopes:
            h, d = self._get(key, now)
            if (ph and len(h) + w > ph) or (pd and len(d) + w > pd):
                self.skipped[name] = self.skipped.get(name, 0) + 1
                return label
        for key, _, _, w, _ in scopes:
            h, d = self._get(key, now)
            h.extend([now] * w)
            d.extend([now] * w)
        return None

    def take_skipped(self, name: str) -> int:
        return self.skipped.pop(name, 0)


# ───────────────────────── конфигурация ─────────────────────────

@dataclass
class Account:
    name: str
    session: str
    api_id_env: str = "TG_API_ID"
    api_hash_env: str = "TG_API_HASH"


@dataclass
class Business:
    name: str
    emails: list
    accounts: set  # None = все аккаунты
    mode: str
    target_ids: set
    target_names: set
    ignore_ids: set
    ignore_names: set
    include_channels: bool
    keywords: list
    stops: list
    max_per_hour: int = 0
    max_per_day: int = 0

    def in_scope(self, cid, names, is_group, is_channel) -> bool:
        if cid in self.ignore_ids or (names & self.ignore_names):
            return False
        if self.mode == "whitelist":
            return cid in self.target_ids or bool(names & self.target_names)
        if is_group:
            return True
        return self.include_channels and is_channel

    def match(self, text_norm):
        hits = [raw for raw, rx in self.keywords if rx.search(text_norm)]
        if not hits:
            return None
        if any(rx.search(text_norm) for _, rx in self.stops):
            return None
        return hits


class Config:
    def __init__(self, path: Path):
        self.path = path
        self.accounts, self.businesses = [], []
        self.send_delay_sec, self.smtp_timeout_sec = 5.0, 10.0
        self.global_per_hour, self.global_per_day = 0, 0
        self.mtime = 0.0
        self._last_check = 0.0
        self.load()

    def load(self):
        raw = json.loads(self.path.read_text(encoding="utf-8"))

        accounts = []
        for a in raw.get("accounts") or [{"name": "main"}]:
            name = a["name"]
            accounts.append(Account(
                name=name,
                session=a.get("session", name),
                api_id_env=a.get("api_id_env", "TG_API_ID"),
                api_hash_env=a.get("api_hash_env", "TG_API_HASH"),
            ))
        acc_names = {a.name for a in accounts}

        lim = raw.get("limits") or {}
        send_delay = max(0.0, float(lim.get("send_delay_sec", 5)))      # пауза между письмами
        smtp_timeout = max(1.0, float(lim.get("smtp_timeout_sec", 10)))  # тайм-аут соединения с SMTP
        g_hour = int(lim.get("max_per_hour", 0))
        glob_hour = int(lim.get("global_max_per_hour", 0))  # все бизнесы вместе, по получателям
        glob_day = int(lim.get("global_max_per_day", 0))
        g_day = int(lim.get("max_per_day", 0))

        businesses = []
        for b in raw.get("businesses") or []:
            name = b["name"]
            emails = b.get("email_to") or []
            if isinstance(emails, str):
                emails = [emails]
            if not emails:
                raise ValueError(f"У бизнеса «{name}» не указан email_to")
            acc = b.get("accounts")
            if acc is not None:
                unknown = set(acc) - acc_names
                if unknown:
                    raise ValueError(f"Бизнес «{name}»: неизвестные аккаунты {sorted(unknown)}")
                acc = set(acc)
            mode = b.get("mode", "all_groups")
            if mode not in ("all_groups", "whitelist"):
                raise ValueError(f"Бизнес «{name}»: mode должен быть all_groups или whitelist")
            t_ids, t_names = parse_chat_specs(b.get("target_chats"), name)
            i_ids, i_names = parse_chat_specs(b.get("ignore_chats"), name)
            if mode == "whitelist" and not (t_ids or t_names):
                log.warning("Бизнес «%s»: whitelist пуст, письма приходить не будут", name)
            keywords = compile_phrases(b.get("keywords") or [])
            if not keywords:
                raise ValueError(f"Бизнес «{name}»: пустой список keywords")
            bl = b.get("limits") or {}
            max_h = int(bl.get("max_per_hour", g_hour))
            max_d = int(bl.get("max_per_day", g_day))
            if b.get("enabled", True):
                businesses.append(Business(
                    name=name, emails=emails, accounts=acc, mode=mode,
                    target_ids=t_ids, target_names=t_names,
                    ignore_ids=i_ids, ignore_names=i_names,
                    include_channels=bool(b.get("include_channels", False)),
                    keywords=keywords, stops=compile_phrases(b.get("stop_words") or []),
                    max_per_hour=max_h, max_per_day=max_d,
                ))
        if not businesses:
            raise ValueError("В конфиге нет ни одного активного бизнеса")

        self.accounts, self.businesses = accounts, businesses
        self.send_delay_sec, self.smtp_timeout_sec = send_delay, smtp_timeout
        self.global_per_hour, self.global_per_day = glob_hour, glob_day
        self.mtime = self.path.stat().st_mtime

    def maybe_reload(self):
        """Горячая перезагрузка: перечитывает файл, если он изменился (проверка раз в 2 сек)."""
        now = time.monotonic()
        if now - self._last_check < 2:
            return
        self._last_check = now
        try:
            m = self.path.stat().st_mtime
        except OSError:
            return
        if m == self.mtime:
            return
        old_accounts = self.accounts
        try:
            self.load()
            self.accounts = old_accounts  # список аккаунтов применяется только после рестарта
            log.info("Конфиг перечитан: бизнесов активно %d", len(self.businesses))
        except Exception as e:
            self.mtime = m
            log.error("Ошибка в %s, оставлен прежний конфиг: %s", self.path.name, e)


# ───────────────────────── почта ─────────────────────────

@dataclass
class Mail:
    to: list
    subject: str
    body: str


def send_sync(mail: Mail, timeout: float = 30.0):
    host = os.environ["SMTP_HOST"]
    port = int(os.getenv("SMTP_PORT", "465"))
    user = os.getenv("SMTP_USER")
    password = os.getenv("SMTP_PASSWORD")
    sender = os.getenv("EMAIL_FROM") or user

    msg = EmailMessage()
    msg["From"] = sender
    msg["To"] = ", ".join(mail.to)
    msg["Subject"] = " ".join(mail.subject.split())  # без переводов строк в заголовке
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid(domain=sender.split("@")[-1])
    msg.set_content(mail.body)

    ctx = ssl.create_default_context()
    if port == 465:
        with smtplib.SMTP_SSL(host, port, timeout=timeout, context=ctx) as s:
            if user:
                s.login(user, password)
            s.send_message(msg)
    else:
        with smtplib.SMTP(host, port, timeout=timeout) as s:
            s.starttls(context=ctx)
            if user:
                s.login(user, password)
            s.send_message(msg)


def is_quota_error(e: Exception) -> bool:
    t = str(e).lower()
    return any(x in t for x in ("5.4.5", "daily user sending", "sending limit", "quota"))


async def mail_worker(queue: asyncio.Queue, cfg: Config):
    while True:
        mail = await queue.get()
        try:
            attempt, quota_waits = 0, 0
            while attempt < 5:
                try:
                    await asyncio.to_thread(send_sync, mail, cfg.smtp_timeout_sec)
                    log.info("Письмо отправлено: %s -> %s", mail.subject, ", ".join(mail.to))
                    break
                except Exception as e:
                    if is_quota_error(e) and quota_waits < 3:
                        quota_waits += 1
                        log.error("Почта: превышена квота отправки (%s). Пауза 1 час, письма в очереди сохраняются", e)
                        await asyncio.sleep(3600)
                        continue
                    attempt += 1
                    log.error("SMTP, попытка %d/5: %s", attempt, e)
                    await asyncio.sleep(min(60, 5 * attempt))
            else:
                log.error("Письмо не отправлено: %s", mail.subject)
        finally:
            queue.task_done()
        await asyncio.sleep(cfg.send_delay_sec)  # пауза между письмами


# ───────────────────────── обработка сообщений ─────────────────────────

def make_handler(acc: Account, cfg: Config, queue: asyncio.Queue, dedup: Dedup, limiter: RateLimiter):
    async def process(event):
        cfg.maybe_reload()
        msg = event.message
        if msg.action is not None:  # служебные события
            return
        text = msg.message or ""  # текст или подпись к медиа
        if not text.strip():
            return
        if not (event.is_group or event.is_channel):  # личные переписки не читаем
            return

        businesses = [b for b in cfg.businesses if b.accounts is None or acc.name in b.accounts]
        text_n = norm(text)
        candidates = [(b, h) for b in businesses if (h := b.match(text_n))]
        if not candidates:
            return

        chat = await event.get_chat()
        if chat is None:
            return
        cid = norm_id(event.chat_id)
        names = chat_usernames(chat)

        targets = []
        for b, hits in candidates:
            if not b.in_scope(cid, names, event.is_group, event.is_channel):
                continue
            if dedup.seen((b.name, cid, msg.id)):  # в т.ч. если чат есть у нескольких аккаунтов
                continue
            reason = limiter.check(b.name, b.max_per_hour, b.max_per_day,
                                   cfg.global_per_hour, cfg.global_per_day, len(b.emails))
            if reason:
                if limiter.skipped.get(b.name) == 1:  # пишем в лог один раз за серию
                    log.warning("Сработал %s (бизнес «%s»), лиды пропускаются", reason, b.name)
                continue
            targets.append((b, hits))
        if not targets:
            return

        try:
            sender = await event.get_sender()
        except Exception:
            sender = None

        title = getattr(chat, "title", None) or str(cid)
        chat_ref = f"@{sorted(names)[0]}" if names else "приватный"
        when = msg.date.astimezone(TZ).strftime("%d.%m.%Y %H:%M:%S")
        link = build_link(chat, cid, msg) or "недоступна для этого типа чата"

        for b, hits in targets:
            body = (
                f"Бизнес: {b.name}\n"
                f"Чат: {title} ({chat_ref}, ID {event.chat_id})\n"
                f"Автор: {describe_sender(sender)}\n"
                f"Время: {when} ({TZ.key})\n"
                f"Сработавшие ключи: {', '.join(hits)}\n"
                f"Аккаунт: {acc.name}\n\n"
                f"Текст сообщения:\n{text}\n\n"
                f"Ссылка: {link}\n"
            )
            skipped = limiter.take_skipped(b.name)
            if skipped:
                body = f"⚠ С прошлого письма пропущено из-за лимита лидов: {skipped}\n\n" + body
            queue.put_nowait(Mail(
                to=b.emails,
                subject=f"[TG Лид · {b.name}] {title} — {hits[0]}",
                body=body,
            ))
            log.info("[%s] лид для «%s»: %s / %s", acc.name, b.name, title, hits)

    async def handler(event):
        try:
            await process(event)
        except Exception:
            log.exception("[%s] ошибка обработки сообщения", acc.name)

    return handler


def make_client(acc: Account) -> TelegramClient:
    api_id = int(os.environ[acc.api_id_env])
    api_hash = os.environ[acc.api_hash_env]
    return TelegramClient(
        str(DATA_DIR / acc.session), api_id, api_hash,
        connection_retries=-1, retry_delay=5,
    )


async def run_account(acc: Account, cfg: Config, queue: asyncio.Queue, dedup: Dedup, limiter: RateLimiter):
    while True:
        client = make_client(acc)
        try:
            await client.connect()
            if not await client.is_user_authorized():
                log.error(
                    "[%s] нет авторизации. Выполните: docker compose run --rm tg-monitor python bot.py --login %s",
                    acc.name, acc.name,
                )
                return
            dialogs = await client.get_dialogs()  # однократный кэш чатов
            log.info("[%s] подключён, диалогов загружено: %d", acc.name, len(dialogs))
            client.add_event_handler(make_handler(acc, cfg, queue, dedup, limiter), events.NewMessage(incoming=True))
            await client.run_until_disconnected()
            log.warning("[%s] соединение закрыто, переподключение", acc.name)
        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("[%s] сбой, повтор через 30 сек", acc.name)
        finally:
            try:
                await client.disconnect()
            except Exception:
                pass
        await asyncio.sleep(30)


async def login(name: str):
    cfg = Config(CONFIG_PATH)
    acc = next((a for a in cfg.accounts if a.name == name), None)
    if acc is None:
        sys.exit(f"Аккаунт «{name}» не найден в конфиге. Есть: {[a.name for a in cfg.accounts]}")
    client = make_client(acc)
    await client.start(password=lambda: input("Облачный пароль (2FA, вводится открыто): ").strip())  # телефон, код, 2FA
    me = await client.get_me()
    print(f"Готово: аккаунт «{name}» авторизован как {me.first_name} (id {me.id}). Сессия: data/{acc.session}.session")
    await client.disconnect()


async def ask_password(client, attempts: int = 3) -> bool:
    """Запрос облачного пароля (2FA) с несколькими попытками. Ввод не отображается."""
    for _ in range(attempts):
        pw = input("Облачный пароль (2FA, вводится открыто): ").strip()
        try:
            await client.sign_in(password=pw)
            return True
        except PasswordHashInvalidError:
            print("Неверный пароль, попробуйте ещё раз.")
    return False


def show_qr(url: str, html_path: Path):
    """Рисует QR на месте в терминале и в HTML-странице (она сама перезагружается каждые 2 сек)."""
    import qrcode
    from qrcode.image.svg import SvgPathImage

    q = qrcode.QRCode(border=2)
    q.add_data(url)
    q.make(fit=True)
    svg = q.make_image(image_factory=SvgPathImage).to_string().decode("utf-8")
    svg = svg[svg.find("<svg"):]
    html = (
        '<!doctype html><meta charset="utf-8"><meta http-equiv="refresh" content="2">'
        "<title>Вход в Telegram</title>"
        "<style>body{margin:0;min-height:100vh;display:flex;flex-direction:column;align-items:center;"
        "justify-content:center;background:#fff;font-family:sans-serif;color:#222}"
        "svg{width:min(80vmin,520px);height:auto}</style>"
        f"{svg}<p>Telegram на телефоне: Настройки → Устройства → Подключить устройство</p>"
    )
    tmp = html_path.with_suffix(".tmp")
    tmp.write_text(html, encoding="utf-8")
    tmp.replace(html_path)  # атомарно, чтобы браузер не прочитал половину файла

    os.system("cls" if os.name == "nt" else "clear")
    print("Сканируйте QR (он также открыт в браузере и обновляется сам).")
    print("Telegram: Настройки -> Устройства -> Подключить устройство\n")
    q.print_ascii(invert=True)


async def login_qr(name: str):
    """Вход по QR. Если файл сессии повреждён (AuthKeyUnregistered), пересоздаёт его и пробует ещё раз."""
    cfg = Config(CONFIG_PATH)
    acc = next((a for a in cfg.accounts if a.name == name), None)
    if acc is None:
        sys.exit(f"Аккаунт «{name}» не найден в конфиге. Есть: {[a.name for a in cfg.accounts]}")
    for attempt in (1, 2):
        try:
            await login_qr_once(acc)
            return
        except AuthKeyUnregisteredError:
            if attempt == 2:
                sys.exit("Telegram снова отклонил ключ сессии. Подождите 10-15 минут и запустите команду заново.")
            print("\nСессия повреждена (Telegram её не узнаёт), создаю заново, повтор...\n")
            for f in DATA_DIR.glob(f"{acc.session}.session*"):
                f.unlink(missing_ok=True)


async def login_qr_once(acc: Account):
    """Вход по QR: Telegram на телефоне -> Настройки -> Устройства -> Подключить устройство."""
    name = acc.name
    client = make_client(acc)
    await client.connect()
    try:
        if await client.is_user_authorized():
            print(f"Аккаунт «{name}» уже авторизован.")
            return
        try:
            qr = await client.qr_login()
        except SessionPasswordNeededError:
            # QR уже был подтверждён с телефона раньше, осталось ввести облачный пароль
            if not await ask_password(client):
                sys.exit("Пароль не подошёл. Запустите команду заново.")
        else:
            html_path = DATA_DIR / "qr_login.html"
            opened = False
            try:
                while True:
                    show_qr(qr.url, html_path)
                    if not opened:
                        opened = True
                        try:
                            webbrowser.open(html_path.resolve().as_uri())
                        except Exception:
                            pass
                    try:
                        await qr.wait(20)  # обновляем заранее, пока старый QR ещё не протух
                        break
                    except asyncio.TimeoutError:
                        await qr.recreate()
                    except SessionPasswordNeededError:
                        if not await ask_password(client):
                            sys.exit("Пароль не подошёл. Запустите команду заново.")
                        break
            finally:
                html_path.unlink(missing_ok=True)  # внутри токен входа, не оставляем на диске
        me = await client.get_me()
        print(f"Готово: аккаунт «{name}» авторизован как {me.first_name} (id {me.id}). Сессия: data/{acc.session}.session")
    finally:
        await client.disconnect()


async def amain():
    cfg = Config(CONFIG_PATH)
    log.info("Аккаунтов: %d, бизнесов: %d", len(cfg.accounts), len(cfg.businesses))
    queue, dedup, limiter = asyncio.Queue(), Dedup(), RateLimiter()
    workers = [asyncio.create_task(mail_worker(queue, cfg))]  # один воркер = пауза между письмами общая
    await asyncio.gather(*(run_account(a, cfg, queue, dedup, limiter) for a in cfg.accounts))
    for w in workers:
        w.cancel()
    log.error("Ни один аккаунт не запущен, выход")
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--login", metavar="ACCOUNT", help="интерактивная авторизация аккаунта (код)")
    ap.add_argument("--login-qr", metavar="ACCOUNT", help="авторизация аккаунта по QR-коду")
    args = ap.parse_args()
    DATA_DIR.mkdir(exist_ok=True)
    if args.login_qr:
        asyncio.run(login_qr(args.login_qr))
    elif args.login:
        asyncio.run(login(args.login))
    else:
        asyncio.run(amain())


if __name__ == "__main__":
    main()
