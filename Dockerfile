FROM python:3.11-slim

ENV PYTHONUNBUFFERED=1 \
    PYTHONDONTWRITEBYTECODE=1

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

# .env, data/ и config/ в образ не копируются: подключаются при запуске
COPY bot.py .

CMD ["python", "bot.py"]
