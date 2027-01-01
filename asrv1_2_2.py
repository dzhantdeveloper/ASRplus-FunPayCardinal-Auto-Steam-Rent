"""ASR+ для FunPay Cardinal, Python 3.11+.

Совместимость с Cardinal 0.1.18.2 и прежними событиями заказов.
Обновление с 1.2.1 или предыдущей сборки 1.2.2
    Удаление через Cardinal останавливает ASR+ и оставляет данные в storage/plugins/asrplus.
    Не удаляйте эту папку и secret.key. После замены файла перезапустите Cardinal.
    Оставьте в plugins только одну версию ASR+. Запустите Cardinal и откройте /asr.
    Основные зависимости устанавливаются до загрузки плагина. Ошибки этого этапа
    видны в журнале Cardinal. Playwright и Chromium проверяются в фоне.
    На Debian/Ubuntu системные пакеты устанавливаются только с уже имеющимися
    правами root. Плагин не запрашивает sudo и не отключает проверку TLS.
    Храните резервную копию отдельно от сервера и не пересылайте секреты в общий чат.
"""
from __future__ import annotations

import json
import math
from copy import deepcopy
import logging
import os
import time
import asyncio
import threading
import secrets
import string
import base64
import hmac
import struct
import sys
import subprocess
import importlib.util
import sysconfig
import tempfile
import urllib.parse
import html as _html
import re
from collections import UserList, defaultdict
from dataclasses import dataclass, field
from decimal import Decimal, InvalidOperation
from datetime import datetime, timedelta
from hashlib import sha1
from typing import Any, ClassVar, Dict, List, Optional, Set, Tuple

VERSION = "1.2.2"
logger = logging.getLogger("FPC.ASRplus")


class SetupError(RuntimeError):
    """Сообщение для администратора без вывода pip, токенов и URL прокси."""


def _can_install_system() -> bool:
    return (sys.platform.startswith("linux") and os.geteuid() == 0
            and os.path.isfile("/usr/bin/apt-get") and os.path.isfile("/etc/debian_version"))


_vendor_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "storage", "plugins",
                                        "asrplus", f"packages-{sys.implementation.cache_tag}"))
if os.path.isdir(_vendor_dir) and _vendor_dir not in sys.path:
    sys.path.append(_vendor_dir)


def _install_step(label, *args, timeout=300):
    logger.info("[ASRplus] %s", label)
    env = dict(os.environ, DEBIAN_FRONTEND="noninteractive", PIP_NO_INPUT="1")
    if args[0] == sys.executable and os.path.isdir(_vendor_dir):
        env["PYTHONPATH"] = os.pathsep.join(filter(None, (env.get("PYTHONPATH"), _vendor_dir)))
    try:
        result = subprocess.run(
            list(args), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=timeout, check=False,
            env=env,
        )
    except subprocess.TimeoutExpired as exc:
        raise SetupError(f"{label} — превышено время ожидания ({timeout} с).") from exc
    except OSError as exc:
        raise SetupError(f"{label} — не удалось запустить команду ({exc.errno}).") from exc
    if result.returncode:
        output = result.stdout.lower()
        hints = (
            (b"externally-managed", "Используйте виртуальное окружение Cardinal."),
            (b"no space left", "Освободите место на диске."),
            (b"permission denied", "Проверьте права пользователя Cardinal."),
            (b"could not get lock", "Дождитесь окончания другого обновления."),
            (b"certificate verify failed", "Проверьте сертификаты и часы сервера."),
            (b"no matching distribution", "Проверьте версию Python и доступ к репозиторию."),
        )
        hint = next((msg for key, msg in hints if key in output), "Проверьте сеть и права установки.")
        raise SetupError(f"{label} — код {result.returncode}. {hint}")
    importlib.invalidate_caches()


def _has_module(name):
    try:
        return name in sys.modules or importlib.util.find_spec(name) is not None
    except (ImportError, ValueError):
        return False


def _ensure_pip():
    if _has_module("pip"):
        return
    try:
        _install_step("Установка pip", sys.executable, "-m", "ensurepip")
    except SetupError:
        if not _can_install_system() or sys.prefix != sys.base_prefix:
            raise SetupError("Нужен pip в окружении Cardinal. Автоустановка недоступна.")
        _install_step("Обновление индекса apt", "/usr/bin/apt-get", "update")
        _install_step("Установка python3-pip", "/usr/bin/apt-get", "install", "-y", "python3-pip")
    if not _has_module("pip"):
        raise SetupError("Установите pip именно в окружение Python, где запущен Cardinal.")


def _ensure_packages(*names):
    missing = [name for name in names if not _has_module(name)]
    if not missing:
        return
    _ensure_pip()
    options = []
    # При системном Python отдельный каталог сохраняет пакеты ОС без изменений.
    managed = os.path.join(sysconfig.get_path("stdlib"), "EXTERNALLY-MANAGED")
    if sys.prefix == sys.base_prefix and os.path.isfile(managed):
        os.makedirs(_vendor_dir, mode=0o700, exist_ok=True)
        options = ["--target", _vendor_dir]
        if _vendor_dir not in sys.path:
            sys.path.append(_vendor_dir)
    _install_step("Установка " + ", ".join(missing), sys.executable, "-m", "pip",
                  "install", "--disable-pip-version-check", *options, *missing)
    if any(not _has_module(name) for name in missing):
        raise SetupError("После установки перезапустите Cardinal для подключения новых библиотек.")


# До регистрации плагина нужны только зависимости верхнего уровня.
_ensure_packages("aiohttp", "pytz", "pysteamauth", "rsa", "requests", "yarl",
                 "pydantic", "cryptography", "urllib3")

import aiohttp
import rsa
from pytz import timezone
from pydantic import BaseModel, Field
from pysteamauth.auth import Steam as _BaseSteam
from yarl import URL as YarlURL
from cardinal import Cardinal
from FunPayAPI.common.enums import OrderStatuses, MessageTypes
from tg_bot import CBT as _CBT
from telebot.types import InlineKeyboardMarkup as K, InlineKeyboardButton as B
from cryptography.fernet import Fernet, InvalidToken

NAME = "ASR+"
CREDITS = "@DzhantDev"
DESCRIPTION = "Почасовая аренда аккаунтов Steam, управление лотами через /asr"
UUID = "d12da53a-391f-416c-b49c-d57f697f9208"
SETTINGS_PAGE = True

PAGE_SIZE = 8
MAX_ORDERS_STORED = 500
MAX_PROCESSED_IDS = 1000
ORDERS_MAX_AGE_DAYS = 14


def _hours_word(n: float) -> str:
    n_int = int(n)
    if n != n_int:
        return "часа"
    mod10 = n_int % 10
    mod100 = n_int % 100
    if mod100 in range(11, 20):
        return "часов"
    if mod10 == 1:
        return "час"
    if mod10 in (2, 3, 4):
        return "часа"
    return "часов"
try:
    MOSCOW_TZ = timezone('Europe/Moscow')
except Exception:
    MOSCOW_TZ = timezone('UTC')

ICON_STATUS = {"FREE": "🟢", "ACTIVE": "👤", "BUSY": "⏳", "ERROR": "❌", "FROZEN": "⏸"}

CODE_COOLDOWN = 5.0
SELLER_CALL_COOLDOWN = 60.0
PASSWORD_CHANGE_TIMEOUT = 180
ONE_STAR_REFUND_WINDOW_SECONDS = 900

class SteamEmailVerificationRequired(Exception):
    pass

FUNPAY_LOT_URL = "https://funpay.com/lots/offer?id={lot_id}"

FUNPAY_ORDER_URL = "https://funpay.com/orders/{}/"
FUNPAY_CHAT_URL = "https://funpay.com/chat/?node={}"

_CMD_CODE = frozenset(("!steamguard", "!code", "/code", "!код", "/код", "код", "code"))
_CMD_TIME = frozenset(("!time", "/time", "!время", "/время", "время", "time"))
_CMD_EXTEND = frozenset(("!extend", "/extend", "!продлить", "/продлить", "продлить", "extend"))
_CMD_STOCK = frozenset(("!stock", "/stock", "!наличие", "/наличие", "наличие", "stock"))
_CMD_ACCOUNT = frozenset(("!аккаунт", "/аккаунт", "!account", "/account", "аккаунт"))
_CMD_SELLER = frozenset(("!продавец", "/продавец", "продавец", "!seller", "/seller", "seller"))
_CMD_HELP = frozenset(("!команды", "/команды", "команды", "!commands", "/commands", "commands", "!помощь", "/помощь", "помощь", "!help", "/help", "help"))

BUYER_COMMANDS_TEXT = (
    "▸  !код       — получить Steam Guard код\n"
    "▸  !время     — сколько времени осталось\n"
    "▸  !продлить  — продлить аренду\n"
    "▸  !аккаунт   — повторно получить логин/пароль\n"
    "▸  !наличие   — узнать, что есть в наличии\n"
    "▸  !продавец  — позвать продавца"
)

def _safe_err(e: Exception) -> str:
    text = str(e)
    text = re.sub(r'<[^>]+>', '', text)
    text = _html.escape(text)
    return text[:300]

def _classify_error(e: Exception) -> Tuple[str, str, bool]:
    msg = str(e) or ""
    low = msg.lower()
    name = type(e).__name__

    if isinstance(e, SteamEmailVerificationRequired):
        return "EMAIL_CONFIRM", "Steam требует подтверждение через почту — автосмена пароля невозможна, нужна ручная смена", False
    if isinstance(e, ValueError) and ("отсутствует" in low or "mafile" in low):
        return "MAFILE_INVALID", f"В maFile аккаунта не хватает обязательных данных: {msg}", False
    if "неверный пароль" in low:
        return "WRONG_PASSWORD", "Указан неверный текущий пароль от аккаунта Steam — сохранённый пароль устарел", False
    if "mobile confirmation" in low:
        return "MOBILE_CONFIRM_FAILED", "Steam не принял подтверждение через Steam Guard Mobile (неверный identity_secret либо конфликт устройств)", False
    if "steam login failed" in low:
        return "LOGIN_FAILED", "Не удалось авторизоваться в Steam (временный сбой входа/rate-limit — обычно проходит при повторе)", True
    if "rsa key" in low:
        return "RSA_MISSING", "Steam не выдал RSA-ключ для входа — аккаунт может быть временно заблокирован или требует доп. проверки", True
    if "wizard params" in low:
        return "NO_WIZARD", "Steam не выдал параметры восстановления пароля (временный сбой либо требуется email-подтверждение)", True
    if "sessionid" in low:
        return "NO_SESSION", "Не удалось получить сессию Steam (сервис недоступен либо забанен IP-адрес бота)", True
    if "poll confirmation timed out" in low or "poll recovery" in low:
        return "POLL_TIMEOUT", "Не дождались подтверждения в мобильном приложении Steam Guard (истекло время ожидания)", True
    if "verifycode" in low or ("verify" in low and "code" in low):
        return "VERIFY_CODE_FAILED", "Steam отклонил код подтверждения при смене пароля", True
    if "changepassword" in low:
        return "CHANGE_REJECTED", "Steam отклонил запрос на смену пароля", True
    if "jsondecodeerror" in low or ("json" in low and "decode" in low):
        return "BAD_RESPONSE", "Steam вернул некорректный/повреждённый ответ (похоже на капчу или антибот-защиту)", True
    if "html response" in low:
        return "HTML_RESPONSE", "Steam вернул HTML-страницу вместо ожидаемых данных (капча, антибот-защита или сбой сервиса Steam)", True
    if "cancelled" in low or name == "CancelledError":
        return "CANCELLED", "Операция была прервана по таймауту воркера", True
    if "timed out" in low or "timeout" in low or name in ("TimeoutError", "asyncio.TimeoutError"):
        return "TIMEOUT", "Превышено время ожидания ответа от Steam (таймаут)", True
    if any(k in low for k in ("connection", "connect", "network", "dns", "resolve")) or \
       name in ("ClientConnectorError", "ConnectionError", "ClientError", "ClientOSError"):
        return "NETWORK", "Проблема сети при обращении к серверам Steam (нет связи/сброс соединения)", True
    return "UNKNOWN", f"Неизвестная техническая ошибка ({name}): {_safe_err(e)}", True

def _now() -> datetime:
    return datetime.now(MOSCOW_TZ)

def _fmt(dt: datetime) -> str:
    return dt.strftime("%Y-%m-%d %H:%M:%S")

_DT_FMT = "%Y-%m-%d %H:%M:%S"

def _parse(s: str) -> datetime:
    try:
        return MOSCOW_TZ.localize(datetime.strptime(s, _DT_FMT))
    except Exception:
        return _now()

def _valid_rental_end(value, now):
    try:
        return MOSCOW_TZ.localize(datetime.strptime(value, _DT_FMT)) > now
    except (TypeError, ValueError):
        return False


def _ntag(tag: str) -> str:
    return tag.strip().lower()

# Служебная метка занимает отдельную строку. Идентификаторы прежних версий
# хранятся без # и по-прежнему распознаются внутри описания.
_CODE_RE = re.compile(r"A[0-9]{3,}(?:-E(?:[1-9][0-9]*)?)?")
_OLD_CODE_RE = re.compile(r"#(id[a-z0-9]{6})(?![\w-])", re.I | re.ASCII)
_RENT_RE = re.compile(r"rent\s*[:：]\s*[a-z0-9]{5}(?![a-z0-9])", re.I)
_KEEP = object()
_offer_locks = [threading.RLock() for _ in range(64)]


def _offer_lock(lid):
    return _offer_locks[hash(str(lid)) % len(_offer_locks)]


def _marker_text(value):
    if not value:
        return "—"
    value = str(value).strip().lstrip("#")
    return value if _CODE_RE.fullmatch(value) else "#" + _html.escape(value)


def _markers(desc):
    result = {m.lower() for m in _OLD_CODE_RE.findall(desc or "")}
    for line in (desc or "").splitlines():
        code = line.strip()
        if _CODE_RE.fullmatch(code):
            result.add(code.lower())
    return result


def _hours_value(raw):
    try:
        h = float(str(raw).strip().replace(",", "."))
    except (TypeError, ValueError, OverflowError):
        raise ValueError("Укажите число часов, например 1,5.") from None
    if not math.isfinite(h) or not 1 <= h * 3600 <= (datetime.max - _now().replace(tzinfo=None)).total_seconds():
        raise ValueError("Недопустимый срок аренды. Укажите число часов, например 1,5.")
    return h


def _offer_number(value):
    value = str(value or "").strip().lstrip("#")
    if not re.fullmatch(r"[1-9][0-9]{0,18}", value):
        raise ValueError("Нужен числовой ID лота FunPay.")
    return value


def _extract_lot_id(text: str) -> Optional[str]:
    if not text:
        return None
    s = text.strip()
    if re.fullmatch(r"#?[1-9][0-9]{0,18}", s):
        return s.lstrip("#")
    try:
        url = urllib.parse.urlsplit(s if "://" in s else "https://" + s)
    except ValueError:
        return None
    if url.hostname not in ("funpay.com", "www.funpay.com") or url.scheme not in ("https", "http"):
        return None
    if not re.fullmatch(r"/(?:(?:en|ru|uk)/)?lots/(?:offer|offerEdit)/?", url.path, re.I):
        return None
    ids = urllib.parse.parse_qs(url.query).get("id", [])
    return ids[0] if len(ids) == 1 and re.fullmatch(r"[1-9][0-9]{0,18}", ids[0]) else None


def _remaining_str(end: str) -> str:
    rem = (_parse(end) - _now()).total_seconds()
    if rem <= 0:
        return "Истекло"
    total_min = int(rem // 60)
    d, rem_min = divmod(total_min, 1440)
    h, m = divmod(rem_min, 60)
    parts = []
    if d:
        parts.append(f"{d}д")
    if h:
        parts.append(f"{h}ч")
    if m or not parts:
        parts.append(f"{m}м")
    return " ".join(parts)

def _gen_password(length: int = 20) -> str:
    alpha = string.ascii_letters + string.digits
    while True:
        pwd = ''.join(secrets.choice(alpha) for _ in range(length))
        if (any(c.isupper() for c in pwd) and any(c.islower() for c in pwd)
                and any(c.isdigit() for c in pwd)):
            return pwd

def _is_on(v: bool) -> str:
    return "🟢" if v else "🔴"

# Постоянные данные не зависят от имени файла плагина или его UUID.
_DATA_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "storage", "plugins", "asrplus"))


def _get_path(filename: str) -> str:
    return os.path.join(_DATA_DIR, f"{filename}.json" if "." not in filename else filename)

os.makedirs(_DATA_DIR, mode=0o700, exist_ok=True)

_SENSITIVE_FILES = {"accounts", "pwd_backups"}

def _get_or_create_key() -> bytes:
    key_path = _get_path("secret.key")
    if not os.path.exists(key_path):
        for name in _SENSITIVE_FILES:
            path = _get_path(name)
            if os.path.isfile(path):
                with open(path, "rb") as stream:
                    if not stream.read(1024).lstrip().startswith((b"{", b"[")):
                        raise RuntimeError("ASR+ требует исходный secret.key. Восстановите его из копии.")
        try:
            fd = os.open(key_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        except FileExistsError:
            pass
        else:
            with os.fdopen(fd, "wb") as stream:
                stream.write(Fernet.generate_key())
                stream.flush()
                os.fsync(stream.fileno())
    with open(key_path, "rb") as stream:
        return stream.read().strip()

_FERNET = Fernet(_get_or_create_key())

def _secure_chmod(path: str):
    try:
        os.chmod(path, 0o600)
    except Exception:
        pass

def _load_json(filename: str) -> Any:
    """Отличаем первый запуск от ошибки чтения. Не затираем повреждённые данные."""
    try:
        with open(_get_path(filename), "rb") as stream:
            raw = stream.read()
    except FileNotFoundError:
        return [] if filename == "accounts" else {}
    if filename in _SENSITIVE_FILES:
        if raw.lstrip().startswith((b"{", b"[")):
            logger.warning("[ASRplus] %s будет зашифрован при следующем сохранении", filename)
        else:
            try:
                raw = _FERNET.decrypt(raw)
            except InvalidToken as exc:
                raise RuntimeError(f"ASR+ не может прочитать {filename}.json. Проверьте secret.key и файл.") from exc
    try:
        data = json.loads(raw)
    except (ValueError, UnicodeError) as exc:
        raise RuntimeError(f"ASR+ не может прочитать {filename}.json. Проверьте резервную копию.") from exc
    if not isinstance(data, list if filename == "accounts" else dict):
        raise RuntimeError(f"Некорректный формат {filename}.json")
    return data

_file_lock = threading.Lock()

def _save_json(filename: str, data: Any):
    p = _get_path(filename)
    sensitive = filename in _SENSITIVE_FILES
    with _file_lock:
        payload = json.dumps(data, indent=2, ensure_ascii=False, default=str).encode("utf-8")
        if sensitive:
            payload = _FERNET.encrypt(payload)
        fd, tmp_path = tempfile.mkstemp(dir=os.path.dirname(p), suffix=".tmp")
        try:
            with os.fdopen(fd, "wb") as stream:
                stream.write(payload)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(tmp_path, p)
            _secure_chmod(p)
        except Exception:
            logger.exception("[ASRplus] Не удалось сохранить %s", filename)
            raise
        finally:
            try:
                os.unlink(tmp_path)
            except FileNotFoundError:
                pass

class LotsCache(UserList):
    def __init__(self):
        super().__init__()
        self.updated_at: Optional[float] = None

_lots_cache = LotsCache()
_LOTS_CACHE_TTL = 180.0

def _get_cached_lots(c):
    global _lots_cache
    if not _lots_cache or _lots_cache.updated_at is None or (time.time() - _lots_cache.updated_at) >= _LOTS_CACHE_TTL:
        _lots_cache.data.clear()
        _lots_cache.extend(c.account.get_user(c.account.id).get_lots())
        _lots_cache.updated_at = time.time()
    return _lots_cache

def _invalidate_lots_cache():
    global _lots_cache
    _lots_cache.data.clear()
    _lots_cache.updated_at = None

def _toggle_fp_lots_for_tag(c, tag: str, enable: bool) -> List[str]:
    tag = _ntag(tag)
    with _toggling_lock:
        if tag in _toggling_tags:
            return []
        _toggling_tags.add(tag)
    try:
        lot_ids = [lid for lid in SETTINGS.lots
                   if _ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default")).tag) == tag]
        toggled = []
        for lid in lot_ids:
            try:
                with _offer_lock(lid):
                    lf = c.account.get_lot_fields(int(lid))
                    if lf and lf.active != enable and not _has_rent(_descriptions(lf).values()):
                        lf.active = enable
                        c.account.save_lot(lf)
                        toggled.append(lid)
            except Exception as e:
                logger.warning(f"[ASRplus] Ошибка переключения лота #{lid}: {e}")
        _invalidate_lots_cache()
        return toggled
    finally:
        with _toggling_lock:
            _toggling_tags.discard(tag)

class RentStatus:
    FREE = "FREE"
    BUSY = "BUSY"
    ACTIVE = "ACTIVE"
    ERROR = "ERROR"
    FINISHED = "FINISHED"
    REFUND = "REFUND"
    FROZEN = "FROZEN"

class SteamGuard:
    _time_offset: int = 0
    _last_sync: float = 0
    SYNC_INTERVAL: int = 300
    SYMBOLS = "23456789BCDFGHJKMNPQRTVWXY"

    @classmethod
    def sync_time_sync(cls) -> int:
        try:
            import requests as req
            resp = req.post("https://api.steampowered.com/ITwoFactorService/QueryTime/v0001", timeout=10)
            if resp.status_code == 200:
                st = int(resp.json()["response"]["server_time"])
                cls._time_offset = st - int(time.time())
                cls._last_sync = time.time()
        except Exception:
            pass
        return cls._time_offset

    @classmethod
    async def sync_time_async(cls) -> int:
        try:
            async with aiohttp.ClientSession() as s:
                async with s.post("https://api.steampowered.com/ITwoFactorService/QueryTime/v0001",
                                  timeout=aiohttp.ClientTimeout(total=10)) as resp:
                    if resp.status == 200:
                        d = await resp.json()
                        cls._time_offset = int(d["response"]["server_time"]) - int(time.time())
                        cls._last_sync = time.time()
        except Exception:
            pass
        return cls._time_offset

    @classmethod
    def _steam_time(cls) -> int:
        return int(time.time()) + cls._time_offset

    @classmethod
    def _seconds_until_next_window(cls) -> int:
        return 30 - (cls._steam_time() % 30)

    @classmethod
    def _generate(cls, shared_secret: str) -> str:
        ts = cls._steam_time()
        tw = ts // 30
        s = shared_secret
        if len(s) % 4:
            s += '=' * (4 - len(s) % 4)
        sb = base64.b64decode(s)
        hr = hmac.new(sb, struct.pack(">Q", tw), sha1).digest()
        o = hr[19] & 0x0F
        v = struct.unpack(">I", hr[o:o + 4])[0] & 0x7FFFFFFF
        c = ""
        for _ in range(5):
            c += cls.SYMBOLS[v % len(cls.SYMBOLS)]
            v //= len(cls.SYMBOLS)
        return c

    @classmethod
    def code_sync(cls, shared_secret: str) -> str:
        if not shared_secret:
            return "NO_SECRET"
        if time.time() - cls._last_sync > cls.SYNC_INTERVAL:
            cls.sync_time_sync()
        try:
            return cls._generate(shared_secret)
        except Exception:
            return "ERROR"

def _generate_confirmation_key(identity_secret: str, timestamp: int, tag: str) -> str:
    s = identity_secret
    if len(s) % 4:
        s += '=' * (4 - len(s) % 4)
    sb = base64.b64decode(s)
    data = struct.pack(">Q", timestamp) + tag.encode("utf-8")
    return base64.b64encode(hmac.new(sb, data, sha1).digest()).decode("utf-8")

class CustomSteam(_BaseSteam):
    def __init__(self, login, password, shared_secret, identity_secret, device_id, steamid):
        super().__init__(login=login, password=password, steamid=steamid,
                         shared_secret=shared_secret, identity_secret=identity_secret,
                         device_id=device_id)
        self._login = login
        self._pwd = password

    @property
    def login(self):
        return self._login

    @property
    def password(self):
        return self._pwd

    async def raw_request(self, method: str, url: str, **kw):
        from urllib3.util import parse_url
        parsed = parse_url(url)
        host = parsed.host or "steamcommunity.com"
        try:
            cookies = await self.cookies(host)
        except Exception:
            cookies = {}
        return await self._requests.request(method=method, url=url, cookies=cookies, **kw)

class PasswordChangeParams:
    def __init__(self, s, account, reset, issueid, lost=0, **kwargs):
        self.s = int(s)
        self.account = int(account)
        self.reset = int(reset)
        self.issueid = int(issueid)
        self.lost = int(lost)

def _validate_mafile(mf: dict) -> List[str]:
    missing = []
    for f in ("shared_secret", "identity_secret", "account_name"):
        if not mf.get(f):
            missing.append(f)
    return missing

def _warn_mafile(mf: dict) -> List[str]:
    warn = []
    if not mf.get("device_id"):
        warn.append("device_id")
    if not isinstance(mf.get("Session"), dict) or not mf["Session"].get("SteamID"):
        warn.append("Session.SteamID")
    return warn

_acc_pwd_locks: Dict[int, threading.Lock] = {}
_acc_pwd_locks_mutex = threading.Lock()
_pwd_change_lock = threading.Lock()

def _get_acc_lock(acc_id: int) -> threading.Lock:
    with _acc_pwd_locks_mutex:
        if acc_id not in _acc_pwd_locks:
            _acc_pwd_locks[acc_id] = threading.Lock()
        return _acc_pwd_locks[acc_id]

class SteamPasswordChanger:
    UA = ("Mozilla/5.0 (Linux; Android 9; Valve Steam App Version) "
          "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 "
          "Chrome/74.0.3729.185 Mobile Safari/537.36")
    HELP = "https://help.steampowered.com"

    @classmethod
    def _ua(cls) -> str:
        try:
            if SETTINGS and getattr(SETTINGS, "steam_ua", None):
                return SETTINGS.steam_ua
        except Exception:
            pass
        return cls.UA

    def __init__(self, mafile: dict, current_password: str):
        self.mafile = mafile
        self.current_password = current_password
        self.login = mafile.get("account_name", "")
        self.shared_secret = mafile.get("shared_secret", "")
        self.identity_secret = mafile.get("identity_secret", "")
        self.device_id = mafile.get("device_id", "")
        self.steamid = int((mafile.get("Session") or {}).get("SteamID", 0))
        self._steam: Optional[CustomSteam] = None
        missing = _validate_mafile(mafile)
        if missing:
            raise ValueError(f"Отсутствует в maFile: {', '.join(missing)}")
        full_check = _warn_mafile(mafile)
        if full_check:
            raise ValueError(f"Отсутствует в maFile (нужно для смены пароля): {', '.join(full_check)}")

    async def change_password(self) -> str:
        new_password = _gen_password(20)
        self._steam = CustomSteam(
            login=self.login, password=self.current_password,
            shared_secret=self.shared_secret, identity_secret=self.identity_secret,
            device_id=self.device_id, steamid=self.steamid)
        await self._login_steam()
        params = await self._get_wizard_params()
        await self._playwright_open_wizard(params)
        confirmed = await self._confirm_recovery(params)
        if not confirmed:
            raise Exception(f"Mobile confirmation не принята для {self.login}")
        logger.info(f"[ASRplus] Мобильное подтверждение: {self.login} — OK")
        await self._poll_recovery(params)
        await self._verify_recovery_code(params)
        await self._get_next_step(params)
        key = await self._get_rsa_key()
        enc_old = self._encrypt(self.current_password, key["publickey_mod"], key["publickey_exp"])
        await self._verify_old_password(params, enc_old, key["timestamp"])
        logger.info(f"[ASRplus] Старый пароль подтверждён: {self.login}")
        await self._check_password_available(new_password)
        key2 = await self._get_rsa_key()
        enc_new = self._encrypt(new_password, key2["publickey_mod"], key2["publickey_exp"])
        await self._do_change_password(params, enc_new, key2["timestamp"])
        logger.info(f"[ASRplus] Пароль изменён: {self.login}")
        return new_password

    async def _login_steam(self):
        for attempt in range(3):
            try:
                await SteamGuard.sync_time_async()
                secs_left = SteamGuard._seconds_until_next_window()
                if secs_left < 10:
                    wait = secs_left + 3
                    logger.info(f"[ASRplus] Смена пароля: {self.login} — ожидание TOTP ({wait}с)")
                    await asyncio.sleep(wait)
                    await SteamGuard.sync_time_async()
                await self._steam.login_to_steam()
                logger.info(f"[ASRplus] Авторизация: {self.login} — OK")
                await asyncio.sleep(2)
                for wu in (f"{self.HELP}/en/", "https://steamcommunity.com/my/"):
                    try:
                        await self._steam.raw_request("GET", wu, headers={"User-Agent": self._ua()})
                        logger.debug(f"[ASRplus] Warmup OK: {wu}")
                    except Exception as e:
                        logger.debug(f"[ASRplus] Warmup failed {wu}: {e}")
                return
            except Exception as e:
                err = str(e)
                logger.warning(f"[ASRplus] Авторизация попытка {attempt+1}/3: {err[:120]}")
                if "TwoFactorCodeMismatch" in err:
                    wait = SteamGuard._seconds_until_next_window() + 3
                    await asyncio.sleep(wait)
                    await SteamGuard.sync_time_async()
                elif "RateLimitExceeded" in err:
                    await asyncio.sleep(30 * (attempt + 1))
                elif "InvalidPassword" in err:
                    raise Exception(f"Неверный пароль для {self.login}")
                else:
                    if attempt >= 2:
                        raise
                    await asyncio.sleep(5)
        raise Exception(f"Steam login failed после 3 попыток для {self.login}")

    async def _get_wizard_params(self) -> PasswordChangeParams:
        urls = [
            f"{self.HELP}/wizard/HelpChangePassword?redir=store/account/",
            f"{self.HELP}/en/wizard/HelpChangePassword",
        ]
        for url in urls:
            try:
                resp = await self._steam.raw_request(
                    "GET", url,
                    headers={
                        "Accept": "text/html,*/*",
                        "Referer": "https://store.steampowered.com/",
                        "User-Agent": self._ua(),
                    },
                    allow_redirects=True
                )
                final_url = ""
                if hasattr(resp, 'url'):
                    final_url = str(resp.url)
                elif hasattr(resp, 'real_url'):
                    final_url = str(resp.real_url)
                history = getattr(resp, "history", []) or []
                logger.debug(f"[ASRplus] WizardParams {url[:55]} -> {final_url[:100]} history={len(history)}")
                all_urls = [final_url] + [str(getattr(h, "url", "")) for h in history]
                for src in all_urls:
                    if "s=" in src and "issueid=" in src:
                        try:
                            q = dict(YarlURL(src).query)
                            if all(k in q for k in ("s", "account", "reset", "issueid")):
                                logger.debug(f"[ASRplus] Params from URL: {q}")
                                return PasswordChangeParams(**q)
                        except Exception as e:
                            logger.debug(f"[ASRplus] URL parse error: {e}")
                try:
                    if hasattr(resp, 'text') and callable(resp.text):
                        html_body = await resp.text()
                    elif isinstance(resp, bytes):
                        html_body = resp.decode("utf-8", errors="replace")
                    elif isinstance(resp, str):
                        html_body = resp
                    else:
                        html_body = ""
                except Exception as e:
                    logger.debug(f"[ASRplus] Read body error: {e}")
                    html_body = ""
                found = {}
                patterns = {
                    "s": [r'[?&]s=(\d+)', r'"s"\s*:\s*(\d+)'],
                    "account": [r'[?&]account=(\d+)', r'"account"\s*:\s*(\d+)'],
                    "reset": [r'[?&]reset=(\d+)', r'"reset"\s*:\s*(\d+)'],
                    "issueid": [r'[?&]issueid=(\d+)', r'"issueid"\s*:\s*(\d+)'],
                }
                for key_name, pats in patterns.items():
                    for pat in pats:
                        m = re.search(pat, html_body)
                        if m:
                            found[key_name] = m.group(1)
                            break
                if all(k in found for k in ("s", "account", "reset", "issueid")):
                    logger.debug(f"[ASRplus] Params from HTML: {found}")
                    return PasswordChangeParams(**found)
            except Exception as e:
                logger.warning(f"[ASRplus] WizardParams URL failed {url}: {e}")
        raise Exception(f"Не удалось получить wizard params для {self.login}")

    async def _playwright_open_wizard(self, params: PasswordChangeParams):
        wizard_url = (
            f"{self.HELP}/en/wizard/HelpWithLoginInfoEnterCode"
            f"?s={params.s}&account={params.account}&reset={params.reset}"
            f"&lost={params.lost}&issueid={params.issueid}"
        )
        try:
            from playwright.async_api import async_playwright
        except ImportError:
            logger.warning("[ASRplus] Playwright не установлен — продолжаем без браузера")
            return
        cookies_for_pw = []
        for domain in ["help.steampowered.com", "store.steampowered.com", "steamcommunity.com"]:
            try:
                dc = await self._steam.cookies(domain)
                if isinstance(dc, dict):
                    for name, value in dc.items():
                        cookies_for_pw.append({
                            "name": name,
                            "value": str(value),
                            "domain": f".{domain}",
                            "path": "/"
                        })
            except Exception as e:
                logger.debug(f"[ASRplus] cookies {domain}: {e}")
        pw = None
        browser = None
        try:
            pw = await async_playwright().start()
            try:
                browser = await pw.chromium.launch(
                    headless=True,
                    args=[
                        "--no-sandbox",
                        "--disable-setuid-sandbox",
                        "--disable-dev-shm-usage",
                        "--disable-gpu",
                        "--single-process",
                        "--no-zygote",
                        "--disable-extensions",
                        "--disable-software-rasterizer",
                        "--disable-background-networking",
                    ]
                )
            except Exception as e:
                logger.warning(f"[ASRplus] Chromium не запустился: {e} — продолжаем без браузера")
                return
            context = await browser.new_context(
                user_agent=self._ua(),
                locale="en-US",
                viewport={"width": 1280, "height": 720}
            )
            if cookies_for_pw:
                await context.add_cookies(cookies_for_pw)
            page = await context.new_page()
            try:
                await page.goto(wizard_url, wait_until="domcontentloaded", timeout=30000)
                logger.info(f"[ASRplus] Playwright: wizard загружен")
            except Exception as e:
                logger.debug(f"[ASRplus] Playwright wizard goto: {e}")
            await asyncio.sleep(3)
        except Exception as e:
            logger.warning(f"[ASRplus] Playwright ошибка (non-critical): {e} — продолжаем без браузера")
        finally:
            if browser:
                try:
                    await browser.close()
                except Exception:
                    pass
            if pw:
                try:
                    await pw.stop()
                except Exception:
                    pass

    async def _confirm_recovery(self, params: PasswordChangeParams) -> bool:
        cid_str = str(params.s)
        empty_in_a_row = 0
        for attempt in range(20):
            try:
                await SteamGuard.sync_time_async()
                ts = int(time.time()) + SteamGuard._time_offset
                conf_key = _generate_confirmation_key(self.identity_secret, ts, "getlist")
                getlist_url = (
                    "https://steamcommunity.com/mobileconf/getlist"
                    f"?p={urllib.parse.quote(self.device_id)}"
                    f"&a={self.steamid}"
                    f"&k={urllib.parse.quote(conf_key)}"
                    f"&t={ts}&m=android&tag=getlist"
                )
                try:
                    raw = await self._steam.raw_request(
                        "GET", getlist_url,
                        headers={
                            "Accept": "application/json, text/plain, */*",
                            "User-Agent": self._ua(),
                            "X-Requested-With": "com.valvesoftware.android.steam.community",
                        }
                    )
                except Exception as e:
                    logger.warning(f"[ASRplus] getlist request error: {e}")
                    await asyncio.sleep(3)
                    continue
                try:
                    data = await self._parse_response(raw, getlist_url)
                except Exception as e:
                    logger.warning(f"[ASRplus] getlist parse: {e}")
                    await asyncio.sleep(3)
                    continue
                if not data.get("success"):
                    logger.warning(
                        f"[ASRplus] getlist not success "
                        f"(login={self.login}, sid={self.steamid}, dev={self.device_id[:12]}..): {data}"
                    )
                    await asyncio.sleep(3)
                    continue
                confs = data.get("conf", [])
                logger.info(
                    f"[ASRplus] getlist attempt {attempt+1}/20: "
                    f"{len(confs)} confirmation(s) for {self.login}"
                )
                if not confs:
                    empty_in_a_row += 1
                    if empty_in_a_row == 3:
                        logger.warning(
                            f"[ASRplus] {self.login}: {empty_in_a_row} пустых getlist подряд. "
                            "Возможные причины: 1) IP бота не доверен Steam — войди в Steam с этого IP и подтверди письмом; "
                            "2) device_id в maFile неверный; 3) confirmation уже была отклонена."
                        )
                        if tg_logs:
                            tg_logs.error(
                                f"⚠️ {self.login}: Steam не выдаёт подтверждение смены пароля.\n"
                                "Проверьте: 1) IP бота (нужен trusted для этого аккаунта), "
                                "2) device_id в maFile, 3) не заблокирован ли аккаунт."
                            )
                    await asyncio.sleep(3)
                    continue
                empty_in_a_row = 0
                # Не одобряем чужой запрос по совпадению текста или по позиции в списке.
                matches = [item for item in confs if str(item.get("creator_id", "")) == cid_str]
                if not cid_str.isdecimal() or int(cid_str) <= 0 or len(matches) > 1:
                    logger.warning("[ASRplus] Неоднозначное подтверждение Steam. Операция остановлена.")
                    return False
                if not matches:
                    await asyncio.sleep(3)
                    continue
                target = matches[0]
                await asyncio.sleep(1)
                ts2 = int(time.time()) + SteamGuard._time_offset
                allow_key = _generate_confirmation_key(self.identity_secret, ts2, "allow")
                ajaxop_url = (
                    "https://steamcommunity.com/mobileconf/ajaxop"
                    f"?p={urllib.parse.quote(self.device_id)}"
                    f"&a={self.steamid}"
                    f"&k={urllib.parse.quote(allow_key)}"
                    f"&t={ts2}&m=android&tag=allow&op=allow"
                    f"&cid={target['id']}&ck={target['nonce']}"
                )
                try:
                    raw = await self._steam.raw_request(
                        "GET", ajaxop_url,
                        headers={
                            "Accept": "application/json, text/plain, */*",
                            "User-Agent": self._ua(),
                            "X-Requested-With": "com.valvesoftware.android.steam.community",
                        }
                    )
                    result = await self._parse_response(raw, ajaxop_url)
                except Exception as e:
                    logger.warning(f"[ASRplus] ajaxop error: {e}")
                    await asyncio.sleep(3)
                    continue
                logger.info(f"[ASRplus] ajaxop result for {self.login}: {result}")
                if result.get("success"):
                    return True
                logger.error("[ASRplus] Подтверждение отклонено")
                return False
            except Exception as e:
                logger.warning("[ASRplus] Подтверждение, попытка %s: %s", attempt + 1, type(e).__name__)
                await asyncio.sleep(3)
        return False

    async def _get_sessionid(self) -> str:
        try:
            cookies = await self._steam.cookies("help.steampowered.com")
            if isinstance(cookies, dict) and "sessionid" in cookies:
                return cookies["sessionid"]
        except Exception:
            pass
        try:
            return await self._steam.sessionid("help.steampowered.com")
        except Exception:
            pass
        raise Exception("Не удалось получить sessionid для help.steampowered.com")

    async def _parse_response(self, resp, url: str) -> dict:
        if isinstance(resp, bytes):
            text = resp.decode("utf-8", errors="replace")
        elif isinstance(resp, str):
            text = resp
        elif hasattr(resp, 'text') and callable(resp.text):
            text = await resp.text()
        else:
            text = str(resp) if resp is not None else ""
        text = text.strip()
        if not text:
            raise Exception(f"Empty response from {url}")
        if text.startswith("<"):
            low = text.lower()
            if any(s in low for s in ("verify by email", "check your email", "email verification",
                                      "подтвердите по почте", "проверьте почту", "ссылку из письма")):
                raise SteamEmailVerificationRequired(
                    f"Steam требует email-подтверждение для recovery (URL: {url}). "
                    "Залогинься в Steam с этого IP и подтверди вход письмом, затем повтори."
                )
            m = re.search(r'<div[^>]*id=["\']error_description["\'][^>]*>([^<]+)<', text)
            err = m.group(1).strip() if m else text[:150]
            raise Exception(f"HTML response from {url}: {err}")
        try:
            return json.loads(text)
        except json.JSONDecodeError as e:
            raise Exception(f"JSONDecodeError from {url}: {e} | raw: {text[:200]}")

    async def _help_post(self, endpoint: str, data: dict) -> dict:
        url = f"{self.HELP}{endpoint}"
        sid = await self._get_sessionid()
        data["sessionid"] = sid
        try:
            resp = await self._steam.raw_request(
                "POST", url,
                data=data,
                headers={
                    "Accept": "*/*",
                    "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
                    "Origin": self.HELP,
                    "Referer": f"{self.HELP}/en/",
                    "User-Agent": self._ua(),
                    "X-Requested-With": "XMLHttpRequest",
                }
            )
        except Exception as e:
            raise Exception(f"POST {endpoint} failed: {e}")
        return await self._parse_response(resp, url)

    async def _help_get(self, endpoint: str, params: dict) -> dict:
        sid = await self._get_sessionid()
        params["sessionid"] = sid
        qs = urllib.parse.urlencode(params)
        url = f"{self.HELP}{endpoint}?{qs}"
        try:
            resp = await self._steam.raw_request(
                "GET", url,
                headers={
                    "Accept": "*/*",
                    "User-Agent": self._ua(),
                    "X-Requested-With": "XMLHttpRequest",
                }
            )
        except Exception as e:
            raise Exception(f"GET {endpoint} failed: {e}")
        return await self._parse_response(resp, url)

    async def _poll_recovery(self, params: PasswordChangeParams):
        for i in range(15):
            r = await self._help_post(
                "/en/wizard/AjaxPollAccountRecoveryConfirmation",
                {
                    "wizard_ajax": "1",
                    "s": str(params.s),
                    "reset": str(params.reset),
                    "lost": str(params.lost),
                    "method": "8",
                    "issueid": str(params.issueid),
                    "gamepad": "0",
                }
            )
            logger.debug(f"[ASRplus] PollRecovery {i+1}: {r}")
            if r.get("success") or r.get("continue"):
                return
            if r.get("errorMsg"):
                raise Exception(f"PollRecovery: {r['errorMsg']}")
            await asyncio.sleep(2)
        raise Exception("Poll confirmation timed out")

    async def _verify_recovery_code(self, params: PasswordChangeParams):
        r = await self._help_get(
            "/en/wizard/AjaxVerifyAccountRecoveryCode",
            {
                "code": "",
                "s": str(params.s),
                "reset": str(params.reset),
                "lost": str(params.lost),
                "method": "8",
                "issueid": str(params.issueid),
                "wizard_ajax": "1",
                "gamepad": "0",
            }
        )
        logger.debug(f"[ASRplus] VerifyCode: {r}")
        if r.get("errorMsg"):
            raise Exception(f"VerifyCode: {r['errorMsg']}")

    async def _get_next_step(self, params: PasswordChangeParams):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryGetNextStep",
            {
                "wizard_ajax": "1",
                "s": str(params.s),
                "account": str(params.account),
                "reset": str(params.reset),
                "issueid": str(params.issueid),
                "lost": "2",
            }
        )
        logger.debug(f"[ASRplus] GetNextStep: {r}")
        if r.get("errorMsg"):
            raise Exception(f"GetNextStep: {r['errorMsg']}")

    async def _get_rsa_key(self) -> dict:
        r = await self._help_post(
            "/en/login/getrsakey/",
            {"username": self.login}
        )
        logger.debug(f"[ASRplus] RSA: has_mod={bool(r.get('publickey_mod'))}")
        if not r.get("publickey_mod"):
            raise Exception(f"RSA key missing: {r}")
        return r

    async def _verify_old_password(self, params: PasswordChangeParams, enc_pwd: str, ts: str):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryVerifyPassword/",
            {
                "s": str(params.s),
                "lost": "2",
                "reset": "1",
                "password": enc_pwd,
                "rsatimestamp": ts,
            }
        )
        logger.debug(f"[ASRplus] VerifyOldPwd: {r}")
        if r.get("errorMsg"):
            raise Exception(f"VerifyOldPassword: {r['errorMsg']}")

    async def _check_password_available(self, password: str):
        r = await self._help_post(
            "/en/wizard/AjaxCheckPasswordAvailable/",
            {
                "wizard_ajax": "1",
                "password": password,
            }
        )
        logger.debug(f"[ASRplus] CheckNewPwd: {r}")
        if not r.get("available"):
            raise Exception(f"Password not available: {r}")

    async def _do_change_password(self, params: PasswordChangeParams, enc_pwd: str, ts: str):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryChangePassword/",
            {
                "wizard_ajax": "1",
                "s": str(params.s),
                "account": str(params.account),
                "password": enc_pwd,
                "rsatimestamp": ts,
            }
        )
        logger.debug(f"[ASRplus] DoChangePassword: {r}")
        if r.get("errorMsg"):
            raise Exception(f"ChangePassword error: {r['errorMsg']}")
        if not r.get("success") and not r.get("hash"):
            raise Exception(f"ChangePassword no success: {r}")

    @staticmethod
    def _encrypt(password: str, mod: str, exp: str) -> str:
        pk = rsa.PublicKey(n=int(mod, 16), e=int(exp, 16))
        return base64.b64encode(rsa.encrypt(password.encode("ascii"), pk)).decode()

async def change_password_async(mafile: dict, current_password: str) -> str:
    return await SteamPasswordChanger(mafile, current_password).change_password()

def change_password_sync(mafile: dict, current_password: str, acc_id: int = 0) -> str:
    lock = _get_acc_lock(acc_id) if acc_id else _pwd_change_lock
    with lock:
        result = [None]
        error = [None]
        loop_ref = [None]
        main_task_ref = [None]
        done_evt = threading.Event()
        async def _runner():
            main_task_ref[0] = asyncio.current_task()
            return await change_password_async(mafile, current_password)
        def _run():
            loop = asyncio.new_event_loop()
            loop_ref[0] = loop
            asyncio.set_event_loop(loop)
            try:
                result[0] = loop.run_until_complete(_runner())
            except asyncio.CancelledError as e:
                error[0] = Exception("Password change cancelled (timeout)")
            except Exception as e:
                error[0] = e
            finally:
                try:
                    pending = asyncio.all_tasks(loop)
                    for task in pending:
                        task.cancel()
                    if pending:
                        loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                except Exception:
                    pass
                try:
                    loop.run_until_complete(loop.shutdown_asyncgens())
                except Exception:
                    pass
                try:
                    loop.close()
                except Exception:
                    pass
                done_evt.set()
        t = threading.Thread(target=_run, daemon=True)
        t.start()
        if not done_evt.wait(timeout=PASSWORD_CHANGE_TIMEOUT):
            loop = loop_ref[0]
            task = main_task_ref[0]
            if loop and task:
                try:
                    loop.call_soon_threadsafe(task.cancel)
                except Exception:
                    pass
            done_evt.wait(timeout=15)
            if t.is_alive():
                raise Exception("Password change timed out (worker did not stop)")
            raise Exception("Password change timed out")
        if error[0]:
            raise error[0]
        if result[0] is None:
            raise Exception("Password change returned no result")
        return result[0]

class LotConfig(BaseModel):
    tag: str
    extend_lot_id: Optional[str] = None
    extend_options: List[Dict[str, Any]] = Field(default_factory=list)
    note: Optional[str] = None
    subcategory_id: Optional[int] = None
    hours_per_unit: float = 1.0
    match_tag: Optional[str] = None
    extend_write_tag: Optional[str] = None
    class Config:
        extra = "allow"

class MessagesConfig(BaseModel):
    order_completed: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🎮  ДАННЫЕ ОТ АККАУНТА\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "🔑  Логин:     $login\n"
        "🔒  Пароль:    $password\n"
        "⏳  Аренда:    $hours $hours_word\n\n"
        "━━━━━━━━━━━━━━━━━━━\n"
        "📲  Для входа нужен Steam Guard код\n"
        "▶️  Напишите  !код  чтобы получить его\n"
        "▶️  Напишите  !команды  чтобы увидеть список всех команд\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    guard_code: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🔐  STEAM GUARD КОД\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "▸  Код:          $code\n"
        "▸  Действителен: ~30 сек\n"
        "▸  Аренда до:    $end_time\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    rent_over: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🔴  АРЕНДА ЗАВЕРШЕНА\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Пароль от аккаунта изменён.\n"
        "Спасибо за использование сервиса!\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    warning: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "⚠️  ВНИМАНИЕ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "До конца аренды осталось меньше 10 минут.\n"
        "Напишите команду  !продлить  чтобы продлить текущую аренду.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    warning_multi: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "⚠️  ВНИМАНИЕ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "До конца аренды осталось меньше 10 минут.\n"
        "У вас несколько активных аккаунтов — чтобы продлить нужный,\n"
        "перейдите по его ссылке:\n\n"
        "$accounts_list\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    extended: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "✅  АРЕНДА ПРОДЛЕНА\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "▸  Добавлено:  +$hours ч.\n"
        "▸  Аренда до:  $end_time\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    auto_extended: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🔄  АВТО-ПРОДЛЕНИЕ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "▸  Добавлено:  +$hours ч.\n"
        "▸  Аренда до:  $end_time\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    bonus: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🎁  БОНУС ЗА ОТЗЫВ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Вам начислено: +$hours ч. бесплатной аренды\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    time_info: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "⏱  ВРЕМЯ АРЕНДЫ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "▸  Осталось:   $remaining\n"
        "▸  Аренда до:  $end_time\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    error_msg: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "❌  ОШИБКА\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Произошла техническая ошибка.\n"
        "Пожалуйста, ожидайте — продавец уже в курсе.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    no_accounts: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "📭  НЕТ СВОБОДНЫХ АККАУНТОВ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "К сожалению, все аккаунты заняты.\n"
        "Средства будут возвращены автоматически.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    refunded: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "💰  ВОЗВРАТ СРЕДСТВ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Средства успешно возвращены на ваш счёт.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    rent_expired: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "⏰  ВРЕМЯ АРЕНДЫ ИСТЕКЛО\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Ваша аренда завершена по истечению времени.\n"
        "Спасибо за использование сервиса!\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    no_order: str        = "❌  Активный заказ не найден. Обратитесь к продавцу."
    no_account: str      = "❌  Аккаунт не найден. Обратитесь к продавцу."
    code_error: str      = "❌  Не удалось сгенерировать код. Попробуйте через 30 секунд."
    config_error: str    = "❌  Ошибка конфигурации. Обратитесь к продавцу."
    rent_not_started: str = "▶️  Напишите  !код  чтобы получить данные от аккаунта."
    extend_link: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "🔄  ПРОДЛЕНИЕ АРЕНДЫ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Для продления оплатите лот по ссылке:\n"
        "$link\n\n"
        "▸  Осталось: $remaining\n"
        "⚠️  Ссылка активна 5 минут\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    extend_no_lot: str   = "❌  Лот для продления не настроен. Обратитесь к продавцу."
    stock_info: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "📦  ДОСТУПНО ДЛЯ АРЕНДЫ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "$stock_list\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    stock_empty: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "📭  НЕТ АККАУНТОВ\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Сейчас все аккаунты заняты. Попробуйте позже.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    seller_called: str = (
        "━━━━━━━━━━━━━━━━━━━\n"
        "📞  ПРОДАВЕЦ ВЫЗВАН\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "Продавцу отправлено уведомление.\n"
        "Пожалуйста, ожидайте ответа в этом чате.\n\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    seller_call_cooldown: str = (
        "⏳  Вы уже вызывали продавца недавно. Пожалуйста, подождите немного."
    )
    DESCRIPTIONS: ClassVar[Dict[str, str]] = {
        "order_completed":  "📋 Выдача данных",
        "guard_code":       "🔑 Steam Guard код",
        "rent_over":        "⛔ Конец аренды",
        "warning":          "⚠️ Предупреждение 10 мин",
        "warning_multi":    "⚠️ Предупреждение (неск. аккаунтов)",
        "extended":         "✅ Продление",
        "auto_extended":    "🔄 Авто-продление",
        "bonus":            "🎁 Бонус за отзыв",
        "time_info":        "⏱ Команда !time",
        "rent_expired":     "⏰ Время истекло",
        "error_msg":        "❌ Общая ошибка",
        "no_accounts":      "📭 Нет аккаунтов",
        "refunded":         "💰 Возврат",
        "no_order":         "🔍 Заказ не найден",
        "no_account":       "👤 Аккаунт не найден",
        "code_error":       "❌ Ошибка кода",
        "config_error":     "⚙️ Ошибка конфигурации",
        "rent_not_started": "⏳ Аренда не начата",
        "extend_link":      "🔗 Ссылка на продление",
        "extend_no_lot":    "❌ Лот не найден",
        "stock_info":       "📦 Наличие",
        "stock_empty":      "📭 Нет аккаунтов",
        "seller_called":    "📞 Продавец вызван",
        "seller_call_cooldown": "⏳ Кулдаун вызова продавца",
    }
    class Config:
        extra = "allow"

class ReviewRule(BaseModel):
    rent_hours: int
    bonus_hours: float
    class Config:
        extra = "allow"

class AccountModel(BaseModel):
    id: int
    login: str
    password: str
    mafile: Dict[str, Any]
    tag: str = "default"
    status: str = RentStatus.FREE
    current_order: Optional[str] = None
    rental_end: Optional[str] = None
    owner: Optional[str] = None
    owner_id: Optional[int] = None
    owner_chat_id: Optional[Any] = None
    rental_start: Optional[str] = None
    access_count: int = 0
    allocated_hours: Optional[float] = None
    time_limit_hours: Optional[float] = None
    frozen_remaining_seconds: Optional[float] = None
    frozen_from: Optional[str] = None
    class Config:
        extra = "allow"

@dataclass
class RentOrder:
    id: str
    chat_id: Optional[int | str]
    buyer: str
    buyer_id: int
    acc_id: int
    acc_login: str
    acc_tag: str
    hours: float
    status: str = RentStatus.ACTIVE
    warned: bool = False
    review_claimed: bool = False
    created_at: str = field(default_factory=lambda: _fmt(_now()))
    is_extension: bool = False
    lot_id: Optional[str] = None
    buyer_confirmed: bool = False
    partial_refund: bool = False
    reopened: bool = False
    review_bonus_hours: Optional[float] = None

    def __post_init__(self):
        if self.chat_id is not None:
            try:
                self.chat_id = int(self.chat_id)
            except (TypeError, ValueError):
                if not re.fullmatch(r"users-\d+-\d+", str(self.chat_id)):
                    self.chat_id = None

    def update(self, **kwargs):
        with _data_lock:
            for k, v in kwargs.items():
                setattr(self, k, v)
            _save_orders()

    def to_dict(self) -> dict:
        return {k: getattr(self, k) for k in (
            "id", "chat_id", "buyer", "buyer_id", "acc_id", "acc_login", "acc_tag",
            "hours", "status", "warned", "review_claimed", "created_at",
            "is_extension", "lot_id", "buyer_confirmed", "review_bonus_hours")}

class Settings(BaseModel):
    enabled: bool = False
    autoback_on_error: bool = False
    auto_disable_lots: bool = False
    auto_enable_lots: bool = False
    save_deleted_acc: bool = True
    steam_ua: str = ("Mozilla/5.0 (Linux; Android 9; Valve Steam App Version) "
                     "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 "
                     "Chrome/74.0.3729.185 Mobile Safari/537.36")
    lots: Dict[str, Any] = {}
    next_lot_number: int = 0
    review_rules: List[Dict[str, Any]] = [
        {"rent_hours": 3, "bonus_hours": 1.0}, {"rent_hours": 6, "bonus_hours": 2.0},
        {"rent_hours": 12, "bonus_hours": 4.0}, {"rent_hours": 24, "bonus_hours": 6.0},
        {"rent_hours": 72, "bonus_hours": 12.0}, {"rent_hours": 168, "bonus_hours": 24.0},
    ]
    messages: MessagesConfig = MessagesConfig()
    notification_order_completed: bool = True
    notification_error: bool = True
    notification_refund: bool = True
    auto_refund_1star: bool = False
    blacklist: List[str] = []
    class Config:
        extra = "allow"

    def add_to_blacklist(self, username: str):
        uname = username.strip().lower()
        if uname not in self.blacklist:
            self.blacklist.append(uname)
            _save_settings()

    def remove_from_blacklist(self, username: str):
        uname = username.strip().lower()
        if uname in self.blacklist:
            self.blacklist.remove(uname)
            _save_settings()

    def is_blacklisted(self, username: str) -> bool:
        return (username or "").strip().lower() in self.blacklist

    def toggle(self, p):
        setattr(self, p, not getattr(self, p))
        _save_settings()

    def set_message(self, k, v):
        setattr(self.messages, k, v)
        _save_settings()

    def has_lot(self, lot_id) -> bool:
        return str(lot_id) in self.lots

    def get_lot(self, lot_id: str) -> Optional[LotConfig]:
        raw = self.lots.get(str(lot_id))
        if raw is None:
            return None
        if isinstance(raw, str):
            return LotConfig(tag=_ntag(raw))
        if isinstance(raw, dict):
            hpu = raw.get("hours_per_unit")
            if hpu is None:
                if raw.get("lot_type") == "fixed" and raw.get("fixed_hours"):
                    hpu = float(raw.get("fixed_hours"))
                else:
                    hpu = 1.0
            return LotConfig(tag=_ntag(raw.get("tag", "default")),
                             extend_lot_id=str(raw["extend_lot_id"]) if raw.get("extend_lot_id") else None,
                             extend_options=raw.get("extend_options") or [],
                             note=raw.get("note"),
                             subcategory_id=raw.get("subcategory_id"),
                             hours_per_unit=float(hpu) if hpu else 1.0,
                             match_tag=raw.get("match_tag"),
                             extend_write_tag=raw.get("extend_write_tag"))
        return None

    def _allocate_base(self):
        # Счётчик никогда не уменьшается после удаления. Учитываем также
        # перенос настроек без счётчика и основы новых продлений старых лотов.
        n = max(self.next_lot_number, 0)
        for raw in self.lots.values():
            if not isinstance(raw, dict):
                continue
            values = [raw.get("match_tag"), raw.get("extension_base"), raw.get("extend_write_tag")]
            values.extend(o.get("write_tag") for o in raw.get("extend_options") or [] if isinstance(o, dict))
            for value in values:
                base = str(value or "").partition("-")[0]
                if re.fullmatch(r"A[0-9]{3,}", base):
                    n = max(n, int(base[1:]) + 1)
        self.next_lot_number = n + 1
        return f"A{n:03d}"

    def _assign_markers(self, raw):
        if not raw.get("match_tag"):
            raw["match_tag"] = self._allocate_base()
        slots = []
        if raw.get("extend_lot_id"):
            slots.append((raw, "extend_write_tag"))
        slots.extend((o, "write_tag") for o in raw.get("extend_options") or [] if o.get("lot_id"))
        if not slots:
            return
        base = raw["match_tag"]
        if not re.fullmatch(r"A[0-9]{3,}", base):
            # Старая основная метка остаётся неизменной.
            base = raw.get("extension_base")
            if not base and any(not o.get(k) for o, k in slots):
                base = raw["extension_base"] = self._allocate_base()
        used = {o[k] for o,k in slots if o.get(k)}
        index = max(len(used), int(raw.get("next_extension", 0)))
        for value in used:
            if value.startswith(f"{base}-E"):
                suffix = value.partition("-E")[2]
                if not suffix or suffix.isdigit():
                    index = max(index, int(suffix or 0) + 1)
        for obj, key in slots:
            if not obj.get(key):
                obj[key] = f"{base}-E" + (str(index) if index else "")
                index += 1
        raw["next_extension"] = index

    def _raw_lot(self, lid):
        value = self.lots.get(str(lid))
        if value is None:
            raise ValueError("Основной лот уже удалён.")
        return {"tag": _ntag(value)} if isinstance(value, str) else deepcopy(value)

    def _commit_lot(self, lid, raw):
        self._assign_markers(raw)
        if raw.get("upgrade_codes"):
            active = {lid, str(raw.get("extend_lot_id"))}
            active.update(str(o.get("lot_id")) for o in raw.get("extend_options") or [])
            raw["upgrade_codes"] = {k:v for k,v in raw["upgrade_codes"].items() if k in active}
        prev = self.lots.get(lid)
        self.lots[lid] = raw
        try:
            _save_settings()
        except Exception:
            if prev is None:
                self.lots.pop(lid, None)
            else:
                self.lots[lid] = prev
            raise

    def _check_extension(self, main_id, ext_id):
        if main_id == ext_id or self.has_lot(ext_id):
            raise ValueError("Основной лот нельзя использовать как продление.")
        for lid in list(self.lots):
            if lid != main_id and ext_id in _extension_ids(self.get_lot(lid)):
                raise ValueError(f"Этот лот уже привязан к лоту #{lid}.")

    def set_lot(self, lot_id, tag, extend_lot_id=_KEEP, note=None, subcategory_id=None,
                hours_per_unit=None, *, options=None, create_only=False):
        with _data_lock:
            lid = _offer_number(lot_id)
            if create_only and self.has_lot(lid):
                raise ValueError("Лот уже добавлен.")
            if not self.has_lot(lid) and self.find_main_lot_by_configured_extend_id(lid):
                raise ValueError("Этот лот уже используется для продления.")
            raw = self._raw_lot(lid) if self.has_lot(lid) else {}
            raw["tag"] = _ntag(tag)
            if note is not None:
                raw["note"] = str(note).strip() or None
            if subcategory_id is not None:
                raw["subcategory_id"] = int(subcategory_id)
            if hours_per_unit is not None:
                raw["hours_per_unit"] = _hours_value(hours_per_unit)
            raw.setdefault("hours_per_unit", raw.get("fixed_hours") or 1.0)
            if extend_lot_id is not _KEEP:
                ext = _offer_number(extend_lot_id) if extend_lot_id else None
                if ext:
                    self._check_extension(lid, ext)
                    if any(str(o.get("lot_id")) == ext or float(o["hours"]) == raw["hours_per_unit"]
                           for o in raw.get("extend_options") or []):
                        raise ValueError("Такой лот или срок уже есть в вариантах продления.")
                if str(raw.get("extend_lot_id")) != str(ext):
                    raw["extend_write_tag"] = None
                raw["extend_lot_id"] = ext
            if options is not None:
                if not isinstance(options, list) or not create_only:
                    raise ValueError("Неверный список продлений.")
                for opt in options:
                    if not isinstance(opt, dict):
                        raise ValueError("Неверный вариант продления.")
                    self._put_option(lid, raw, opt.get("lot_id"), opt.get("hours"), importing=True)
            self._commit_lot(lid, raw)

    def _put_option(self, lid, raw, ext_lot_id, hours, importing=False):
        ext = _offer_number(ext_lot_id)
        hours = _hours_value(hours)
        self._check_extension(lid, ext)
        # Прежнюю одиночную привязку можно перевести в вариант с явным сроком.
        old_marker = None
        if not importing and str(raw.get("extend_lot_id")) == ext:
            old_marker = raw.pop("extend_write_tag", None)
            raw["extend_lot_id"] = None
        if raw.get("extend_lot_id") and (str(raw["extend_lot_id"]) == ext or
                                         float(raw.get("hours_per_unit") or 1) == hours):
            raise ValueError("Лот или срок совпадает с прежней привязкой.")
        options = list(raw.get("extend_options") or [])
        current = None
        for opt in options:
            if str(opt["lot_id"]) == ext:
                if importing:
                    raise ValueError("Один лот указан дважды.")
                current = opt
            elif float(opt["hours"]) == hours:
                raise ValueError(f"Этот срок уже привязан к лоту #{opt['lot_id']}.")
        if current is None:
            options.append({"lot_id": ext, "hours": hours, "write_tag": old_marker})
        else:
            current["hours"] = hours
        raw["extend_options"] = sorted(options, key=lambda o: float(o["hours"]))

    def add_lot_extend_option(self, lot_id, ext_lot_id, hours):
        with _data_lock:
            lid = str(lot_id)
            raw = self._raw_lot(lid)
            self._put_option(lid, raw, ext_lot_id, hours)
            self._commit_lot(lid, raw)

    def remove_lot_extend_option(self, lot_id, ext_lot_id):
        with _data_lock:
            lid = str(lot_id)
            raw = self._raw_lot(lid)
            raw["extend_options"] = [o for o in raw.get("extend_options") or []
                                     if str(o.get("lot_id")) != str(ext_lot_id)]
            self._commit_lot(lid, raw)

    def tags_with_lots(self) -> List[str]:
        seen = []
        for lid in self.lots:
            lc = self.get_lot(lid)
            if lc and lc.tag and lc.tag not in seen:
                seen.append(lc.tag)
        return seen

    def set_lot_hours_per_unit(self, lot_id, hours_per_unit):
        with _data_lock:
            raw = self._raw_lot(lot_id)
            hours = _hours_value(hours_per_unit)
            if raw.get("extend_lot_id") and any(float(o["hours"]) == hours for o in raw.get("extend_options") or []):
                raise ValueError("Этот срок уже есть среди продлений.")
            raw["hours_per_unit"] = hours
            self._commit_lot(str(lot_id), raw)

    def set_lot_note(self, lot_id, note):
        with _data_lock:
            raw = self._raw_lot(lot_id)
            raw["note"] = note.strip() or None
            self._commit_lot(str(lot_id), raw)

    def del_lot(self, lot_id):
        with _data_lock:
            self.lots.pop(str(lot_id), None)
            _save_settings()

    def rename_lot(self, old_id, new_id):
        old_id, new_id = str(old_id), str(new_id)
        with _data_lock:
            if old_id not in self.lots or new_id in self.lots or self.find_main_lot_by_configured_extend_id(new_id):
                return False
            self.lots[new_id] = self.lots.pop(old_id)
            value = self.lots[new_id]
            plan = value.get("upgrade_codes", {}) if isinstance(value, dict) else {}
            if old_id in plan:
                plan[new_id] = plan.pop(old_id)
            _save_settings()
            for order in ORDERS.values():
                if order.lot_id == old_id and order.status in (RentStatus.ACTIVE, RentStatus.BUSY):
                    order.lot_id = new_id
            _save_orders()
            return True

    def find_lot_id_by_tag(self, tag: str) -> Optional[str]:
        tag = _ntag(tag)
        for lid in self.lots:
            lc = self.get_lot(lid)
            if lc and _ntag(lc.tag) == tag:
                return lid
        return None

    def find_main_lot_by_configured_extend_id(self, raw_offer_id: str) -> Optional[str]:
        if not raw_offer_id:
            return None
        target = _ntag(raw_offer_id)
        for lid in self.lots:
            lc = self.get_lot(lid)
            if not lc:
                continue
            if lc.extend_lot_id and _ntag(str(lc.extend_lot_id)) == target:
                return lid
            for opt in (lc.extend_options or []):
                if _ntag(str(opt.get("lot_id"))) == target:
                    return lid
        return None

    def ensure_match_tag(self, lot_id: str) -> Optional[str]:
        with _data_lock:
            lid = str(lot_id)
            if not self.has_lot(lid):
                return None
            raw = self._raw_lot(lid)
            self._assign_markers(raw)
            if raw != self.lots[lid]:
                self._commit_lot(lid, raw)
            return raw["match_tag"]

    def get_review_rules(self) -> List[ReviewRule]:
        return sorted([ReviewRule(**r) for r in self.review_rules if isinstance(r, dict)],
                      key=lambda x: x.rent_hours)

    def add_review_rule(self, rent_hours: int, bonus_hours: float):
        self.review_rules = [r for r in self.review_rules
                             if not (isinstance(r, dict) and r.get("rent_hours") == rent_hours)]
        self.review_rules.append({"rent_hours": rent_hours, "bonus_hours": bonus_hours})
        _save_settings()

    def del_review_rule(self, rent_hours: int):
        self.review_rules = [r for r in self.review_rules
                             if not (isinstance(r, dict) and r.get("rent_hours") == rent_hours)]
        _save_settings()

    def get_bonus_for_hours(self, hours: float) -> float:
        bonus = 0.0
        for rule in self.get_review_rules():
            if hours >= rule.rent_hours:
                bonus = rule.bonus_hours
        return bonus

SETTINGS: Optional[Settings] = None
ACCOUNTS: List[AccountModel] = []
ORDERS: Dict[str, RentOrder] = {}
PWD_BACKUPS: Dict[str, Dict[str, Any]] = {}
PWD_BACKUP_LIMIT = 10
PWD_BACKUP_HUMAN_LIMIT = 20
_pwd_backup_lock = threading.Lock()
cardinal_ref: Optional[Cardinal] = None
tg_logs: Optional[Any] = None

_code_cooldowns: Dict[str, float] = {}
_cooldowns_lock = threading.Lock()
_processed_orders: Dict[str, float] = {}
_temp_storage: Dict[int, dict] = {}
_tag_queue_index: Dict[str, int] = {}
_tag_queue_lock = threading.Lock()
_data_lock = threading.RLock()
_processed_lock = threading.Lock()
# Изменение статуса может прийти сразу за NewOrderEvent, пока обрабатывается заказ.
# Только на время работы потока. Доступ под _data_lock.
_pending_events: Dict[str, List[str]] = {}
_toggling_tags: Set[str] = set()
_toggling_lock = threading.Lock()
_stop_event = threading.Event()



def _model_data(model):
    return model.model_dump() if hasattr(model, "model_dump") else model.dict()


def _save_settings():
    with _data_lock:
        _save_json("settings", _model_data(SETTINGS))

def _save_accounts():
    _save_json("accounts", [_model_data(a) for a in ACCOUNTS])

def _save_pwd_backups():
    _save_json("pwd_backups", PWD_BACKUPS)

def _record_password_backup(acc_id: int, login: str, password: str, source: str):
    if not password:
        return
    with _pwd_backup_lock:
        key = str(acc_id)
        entry = PWD_BACKUPS.setdefault(key, {"login": login, "bot": [], "human": []})
        entry["login"] = login
        rec = {"password": password, "changed_at": _fmt(_now())}
        if source == "bot":
            lst = entry.setdefault("bot", [])
            lst.append(rec)
            if len(lst) > PWD_BACKUP_LIMIT:
                del lst[: len(lst) - PWD_BACKUP_LIMIT]
        else:
            lst = entry.setdefault("human", [])
            lst.append(rec)
            if len(lst) > PWD_BACKUP_HUMAN_LIMIT:
                del lst[: len(lst) - PWD_BACKUP_HUMAN_LIMIT]
        _save_pwd_backups()

# Сохраняем прежний формат orders.json для совместимости с 1.2.1.
_market_flags = {}


def _save_orders():
    global _market_flags
    with _data_lock:
        _save_json("orders", {k: v.to_dict() for k, v in ORDERS.items()})
        flags = {k: {"partial_refund": o.partial_refund, "reopened": o.reopened}
                 for k, o in ORDERS.items() if o.partial_refund or o.reopened}
        if flags != _market_flags:
            _save_json("order_flags", flags)
            _market_flags = flags

def _cleanup_orders():
    removed = []
    with _data_lock:
        if len(ORDERS) <= MAX_ORDERS_STORED:
            return
        cutoff_dt = _now() - timedelta(days=ORDERS_MAX_AGE_DAYS)
        cutoff = _fmt(cutoff_dt)
        to_remove = [k for k, o in ORDERS.items()
                     if o.status in (RentStatus.FINISHED, RentStatus.REFUND) and o.created_at < cutoff]
        for k in to_remove:
            del ORDERS[k]
            removed.append(k)
        if len(ORDERS) > MAX_ORDERS_STORED:
            finished = sorted(
                [(k, o) for k, o in ORDERS.items() if o.status in (RentStatus.FINISHED, RentStatus.REFUND)],
                key=lambda x: x[1].created_at)
            while len(ORDERS) > MAX_ORDERS_STORED and finished:
                k, _ = finished.pop(0)
                del ORDERS[k]
                removed.append(k)
        _save_orders()
    with _processed_lock:
        for k in removed:
            _processed_orders.pop(k, None)

def _cleanup_processed():
    with _processed_lock:
        now = time.time()
        to_remove = [oid for oid, ts in _processed_orders.items() if now - ts > 3600]
        for oid in to_remove:
            del _processed_orders[oid]
        if len(_processed_orders) > MAX_PROCESSED_IDS:
            sorted_items = sorted(_processed_orders.items(), key=lambda x: x[1])
            to_remove = [oid for oid, _ in sorted_items[:len(_processed_orders)//2]]
            for oid in to_remove:
                del _processed_orders[oid]

def _cleanup_cooldowns():
    now_ts = time.time()
    with _cooldowns_lock:
        stale_after = max(CODE_COOLDOWN, SELLER_CALL_COOLDOWN) * 2
        stale = [k for k, v in _code_cooldowns.items() if now_ts - v > stale_after]
        for k in stale:
            del _code_cooldowns[k]
    with _data_lock:
        expired = [key for key, (_, until, _) in _extension_targets.items() if until <= now_ts]
        for key in expired:
            _extension_targets.pop(key, None)
        if expired:
            _save_links()

def _load_all():
    global SETTINGS, ACCOUNTS, ORDERS, PWD_BACKUPS, _market_flags
    raw = _load_json("settings")
    if "review_rules" in raw and isinstance(raw["review_rules"], dict):
        raw["review_rules"] = [{"rent_hours": int(k), "bonus_hours": v}
                                for k, v in raw["review_rules"].items()]
    # Больше не поддерживаем автоматическую выдачу после ошибки и пустые настройки.
    for obsolete in ("auto_free_on_error", "notification_preparing", "auto_extend"):
        raw.pop(obsolete, None)
    SETTINGS = Settings(**raw)
    changed = False
    for lid, val in list(SETTINGS.lots.items()):
        if isinstance(val, str):
            SETTINGS.lots[lid] = {"tag": _ntag(val)}
            changed = True
        elif isinstance(val, dict):
            changed |= "count" in val or "hours" in val or "tag" not in val
            val.pop("count", None)
            val.pop("hours", None)
            val.setdefault("tag", "default")
    d = _load_json("accounts")
    if isinstance(d, list):
        for a in d:
            a.pop("allowed_hours", None)
            a.pop("rent_hours", None)
        ACCOUNTS = [AccountModel(**a) for a in d]
    else:
        ACCOUNTS = []
    d = _load_json("orders")
    if isinstance(d, dict):
        for k, v in d.items():
            v.pop("acc_ids", None)
            v.pop("is_multi", None)
            v.setdefault("is_extension", False)
            v.setdefault("lot_id", None)
            v.setdefault("acc_login", "")
            v.setdefault("acc_tag", "")
            v.setdefault("buyer_confirmed", False)
        ORDERS = {k: RentOrder(**v) for k, v in d.items()}
    else:
        ORDERS = {}
    _market_flags = _load_json("order_flags")
    for oid, flags in _market_flags.items():
        if oid in ORDERS and isinstance(flags, dict):
            ORDERS[oid].partial_refund = bool(flags.get("partial_refund"))
            ORDERS[oid].reopened = bool(flags.get("reopened")) and not ORDERS[oid].buyer_confirmed
    # Прерывание процесса во время отправки не должно запускать таймер или повторную выдачу.
    interrupted = False
    for acc in ACCOUNTS:
        order = ORDERS.get(acc.current_order)
        if acc.status == RentStatus.BUSY or (order and order.status == RentStatus.BUSY):
            if order and order.status == RentStatus.BUSY:
                order.status = RentStatus.ERROR
            acc.status = RentStatus.ERROR
            acc.current_order = acc.owner = acc.owner_id = acc.owner_chat_id = None
            acc.rental_start = acc.rental_end = acc.allocated_hours = None
            interrupted = True
    if interrupted:
        _save_accounts()
        _save_orders()
    with _processed_lock:
        _processed_orders.update({oid: time.time() for oid in ORDERS.keys()})
    PWD_BACKUPS = _load_json("pwd_backups")
    if changed:
        _save_settings()
    _cleanup_orders()

_load_all()

class AccountRepo:
    @staticmethod
    def get(acc_id: int) -> Optional[AccountModel]:
        return next((a for a in ACCOUNTS if a.id == acc_id), None)

    @staticmethod
    def by_order(order_id: str) -> Optional[AccountModel]:
        return next((a for a in ACCOUNTS if a.current_order == order_id), None)

    @staticmethod
    def count_free(tag: str = None) -> Dict[str, int]:
        result = {}
        with _data_lock:
            snapshot = list(ACCOUNTS)
        for a in snapshot:
            if a.status != RentStatus.FREE:
                continue
            t = _ntag(a.tag)
            if tag is not None and t != _ntag(tag):
                continue
            result[t] = result.get(t, 0) + 1
        return result

    @staticmethod
    def claim_free(tag, order_id, buyer, buyer_id, chat_id, hours: float) -> Optional[AccountModel]:
        tag_n = _ntag(tag)
        with _data_lock:
            candidates = sorted(
                [a for a in ACCOUNTS if _ntag(a.tag) == tag_n and a.status == RentStatus.FREE
                 and (a.time_limit_hours is None or hours <= a.time_limit_hours)],
                key=lambda a: a.id
            )
            if not candidates:
                return None
            with _tag_queue_lock:
                raw_idx = _tag_queue_index.get(tag_n, 0)
                idx = raw_idx % len(candidates)
                _tag_queue_index[tag_n] = (idx + 1) % len(candidates)
            chosen = candidates[idx]
            chosen.status = RentStatus.BUSY
            chosen.access_count = 0
            chosen.current_order = order_id
            chosen.owner = buyer
            chosen.owner_id = buyer_id
            chosen.owner_chat_id = chat_id
            chosen.rental_start = chosen.rental_end = None
            chosen.allocated_hours = None
            _save_accounts()
            return chosen

    @staticmethod
    def add(login, password, mafile, tag) -> Tuple[bool, str]:
        tag = _ntag(tag)
        with _data_lock:
            if any(a.login.lower() == login.lower() for a in ACCOUNTS):
                return False, "Аккаунт уже существует"
            nid = max((a.id for a in ACCOUNTS), default=0) + 1
            ACCOUNTS.append(AccountModel(
                id=nid, login=login, password=password, mafile=mafile, tag=tag))
            _save_accounts()
        return True, f"Аккаунт {login} добавлен (ID: {nid}, тег: {tag})"

    @staticmethod
    def delete(acc_id: int) -> bool:
        with _data_lock:
            for i, a in enumerate(ACCOUNTS):
                if a.id == acc_id:
                    if a.current_order or a.status in (RentStatus.ACTIVE, RentStatus.BUSY):
                        return False
                    del ACCOUNTS[i]
                    _save_accounts()
                    with _acc_pwd_locks_mutex:
                        _acc_pwd_locks.pop(acc_id, None)
                    return True
        return False

    @staticmethod
    def allocated(acc) -> float:
        if acc.allocated_hours is not None:
            return acc.allocated_hours
        # Совместимость с уже начатыми арендами версии 1.2.1.
        if acc.rental_start and acc.rental_end:
            return max(0.0, (_parse(acc.rental_end) - _parse(acc.rental_start)).total_seconds() / 3600)
        order = ORDERS.get(acc.current_order)
        return max(order.hours if order else 0.0, AccountRepo.remaining_hours(acc))

    @staticmethod
    def remaining_hours(acc):
        if acc.status == RentStatus.FROZEN:
            return max(0.0, acc.frozen_remaining_seconds or 0) / 3600
        return max(0.0, (_parse(acc.rental_end) - _now()).total_seconds()) / 3600 if acc.rental_end else 0.0

    @staticmethod
    def can_extend(acc, hours):
        return bool(acc and hours > 0 and acc.rental_end
                    and acc.status in (RentStatus.ACTIVE, RentStatus.FROZEN)
                    and AccountRepo.remaining_hours(acc) > 0
                    and (acc.time_limit_hours is None
                         or AccountRepo.allocated(acc) + hours <= acc.time_limit_hours + 1e-9))

    @staticmethod
    def extend_rent(acc_id: int, hours: float) -> Optional[str]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not AccountRepo.can_extend(acc, hours):
                return None
            order = ORDERS.get(acc.current_order)
            if not order or order.status != RentStatus.ACTIVE or order.acc_id != acc_id:
                return None
            if acc.status == RentStatus.FROZEN:
                seconds = acc.frozen_remaining_seconds + hours * 3600
                end = _now() + timedelta(seconds=seconds)
                acc.frozen_remaining_seconds = seconds
            else:
                end = _parse(acc.rental_end) + timedelta(hours=hours)
            acc.allocated_hours = AccountRepo.allocated(acc) + hours
            acc.rental_end = _fmt(end)
            order.warned = False
            _save_accounts()
            _save_orders()
            return acc.rental_end

    @staticmethod
    def reactivate_for_bonus(order, hours: float) -> Optional[str]:
        with _data_lock:
            acc = AccountRepo.get(order.acc_id)
            if not acc or acc.status != RentStatus.FREE or (acc.time_limit_hours is not None and hours > acc.time_limit_hours):
                return None
            acc.status = RentStatus.ACTIVE
            acc.current_order = order.id
            acc.owner = order.buyer
            acc.owner_id = order.buyer_id
            acc.owner_chat_id = order.chat_id
            now = _now()
            acc.rental_start = _fmt(now)
            acc.rental_end = _fmt(now + timedelta(hours=hours))
            acc.allocated_hours = hours
            order.status = RentStatus.ACTIVE
            order.warned = False
            _save_orders()
            acc.access_count = 0
            _save_accounts()
            return acc.rental_end

    @staticmethod
    def release(acc_id: int, new_password: str = None, error: bool = False):
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return
            acc.status = RentStatus.ERROR if error else RentStatus.FREE
            acc.current_order = acc.owner = acc.owner_id = None
            acc.owner_chat_id = acc.rental_start = acc.rental_end = None
            acc.allocated_hours = None
            acc.access_count = 0
            if new_password:
                acc.password = new_password
                _record_password_backup(acc.id, acc.login, new_password, "bot")
            _save_accounts()
            if not error and SETTINGS and SETTINGS.auto_enable_lots and cardinal_ref:
                acc_tag_local = _ntag(acc.tag)
                free_after = len([a for a in ACCOUNTS
                                   if _ntag(a.tag) == acc_tag_local and a.status == RentStatus.FREE])
                if free_after == 1:
                    def _auto_enable_release(tag=acc_tag_local):
                        toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                        if toggled and tg_logs:
                            tg_logs.lots_auto_enabled(tag, toggled)
                    threading.Thread(target=_auto_enable_release, daemon=True).start()

    @staticmethod
    def reset_to_free(acc_id: int):
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return
            acc.status = RentStatus.FREE
            acc.current_order = acc.owner = acc.owner_id = None
            acc.owner_chat_id = acc.rental_start = acc.rental_end = None
            acc.allocated_hours = None
            acc.access_count = 0
            _save_accounts()

    @staticmethod
    def freeze_account(acc_id: int) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False
            if acc.status == RentStatus.ACTIVE and acc.rental_end:
                acc.allocated_hours = AccountRepo.allocated(acc)
                remaining = (_parse(acc.rental_end) - _now()).total_seconds()
                acc.frozen_remaining_seconds = max(remaining, 0.0)
                acc.frozen_from = RentStatus.ACTIVE
                acc.status = RentStatus.FROZEN
                _save_accounts()
                return True
            if acc.status == RentStatus.FREE:
                acc.frozen_remaining_seconds = None
                acc.frozen_from = RentStatus.FREE
                acc.status = RentStatus.FROZEN
                _save_accounts()
                return True
            return False

    @staticmethod
    def unfreeze_account(acc_id: int) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc or acc.status != RentStatus.FROZEN:
                return False
            if acc.frozen_from == RentStatus.FREE:
                acc.status = RentStatus.FREE
                acc.frozen_remaining_seconds = None
                acc.frozen_from = None
                _save_accounts()
                return True
            # По умолчанию (в т.ч. для старых данных без frozen_from) — считаем,
            # что заморозили активную аренду, восстанавливаем её как раньше.
            remaining = acc.frozen_remaining_seconds or 0.0
            acc.allocated_hours = AccountRepo.allocated(acc)
            acc.rental_end = _fmt(_now() + timedelta(seconds=remaining))
            acc.frozen_remaining_seconds = None
            acc.frozen_from = None
            acc.status = RentStatus.ACTIVE
            _save_accounts()
            return True

    @staticmethod
    def replace_account(old_acc_id: int) -> Tuple[Optional[AccountModel], Optional[AccountModel]]:
        with _data_lock:
            old_acc = AccountRepo.get(old_acc_id)
            if not old_acc or old_acc.status not in (RentStatus.ACTIVE, RentStatus.FROZEN):
                return old_acc, None
            remaining = AccountRepo.remaining_hours(old_acc)
            if remaining <= 0:
                return old_acc, None
            tag_n = _ntag(old_acc.tag)
            candidate = next(
                (a for a in ACCOUNTS if _ntag(a.tag) == tag_n
                 and a.status == RentStatus.FREE and a.id != old_acc.id
                 and (a.time_limit_hours is None or remaining <= a.time_limit_hours)),
                None
            )
            if not candidate:
                return old_acc, None
            candidate.status = old_acc.status
            candidate.current_order = old_acc.current_order
            candidate.owner = old_acc.owner
            candidate.owner_id = old_acc.owner_id
            candidate.owner_chat_id = old_acc.owner_chat_id
            candidate.rental_start = _fmt(_now())
            candidate.allocated_hours = remaining
            old_acc.allocated_hours = None
            candidate.rental_end = old_acc.rental_end
            candidate.access_count = 0
            candidate.frozen_remaining_seconds = old_acc.frozen_remaining_seconds
            candidate.frozen_from = old_acc.frozen_from
            old_acc.frozen_from = None
            order_id = old_acc.current_order
            old_acc.status = RentStatus.ERROR
            old_acc.current_order = old_acc.owner = old_acc.owner_id = None
            old_acc.owner_chat_id = old_acc.rental_start = old_acc.rental_end = None
            old_acc.access_count = 0
            old_acc.frozen_remaining_seconds = None
            if order_id and order_id in ORDERS:
                ORDERS[order_id].update(acc_id=candidate.id, acc_login=candidate.login,
                                         acc_tag=_ntag(candidate.tag))
            _save_accounts()
            return old_acc, candidate

    @staticmethod
    def manual_assign(acc_id: int, buyer: str, hours: float) -> Optional[AccountModel]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc or acc.status != RentStatus.FREE:
                return None
            oid = f"manual_{acc_id}_{int(time.time())}"
            now = _now()
            acc.status = RentStatus.ACTIVE
            acc.current_order = oid
            acc.owner = buyer
            acc.owner_id = acc.owner_chat_id = None
            acc.allocated_hours = hours
            acc.rental_start = _fmt(now)
            acc.rental_end = _fmt(now + timedelta(hours=hours))
            acc.access_count = 0
            ORDERS[oid] = RentOrder(id=oid, chat_id=None, buyer=buyer, buyer_id=0,
                                    acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
                                    hours=hours, status=RentStatus.ACTIVE)
            _save_accounts()
            _save_orders()
            return acc

    @staticmethod
    def set_password(acc_id: int, new_password: str) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False
            acc.password = new_password
            _save_accounts()
            _record_password_backup(acc.id, acc.login, new_password, "human")
            return True

    @staticmethod
    def set_password_bot(acc_id: int, new_password: str) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False
            acc.password = new_password
            _save_accounts()
            _record_password_backup(acc.id, acc.login, new_password, "bot")
            return True

    @staticmethod
    def set_mafile(acc_id: int, mafile: Dict[str, Any]) -> Tuple[bool, str]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False, "Аккаунт не найден"
            missing = _validate_mafile(mafile)
            if missing:
                return False, f"Отсутствует в maFile: {', '.join(missing)}"
            acc.mafile = mafile
            new_login = mafile.get("account_name")
            if isinstance(new_login, str) and new_login.strip():
                acc.login = new_login.strip()
            _save_accounts()
            return True, ""

    @staticmethod
    def get_stats() -> dict:
        with _data_lock:
            result = dict.fromkeys(ICON_STATUS, 0)
            for account in ACCOUNTS:
                result[account.status] = result.get(account.status, 0) + 1
            result["total"] = len(ACCOUNTS)
            return result

    @staticmethod
    def all_tags() -> List[str]:
        return list({_ntag(a.tag) for a in ACCOUNTS})

    @staticmethod
    def current_rents() -> List[Tuple[RentOrder, AccountModel]]:
        """Владельца определяет текущая аренда, а не история продлений."""
        now = _now()
        with _data_lock:
            pairs = []
            for acc in ACCOUNTS:
                order = ORDERS.get(acc.current_order)
                if (acc.status != RentStatus.ACTIVE or not order or order.is_extension
                        or order.status != RentStatus.ACTIVE or order.acc_id != acc.id
                        or not acc.rental_end or not _valid_rental_end(acc.rental_end, now)
                        or (acc.owner_id and acc.owner_id != order.buyer_id)):
                    continue
                pairs.append((order, acc))
            return sorted(pairs, key=lambda pair: pair[0].created_at)

    @staticmethod
    def find_active_by_buyer(buyer_id: int, tag: str = None) -> Optional[RentOrder]:
        if not buyer_id:
            return None
        return next((o for o, a in AccountRepo.current_rents() if o.buyer_id == buyer_id
                     and (tag is None or _ntag(a.tag) == _ntag(tag))), None)

    @staticmethod
    def find_order_by_chat(chat_id, author_id=None, author_name=None) -> Optional[RentOrder]:
        name = (author_name or "").strip().casefold()
        for order, _ in reversed(AccountRepo.current_rents()):
            if order.buyer_id:
                if author_id and order.buyer_id == author_id:
                    return order
                continue
            if order.chat_id and str(order.chat_id) != str(chat_id):
                continue
            if name and order.buyer.strip().casefold() == name:
                return order
        return None

    @staticmethod
    def find_tag_by_chat(chat_id, author_id=None, author_name=None) -> Optional[str]:
        order = AccountRepo.find_order_by_chat(chat_id, author_id, author_name)
        if order:
            acc = AccountRepo.get(order.acc_id)
            if acc:
                return _ntag(acc.tag)
        return None

class TgLogs:
    def __init__(self, c: Cardinal):
        self.c = c
        self.bot = c.telegram.bot

    def _send(self, text):
        for uid in self.c.telegram.authorized_users:
            try:
                self.bot.send_message(uid, f"⚡ <b>ASR+ v{VERSION}</b>\n{text}", parse_mode="HTML")
            except Exception:
                pass

    def order_completed(self, order, login):
        if SETTINGS.notification_order_completed:
            acc = AccountRepo.get(order.acc_id)
            end_time = (acc.rental_end if acc else None) or "—"
            self._send(
                f"✅ Новый заказ выдан\n"
                f"∟ Заказ: #{order.id[:12]}...\n"
                f"∟ Покупатель: <b>{order.buyer}</b>\n"
                f"∟ Аккаунт: <code>{login}</code>\n"
                f"∟ Часов: <code>{_fmt_hours(order.hours)}</code>\n"
                f"∟ Аренда до: <code>{end_time}</code>\n"
                f"━━━━━━━━━━━━━━━━━━━━━━\n"
                f"<i>© ASR+ by @DzhantDev</i>"
            )

    def error(self, msg):
        if SETTINGS.notification_error:
            self._send(f"❌ Ошибка: {msg}")

    def refund(self, order_id, reason):
        if SETTINGS.notification_refund:
            self._send(f"💰 Возврат #{order_id[:12]}...\n∟ Причина: {reason}")

    def lots_auto_disabled(self, tag: str, lot_ids: List[str]):
        self._send(f"🔴 Авто-выключение лотов\n∟ Тег: <code>{tag}</code>\n∟ Лоты: {', '.join(f'#{lid}' for lid in lot_ids)}")

    def lots_auto_enabled(self, tag: str, lot_ids: List[str]):
        self._send(f"🟢 Авто-включение лотов\n∟ Тег: <code>{tag}</code>\n∟ Лоты: {', '.join(f'#{lid}' for lid in lot_ids)}")

    def seller_called(self, chat_id, buyer: str, order_id: str = ""):
        chat_url = FUNPAY_CHAT_URL.format(chat_id)
        order_line = f"∟ Заказ: #{order_id[:12]}...\n" if order_id else ""
        self._send(
            f"📞 <b>Покупатель зовёт продавца!</b>\n"
            f"∟ Покупатель: <b>{buyer}</b>\n"
            f"{order_line}"
            f"∟ Чат: <a href=\"{chat_url}\">открыть чат</a>\n"
            f"━━━━━━━━━━━━━━━━━━━━━━\n"
            f"<i>© ASR+ by @DzhantDev</i>"
        )

def _tmpl(template: str, **kw) -> str:
    r = template
    if "hours" in kw:
        try:
            kw.setdefault("hours_word", _hours_word(float(kw["hours"])))
        except Exception:
            kw.setdefault("hours_word", "часов")
    for k, v in sorted(kw.items(), key=lambda x: len(x[0]), reverse=True):
        r = r.replace(f"${k}", str(v))
    return r

def _send_fp(c, chat_id, text) -> bool:
    if not chat_id or not text:
        return False
    try:
        sent = c.send_message(chat_id, text)
        return bool(sent) and (not isinstance(sent, (list, tuple)) or all(sent))
    except Exception as e:
        logger.warning(f"[ASRplus] send_message: {type(e).__name__}")
        return False

def _do_refund(c, order_id, bypass_autoback_gate: bool = False) -> bool:
    with _data_lock:
        existing = ORDERS.get(order_id)
        if _payment_cancelled(order_id) or (existing and (existing.partial_refund or existing.status == RentStatus.REFUND)):
            return False
    if not bypass_autoback_gate and not (SETTINGS and SETTINGS.autoback_on_error):
        logger.debug(f"[ASRplus] _do_refund #{order_id}: авто-возврат выключен, пропуск")
        return False
    try:
        c.account.refund(order_id)
        return True
    except Exception as e:
        logger.warning(f"[ASRplus] _do_refund #{order_id}: FunPay отклонил возврат — {_safe_err(e)}")
        return False

def _tag_links(main_id, cfg):
    if not cfg:
        return {}
    result = {str(main_id): cfg.match_tag}
    if cfg.extend_lot_id:
        result[str(cfg.extend_lot_id)] = cfg.extend_write_tag
    for opt in cfg.extend_options:
        if opt.get("lot_id"):
            result[str(opt["lot_id"])] = opt.get("write_tag")
    return result


def _descriptions(fields):
    result = {}
    for key in ("description_ru", "description_en"):
        value = getattr(fields, key, None)
        if isinstance(value, str) and value.strip():
            result[key] = value
    return result or {"description_ru": ""}


def _has_rent(descriptions):
    return any(_RENT_RE.search(text or "") for text in descriptions)


def _without_marker(desc, tag):
    if not tag:
        return desc
    code = _marker_text(tag)
    if code.startswith("#"):
        return re.sub(re.escape(code) + r"(?![\w-])", "", desc, flags=re.I).rstrip()
    return "".join(line for line in desc.splitlines(keepends=True)
                   if line.strip() != code).rstrip()


def _write_tag_to_funpay_lot(c, funpay_lot_id, tag, main_id=None, *, remove=()):
    lid = str(funpay_lot_id)
    with _offer_lock(lid):
        try:
            if main_id is not None:
                links = _tag_links(main_id, SETTINGS.get_lot(main_id))
                if not tag or (links.get(lid) != tag and links.get(lid) not in remove):
                    return False, "Привязка уже изменилась."
            lf = c.account.get_lot_fields(int(lid))
            if not lf:
                return False, "Лот недоступен."
            descriptions = _descriptions(lf)
            if _has_rent(descriptions.values()):
                return False, "В описании есть метка Rent. Лот другого плагина оставлен без изменений."
            code = _marker_text(tag)
            if not tag or not (_CODE_RE.fullmatch(code) or _OLD_CODE_RE.fullmatch(code)):
                return False, "Некорректная метка."
            changed = False
            for key, desc in descriptions.items():
                text = desc
                for previous in remove:
                    if previous and _ntag(previous) in _markers(text):
                        text = _without_marker(text, previous)
                if main_id is not None and str(main_id) != lid:
                    # Старый «Авто ID» мог дописать основную метку в продление.
                    text = _without_marker(text, links.get(str(main_id)))
                remaining = _markers(text)
                if remaining - {_ntag(tag)}:
                    return False, "Есть другая метка. Проверьте описание перед записью."
                if _ntag(tag) not in remaining:
                    text = (text.rstrip() + "\n" if text.strip() else "") + code
                if text != desc:
                    setattr(lf, key, text)
                    changed = True
            if changed:
                if c.account.save_lot(lf) is False:
                    return False, "FunPay отклонил изменение."
                _invalidate_lots_cache()
            return True, f"Метка {code} записана." if changed else f"Метка {code} уже есть."
        except Exception as exc:
            return False, f"Ошибка записи метки. {_safe_err(exc)}"


def _sync_markers(c, lid, only=None):
    lid = str(lid)
    with _data_lock:
        main_tag = SETTINGS.ensure_match_tag(lid)
        links = _tag_links(lid, SETTINGS.get_lot(lid))
    if not main_tag or (only is not None and str(only) not in links):
        return False, None, "Лот уже отвязан."
    failures = []
    for offer, tag in links.items():
        if only is not None and offer != str(only):
            continue
        ok, msg = _write_tag_to_funpay_lot(c, offer, tag, lid)
        if not ok:
            failures.append(f"#{offer} · {_marker_text(tag)} — {msg}")
    if failures:
        return False, main_tag, "\n".join(failures)
    return True, main_tag, "Метки на FunPay актуальны."


def _needs_upgrade(lid, cfg):
    return any(not value or not _CODE_RE.fullmatch(value) for value in _tag_links(lid, cfg).values())


def _upgrade_plan(lid):
    # Резервируем коды до сетевых вызовов. Прерванное обновление можно продолжить.
    with _data_lock:
        raw = SETTINGS._raw_lot(lid)
        SETTINGS._assign_markers(raw)
        cfg = SETTINGS.get_lot(lid)
        links = _tag_links(lid, cfg)
        plan = {key: pair for key, pair in (raw.get("upgrade_codes") or {}).items()
                if links.get(key) == pair["old"]}
        base = raw["match_tag"]
        if not _CODE_RE.fullmatch(base):
            base = raw.get("extension_base") or SETTINGS._allocate_base()
            raw["extension_base"] = base
        used = set(links.values()) | {pair["new"] for pair in plan.values()}
        # Учитываем коды, только что выданные продлениям без старой метки.
        used.add(raw.get("extend_write_tag"))
        used.update(opt.get("write_tag") for opt in raw.get("extend_options") or [])
        index = 0
        for offer, old in links.items():
            if not old or _CODE_RE.fullmatch(old) or offer in plan:
                continue
            code = base
            if offer != lid:
                while True:
                    code = f"{base}-E" + (str(index) if index else "")
                    index += 1
                    if code not in used:
                        break
            used.add(code)
            plan[offer] = {"old": old, "new": code, "parent": cfg.match_tag}
        raw["next_extension"] = max(raw.get("next_extension", 0), index)
        raw["upgrade_codes"] = plan
        SETTINGS._commit_lot(lid, raw)
        return plan


def _upgrade_markers(c, lid):
    lid = str(lid)
    before = _tag_links(lid, SETTINGS.get_lot(lid))
    plan = _upgrade_plan(lid)
    problems = []
    for offer, pair in plan.items():
        with _offer_lock(offer):
            with _data_lock:
                cfg = SETTINGS.get_lot(lid)
                if _tag_links(lid, cfg).get(offer) != pair["old"]:
                    continue
                if set(_offer_bindings(offer)) != {lid}:
                    problems.append(f"#{offer} — проверьте общую привязку продления.")
                    continue
            remove = (pair["old"], pair["parent"]) if offer != lid else (pair["old"],)
            ok, msg = _write_tag_to_funpay_lot(c, offer, pair["new"], lid, remove=remove)
            if not ok:
                problems.append(f"#{offer} — {msg}")
                if offer == lid:
                    break
                continue
            with _data_lock:
                if _tag_links(lid, SETTINGS.get_lot(lid)).get(offer) != pair["old"]:
                    continue
                raw = SETTINGS._raw_lot(lid)
                if offer == lid:
                    raw["match_tag"] = pair["new"]
                if str(raw.get("extend_lot_id")) == offer:
                    raw["extend_write_tag"] = pair["new"]
                for opt in raw.get("extend_options") or []:
                    if str(opt["lot_id"]) == offer:
                        opt["write_tag"] = pair["new"]
                raw.get("upgrade_codes", {}).pop(offer, None)
                SETTINGS._commit_lot(lid, raw)
    # Старый вариант мог сохраниться без write_tag после сбоя записи.
    if not problems:
        for offer, old in before.items():
            if not old:
                ok, _, detail = _sync_markers(c, lid, only=offer)
                if not ok:
                    problems.append(detail)
    return problems


def _auto_write_match_tag(c, lot_id):
    return _sync_markers(c, lot_id)


def _unlink_extend_lot(c, ext_lot_id, tag=None, *, disable=True):
    if not ext_lot_id or c is None:
        return
    lid = str(ext_lot_id)
    with _offer_lock(lid):
        with _data_lock:
            if _offer_bindings(lid):
                return
            for key in list(_extension_targets):
                if key[1] == lid:
                    _extension_targets.pop(key, None)
            _save_links()
        _cancel_extend_lot_timer(lid)
        try:
            lf = c.account.get_lot_fields(int(lid))
            if not lf or _has_rent(_descriptions(lf).values()):
                return
            changed = False
            for key, desc in _descriptions(lf).items():
                if tag and _ntag(tag) in _markers(desc):
                    setattr(lf, key, _without_marker(desc, tag))
                    changed = True
            if disable and lf.active:
                lf.active = False
                changed = True
            if changed:
                c.account.save_lot(lf)
                _invalidate_lots_cache()
        except Exception as exc:
            logger.warning("[ASRplus] Отвязка лота #%s: %s", lid, _safe_err(exc))
            if tg_logs:
                tg_logs.error(f"Лот #{_esc(lid)} отвязан в ASR+. Проверьте метку и статус на FunPay.")


def _unlink_group(c, lid, cfg):
    for offer, tag in _tag_links(lid, cfg).items():
        _unlink_extend_lot(c, offer, tag, disable=(offer != str(lid)))


def _offer_ids(order):
    return {str(value).strip() for attr in ("offer_id", "lot_id")
            if (value := getattr(order, attr, None)) not in (None, "", 0, "0")}


def _order_details(c, order):
    # Cardinal 0.1.18.2 уже передал полный Order. В старых сборках проверяем
    # кэш карточки, затем при необходимости один раз загружаем OrderShortcut.
    if getattr(order, "is_event_order", False) or hasattr(order, "full_description"):
        return order
    if _offer_ids(order):
        return order
    full = getattr(order, "_order", None)
    if full is None:
        try:
            full = c.account.get_order(order.id)
        except Exception:
            return None
    if full is None or str(getattr(full, "id", order.id)) != str(order.id):
        return None
    return full


def _resolve_offer(order, full):
    with _data_lock:
        return _match_order_locked(order, full)


def _match_order_locked(order, full):
    """Не распознаём заказы по названию, категории, обычному тегу или ссылкам."""
    if full is None or not SETTINGS.lots:
        return None
    descriptions = [getattr(full, "short_description", ""), getattr(full, "full_description", "")]
    fallback = getattr(full, "api_description", "") or ""
    if not fallback and not any(descriptions):
        try:
            fallback = getattr(full, "description", "") or getattr(order, "description", "")
        except (ValueError, TypeError, AttributeError):
            fallback = ""
    if _has_rent([*descriptions, fallback, getattr(order, "api_description", "")]):
        return None
    ids = _offer_ids(full) | _offer_ids(order)
    if len(ids) > 1:
        return None
    direct = next(iter(ids), None)
    if direct and not re.fullmatch(r"[1-9][0-9]{0,18}", direct):
        return None
    # Обычный заголовок лота не служит идентификатором. Сохраняем старые #id.
    markers = _markers(descriptions[1])
    markers.update(m.lower() for m in _OLD_CODE_RE.findall(descriptions[0] or ""))
    if not any(descriptions):
        markers = _markers(fallback)
    if not markers:
        return direct if direct and _offer_bindings(direct) else None
    if len(markers) > 1:
        return None

    matches = set()
    for main_id in list(SETTINGS.lots):
        cfg = SETTINGS.get_lot(main_id)
        if not cfg:
            continue
        for offer, marker in _tag_links(main_id, cfg).items():
            if marker and _ntag(marker) in markers:
                matches.add(offer)
    if direct:
        # Чужая метка никогда не перенаправляет заказ на другой лот.
        return direct if matches == {direct} else None
    return matches.pop() if len(matches) == 1 else None


def _offer_bindings(offer_id):
    """У одного лота продления могут быть несколько основных лотов."""
    result = {}
    for main_id in list(SETTINGS.lots):
        cfg = SETTINGS.get_lot(main_id)
        if not cfg:
            continue
        if str(main_id) == offer_id:
            result[str(main_id)] = cfg
        if cfg.extend_lot_id == offer_id or any(str(opt.get("lot_id")) == offer_id
                                                for opt in cfg.extend_options):
            result[str(main_id)] = cfg
    return result


def _build_stock_message(tag: str = None) -> str:
    free_counts = AccountRepo.count_free(tag)
    if not free_counts:
        return SETTINGS.messages.stock_empty
    lines = [f"∟ {t}: {cnt} шт." for t, cnt in sorted(free_counts.items())]
    return _tmpl(SETTINGS.messages.stock_info, stock_list="\n".join(lines))

PASSWORD_CHANGE_MAX_RETRIES = 4
PASSWORD_CHANGE_RETRY_DELAY = 10

def _change_password_with_retry(acc) -> str:
    attempt = 0
    last_exc = None
    while attempt <= PASSWORD_CHANGE_MAX_RETRIES:
        try:
            return change_password_sync(acc.mafile, acc.password, acc.id)
        except Exception as e:
            last_exc = e
            code, desc, is_transient = _classify_error(e)
            if not is_transient or attempt == PASSWORD_CHANGE_MAX_RETRIES:
                raise
            delay = PASSWORD_CHANGE_RETRY_DELAY * (attempt + 1)
            logger.warning(
                f"[ASRplus] Смена пароля {acc.login}: временная ошибка [{code}] {desc} — "
                f"повтор {attempt + 1}/{PASSWORD_CHANGE_MAX_RETRIES} через {delay}с"
            )
            time.sleep(delay)
            attempt += 1
    raise last_exc

def _get_buyer_active_targets(buyer_id: int) -> List[Tuple[Any, Any]]:
    if not buyer_id:
        return []
    return [(o, acc) for o, acc in AccountRepo.current_rents() if o.buyer_id == buyer_id]


def _effective_extend_lot_id(lot_cfg: "LotConfig") -> Optional[str]:
    if not lot_cfg:
        return None
    return lot_cfg.extend_lot_id

def _effective_extend_options(lot_cfg):
    if not lot_cfg:
        return []
    opts = []
    seen = set()
    for item in lot_cfg.extend_options:
        try:
            lid = _offer_number(item.get("lot_id"))
            hours = _hours_value(item.get("hours"))
        except (ValueError, TypeError):
            continue
        if lid not in seen:
            opts.append({"lot_id": lid, "hours": hours, "write_tag": item.get("write_tag")})
            seen.add(lid)
    if lot_cfg.extend_lot_id and lot_cfg.extend_lot_id not in seen:
        opts.append({"lot_id": lot_cfg.extend_lot_id, "hours": lot_cfg.hours_per_unit,
                     "write_tag": lot_cfg.extend_write_tag, "legacy": True})
    return sorted(opts, key=lambda o: o["hours"])


_extension_targets: Dict[Tuple[int, str], Tuple[str, float, float]] = {}


def _save_links():
    # Только действующие ссылки. Под _data_lock, без данных доступа к аккаунтам.
    try:
        _save_json("extension_links", {"links": [[buyer, ext, oid, until, rate]
                   for (buyer, ext), (oid, until, rate) in _extension_targets.items()]})
    except OSError as exc:
        logger.warning("[ASRplus] Не удалось сохранить ссылки продления: %s", _safe_err(exc))


def _restore_links(c):
    if _stop_event.is_set():
        return
    try:
        entries = _load_json("extension_links").get("links", [])
    except (OSError, RuntimeError) as exc:
        logger.warning("[ASRplus] Не удалось загрузить ссылки продления: %s", _safe_err(exc))
        return
    if not isinstance(entries, list):
        return
    deadlines = {}
    now = time.time()
    with _data_lock:
        for row in entries:
            try:
                buyer, ext, oid, until, rate = row
                ext, buyer, until = _offer_number(ext), int(buyer), float(until)
                rate = _hours_value(rate)
                if not math.isfinite(until) or SETTINGS.has_lot(ext) or not SETTINGS.find_main_lot_by_configured_extend_id(ext):
                    continue
                deadlines.setdefault(ext, now)
                order = ORDERS.get(oid)
                if (order and order.buyer_id == buyer and order.status == RentStatus.ACTIVE
                        and ext in _extension_ids(SETTINGS.get_lot(order.lot_id)) and until > now):
                    until = min(until, now + EXTEND_LOT_TIMEOUT)
                    _extension_targets[buyer, ext] = (oid, until, rate)
                    deadlines[ext] = max(deadlines[ext], until)
            except (TypeError, ValueError, OverflowError):
                continue
    for ext, until in deadlines.items():
        _schedule_extend_lot_disable(c, ext, delay=max(0, until - time.time()))


def _extension_rate(cfg, offer_id):
    for opt in cfg.extend_options:
        if str(opt.get("lot_id")) == offer_id:
            return float(opt["hours"])
    return cfg.hours_per_unit if cfg.extend_lot_id == offer_id else None


def _enable_extend_lot_target(c, order, extend_lot_id, hard_timer=True, expected_hours=None):
    if not extend_lot_id:
        return None
    ext = str(extend_lot_id)

    def valid():
        acc = AccountRepo.get(order.acc_id)
        cfg = SETTINGS.get_lot(order.lot_id)
        hours = _extension_rate(cfg, ext) if cfg else None
        return (hours and (expected_hours is None or expected_hours == hours)
                and order.status == RentStatus.ACTIVE and acc and acc.current_order == order.id
                and acc.status == RentStatus.ACTIVE and AccountRepo.can_extend(acc, hours))

    with _offer_lock(ext):
        with _data_lock:
            if _stop_event.is_set() or not valid():
                return None
        if not _toggle_single_lot(c, ext, True):
            if tg_logs:
                tg_logs.error(f"Продление #{_esc(ext)} не удалось включить на FunPay. Ссылка не отправлена.")
            return None
        with _data_lock:
            ready = valid()
            if ready:
                rate = _extension_rate(SETTINGS.get_lot(order.lot_id), ext)
                _extension_targets[order.buyer_id, ext] = (order.id, time.time() + EXTEND_LOT_TIMEOUT, rate)
                _save_links()
        if not ready:
            _disable_unused_extension(c, ext)
            return None
        if hard_timer:
            _schedule_extend_lot_disable(c, ext, order.id)
        return FUNPAY_LOT_URL.format(lot_id=ext)


def _disable_unused_extension(c, ext, timer=None):
    with _offer_lock(ext):
        if _stop_event.is_set():
            return
        if timer is not None:
            with _extend_lot_timers_lock:
                if _extend_lot_timers.get(ext) is not timer:
                    return
                _extend_lot_timers.pop(ext, None)
        with _data_lock:
            if SETTINGS.has_lot(ext) or not SETTINGS.find_main_lot_by_configured_extend_id(ext):
                return
            if any(lid == ext and until > time.time() for (_, lid), (_, until, _) in _extension_targets.items()):
                return
        _cancel_extend_lot_timer(ext)
        if not _toggle_single_lot(c, ext, False):
            if tg_logs:
                tg_logs.error(f"Проверьте лот продления #{_esc(ext)}. Не удалось его отключить.")
            return
        with _data_lock:
            for key in list(_extension_targets):
                if key[1] == ext:
                    _extension_targets.pop(key, None)
            _save_links()


def _enable_extend_lot(c, order, hard_timer: bool = True) -> Optional[str]:
    lot_cfg = SETTINGS.get_lot(order.lot_id) if order.lot_id else None
    extend_lot_id = _effective_extend_lot_id(lot_cfg)
    return _enable_extend_lot_target(c, order, extend_lot_id, hard_timer=hard_timer)

_extend_choice_pending: Dict[int, Dict[str, Any]] = {}
_extend_choice_lock = threading.Lock()
EXTEND_CHOICE_TIMEOUT = 300

_extend_account_choice_pending: Dict[int, Dict[str, Any]] = {}
_extend_account_choice_lock = threading.Lock()
EXTEND_ACCOUNT_CHOICE_TIMEOUT = 300

def _fmt_hours(h) -> str:
    try:
        h = float(h)
        return (f"{h:.0f}" if h == int(h) else f"{h:g}")
    except Exception:
        return str(h)

def _notify_rent_ending_soon(c, order):
    if not order.chat_id:
        return
    with _data_lock:
        acc = AccountRepo.get(order.acc_id)
        if not acc or acc.current_order != order.id or acc.status != RentStatus.ACTIVE or order.warned:
            return
        end = acc.rental_end
        if not end or not 0 < (_parse(end) - _now()).total_seconds() < 600:
            return
        targets = _get_buyer_active_targets(order.buyer_id)
    text = SETTINGS.messages.warning
    if len(targets) > 1:
        cfg = SETTINGS.get_lot(order.lot_id)
        ext = _effective_extend_lot_id(cfg)
        # Одинаковая ссылка для двух аренд не указывает, какую из них продлевать.
        shared = ext and sum(ext in _extension_ids(SETTINGS.get_lot(o.lot_id))
                             for o, _ in targets) > 1
        link = _enable_extend_lot(c, order) if ext and not shared else None
        if link:
            text = _tmpl(SETTINGS.messages.warning_multi, accounts_list=f"{acc.login} - {link}")
        else:
            text = f"Аккаунт: {acc.login}\n{text}"
    if _send_fp(c, order.chat_id, text):
        with _data_lock:
            if acc.current_order == order.id and acc.rental_end == end:
                order.update(warned=True)

def _recover_account(c, acc, order, reason):
    if order and acc.current_order != order.id:
        return
    if reason == "TIME" and (acc.status != RentStatus.ACTIVE or not acc.rental_end
                             or _parse(acc.rental_end) > _now()):
        return

    try:
        np = _change_password_with_retry(acc)
    except Exception as e:
        code, desc, _ = _classify_error(e)
        logger.error(f"[ASRplus] Смена пароля {acc.login}: [{code}] {desc}")
        AccountRepo.release(acc.id, error=True)
        detail = ""
        if order and (order.status == RentStatus.REFUND or reason == "REFUND_EXT"):
            order.update(status=RentStatus.REFUND)
            detail = "Возврат уже оформлен."
        elif order and reason == "TIME":
            order.update(status=RentStatus.FINISHED)
            detail = "Срок аренды истёк. Возврат не выполнялся."
        elif order and _do_refund(c, order.id):
            order.update(status=RentStatus.REFUND)
            detail = "Оформлен возврат."
        elif order:
            order.update(status=RentStatus.ERROR)
            detail = "Возврат не выполнен."
        # При ручной остановке результат уже выводится в диалоге продавца.
        if tg_logs and reason != "MANUAL_STOP":
            ref = f" #{_esc(order.id)}" if order else ""
            tg_logs.error(f"Не удалось сменить пароль <b>{_esc(acc.login)}</b>{ref}.\n"
                          f"[{code}] {_esc(desc, 350)}\n{detail} Смените пароль вручную.")
        return detail

    AccountRepo.release(acc.id, np)
    if order and order.status != RentStatus.REFUND:
        order.update(status=RentStatus.REFUND if reason == "REFUND_EXT" else RentStatus.FINISHED)
        if reason == "TIME" and order.chat_id:
            _send_fp(c, order.chat_id, _tmpl(SETTINGS.messages.rent_over, id=order.id))

def _stats_text() -> str:
    with _data_lock:
        orders = list(ORDERS.values())
    finished = [o for o in orders if o.status == RentStatus.FINISHED]
    lines = ["📊 <b>Статистика</b>", "", "Завершённые заказы по дате покупки"]
    for title, days in [("24 часа", 1), ("7 дней", 7), ("30 дней", 30), ("Всего", None)]:
        cutoff = _fmt(_now() - timedelta(days=days)) if days else ""
        rows = [o for o in finished if o.created_at >= cutoff]
        hours = _fmt_hours(sum(o.hours for o in rows))
        lines.append(f"{title}  ·  <b>{len(rows)}</b>  ·  {hours} ч")
    lines.extend(["", f"Возвратов  {sum(o.status == RentStatus.REFUND for o in orders)}",
                  f"Продлений  {sum(o.is_extension for o in orders)}"])
    return "\n".join(lines)

def _order_detail_text(order_id: str):
    o = ORDERS.get(order_id)
    if not o:
        return "❌ Заказ не найден", None
    status_map = {
        RentStatus.FINISHED: "✅ Завершён", RentStatus.REFUND: "💰 Возврат",
        RentStatus.ACTIVE: "👤 Активна", RentStatus.ERROR: "❌ Ошибка"
    }
    st = status_map.get(o.status, o.status)
    acc = AccountRepo.get(o.acc_id)
    acc_name = acc.login if acc else (o.acc_login or f"#{o.acc_id}")
    order_url = FUNPAY_ORDER_URL.format(o.id)
    txt = f"📋 <b>Заказ <a href='{order_url}'>#{o.id}</a></b>\n\n"
    txt += f"∟ Статус: <b>{st}</b>\n"
    txt += f"∟ Покупатель: <code>{_esc(o.buyer)}</code>\n"
    txt += f"∟ Аккаунт: <code>{_esc(acc_name)}</code>\n"
    if o.lot_id:
        txt += f"∟ Лот: <code>{_esc(o.lot_id)}</code>\n"
    txt += f"∟ Тег: <code>{_esc(o.acc_tag or '—')}</code>\n"
    txt += f"∟ Часов: <code>{o.hours}</code>\n"
    txt += f"∟ Создан: <code>{o.created_at[:19]}</code>\n"
    if o.partial_refund:
        txt += "∟ 💸 Частичный возврат на FunPay\n"
    if o.reopened:
        txt += "∟ 🔄 Заказ открыт повторно\n"
    if o.is_extension:
        txt += "∟ Тип: 🔄 Продление\n"
    if acc and acc.rental_end and o.status == RentStatus.ACTIVE:
        txt += f"∟ Осталось: <code>{_remaining_str(acc.rental_end)}</code>\n"
    if o.chat_id:
        chat_url = FUNPAY_CHAT_URL.format(o.chat_id)
        txt += f"∟ Чат: <a href='{chat_url}'>Перейти</a>\n"
    return txt, o

def _extension_ids(cfg):
    if not cfg:
        return set()
    result = {str(opt["lot_id"]) for opt in cfg.extend_options if opt.get("lot_id")}
    if cfg.extend_lot_id:
        result.add(cfg.extend_lot_id)
    return result


def _positive_decimal(value):
    try:
        n = Decimal(str(value).strip().replace(",", "."))
    except (InvalidOperation, ValueError):
        raise ValueError("Некорректное количество или длительность") from None
    if not n.is_finite() or n <= 0:
        raise ValueError("Количество и длительность должны быть положительными")
    return n


def _order_quantity(order, full):
    for source in (full, order):
        for key in ("amount", "quantity"):
            value = getattr(source, key, None)
            if value is not None and value != "":
                return _positive_decimal(value)
    return Decimal(1)


def _paid_hours(qty, rate):
    # В файле аренды дата имеет точность до секунды.
    hours = _positive_decimal(qty) * _positive_decimal(rate)
    if not 1 <= hours * 3600 <= (datetime.max - _now().replace(tzinfo=None)).total_seconds():
        raise ValueError("Срок аренды вне допустимого диапазона")
    return float(hours)


def _register_order(ro):
    # Вызывается под _data_lock. Учитываем подтверждение, полученное до создания записи.
    for kind in _pending_events.pop(ro.id, []):
        if kind == "closed":
            ro.buyer_confirmed, ro.reopened = True, False
        elif kind == "reopened" or (kind == "paid" and ro.buyer_confirmed):
            ro.buyer_confirmed, ro.reopened = False, True
    ORDERS[ro.id] = ro
    _save_orders()


def _payment_cancelled(order_id):
    return any(kind in ("refunded", "partial") for kind in _pending_events.get(order_id, ()))


def _apply_extension(c, offer_id, bindings, order_id, buyer, buyer_id, chat_id, qty):
    failure = "Не удалось однозначно определить действующую аренду."
    new_end = None
    with _data_lock:
        if order_id in ORDERS or _payment_cancelled(order_id):
            return
        bindings = _offer_bindings(offer_id)
        if not bindings or offer_id in bindings:
            return
        targets = [(o, acc) for o, acc in _get_buyer_active_targets(buyer_id)
                   if str(o.lot_id) in bindings and offer_id in _extension_ids(bindings[str(o.lot_id)])]
        choice = _extension_targets.pop((buyer_id, offer_id), None)
        if choice:
            _save_links()
            target_id, expires, link_rate = choice
            targets = [(o, a) for o, a in targets if o.id == target_id and time.time() < expires]
        if len(targets) == 1:
            original, acc = targets[0]
            cfg = bindings[str(original.lot_id)]
            hours = _paid_hours(qty, link_rate if choice else _extension_rate(cfg, offer_id))
            new_end = AccountRepo.extend_rent(acc.id, hours)
            if new_end:
                ro = RentOrder(id=order_id, chat_id=chat_id, buyer=buyer, buyer_id=buyer_id,
                               acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
                               hours=hours, is_extension=True, lot_id=original.lot_id)
                _register_order(ro)
            else:
                failure = "Лимит времени превышен или аренда уже завершена."
        other_buyers = any(ext == offer_id and until > time.time()
                           for (_, ext), (_, until, _) in _extension_targets.items())
    if not other_buyers:
        threading.Thread(target=_disable_unused_extension, args=(c, offer_id), daemon=True).start()
    if not new_end:
        if _do_refund(c, order_id):
            _send_fp(c, chat_id, SETTINGS.messages.refunded)
            if tg_logs:
                tg_logs.refund(order_id, failure)
        elif tg_logs:
            tg_logs.error(f"Продление #{_esc(order_id)} не применено. {failure} Проверьте оплату вручную.")
        return
    _send_fp(c, chat_id, _tmpl(SETTINGS.messages.auto_extended, hours=str(hours), end_time=new_end))
    if tg_logs:
        tg_logs.order_completed(ro, acc.login)


def process_new_order(c, event):
    if _stop_event.is_set() or not SETTINGS or not SETTINGS.enabled or not SETTINGS.lots:
        return
    order = getattr(event, "order", None)
    order_id = getattr(order, "id", None)
    if not order_id or getattr(event, "is_repeat", False):
        return
    if not _can_issue(order):
        return
    with _data_lock:
        if order_id in ORDERS or order_id in _pending_events:
            return
        with _processed_lock:
            if order_id in _processed_orders:
                return
        _pending_events[order_id] = []

    def _do_process():
        owned = False
        try:
            full = _order_details(c, order)
            # Учитываем роль в сделке, если данная версия Cardinal её передала.
            seller_id = getattr(full, "seller_id", None)
            account_id = getattr(c.account, "id", None)
            if (seller_id and isinstance(account_id, (int, str)) and account_id
                    and str(seller_id) != str(account_id)):
                return
            offer_id = _resolve_offer(order, full)
            if _stop_event.is_set() or not offer_id or not _can_issue(full):
                return
            with _data_lock:
                bindings = _offer_bindings(offer_id)
            if not bindings or (offer_id in bindings and len(bindings) > 1):
                return
            with _data_lock:
                if order_id in ORDERS or not SETTINGS.enabled:
                    return
                owned = True
                with _processed_lock:
                    _processed_orders[order_id] = time.time()
                if _payment_cancelled(order_id):
                    return
                if getattr(full, "status", None) == OrderStatuses.CLOSED:
                    _pending_events[order_id].insert(0, "closed")

            buyer = (getattr(full, "buyer_username", None) or getattr(order, "buyer_username", None)
                     or getattr(order, "buyer", "Unknown"))
            chat_id = (getattr(full, "chat_id", None) or getattr(order, "chat_id", None)
                       or getattr(order, "node_name", None) or getattr(order, "node_id", 0))
            if SETTINGS.is_blacklisted(buyer):
                if _do_refund(c, order_id):
                    _send_fp(c, chat_id, "❌ К сожалению, мы не можем выполнить ваш заказ.")
                    if tg_logs:
                        tg_logs.refund(order_id, f"Чёрный список: {_esc(buyer)}")
                return
            buyer_id = int(getattr(full, "buyer_id", None) or getattr(order, "buyer_id", 0) or 0)
            qty = _order_quantity(order, full)
            if offer_id in bindings:
                cfg = bindings[offer_id]
                _assign_account(c, order_id, _ntag(cfg.tag), offer_id, buyer, buyer_id,
                                chat_id, _paid_hours(qty, cfg.hours_per_unit))
            else:
                _apply_extension(c, offer_id, bindings, order_id, buyer, buyer_id, chat_id, qty)
        except Exception as exc:
            if owned:
                logger.exception("[ASRplus] Ошибка обработки заказа #%s", order_id)
                if tg_logs:
                    tg_logs.error(f"Заказ #{_esc(order_id)}. Проверьте выдачу вручную. "
                                  f"{_esc(_safe_err(exc), 180)}")
        finally:
            with _data_lock:
                pending = _pending_events.pop(order_id, [])
                known = order_id in ORDERS
            if owned and not known and "partial" in pending and "refunded" not in pending:
                _notify_partial(order_id, issued=False)

    try:
        threading.Thread(target=_do_process, daemon=True, name=f"ASRplus-Order-{order_id}").start()
    except Exception:
        with _data_lock:
            _pending_events.pop(order_id, None)
        raise


def _assign_account(c, order_id: str, tag: str, lot_id: Optional[str],
                    buyer: str, buyer_id: int, chat_id, hours: float):
    try:
        return _assign_account_impl(c, order_id, tag, lot_id, buyer, buyer_id, chat_id, hours)
    except Exception as e:
        logger.error(f"[ASRplus] _assign_account #{order_id}: необработанная ошибка: {_safe_err(e)}")
        try:
            with _data_lock:
                stuck_acc = next((a for a in ACCOUNTS if a.current_order == order_id), None)
            if stuck_acc:
                AccountRepo.release(stuck_acc.id, error=True)
                logger.warning(f"[ASRplus] _assign_account #{order_id}: аккаунт "
                                f"{stuck_acc.login} отправлен на проверку")
        except Exception as e2:
            logger.error(f"[ASRplus] _assign_account #{order_id}: не удалось освободить "
                         f"аккаунт после ошибки: {_safe_err(e2)}")
        raise

def _assign_account_impl(c, order_id: str, tag: str, lot_id: Optional[str],
                         buyer: str, buyer_id: int, chat_id, hours: float):
    if lot_id is not None:
        lot_cfg = SETTINGS.get_lot(lot_id)
        if not lot_cfg:
            logger.warning(
                f"[ASRplus] _assign_account #{order_id}: lot_id={lot_id!r} не найден "
                f"в настроенных лотах — заказ скипается (не наш)"
            )
            return
        cfg_tag = _ntag(lot_cfg.tag)
        req_tag = _ntag(tag)
        if cfg_tag != req_tag:
            logger.warning(
                f"[ASRplus] _assign_account #{order_id}: тег из lot_cfg ({cfg_tag!r}) "
                f"не совпадает с запрошенным ({req_tag!r}) — заказ скипается"
            )
            return
    free_before = AccountRepo.count_free(tag).get(_ntag(tag), 0)
    logger.info(f"[ASRplus] #{order_id}: попытка выдачи аккаунта (тег={tag}, свободных={free_before})")

    with _data_lock:
        if _payment_cancelled(order_id):
            return
        acc = AccountRepo.claim_free(tag, order_id, buyer, buyer_id, chat_id, hours)
        if acc:
            ro = RentOrder(id=order_id, chat_id=chat_id, buyer=buyer, buyer_id=buyer_id,
                           acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
                           hours=float(hours), lot_id=lot_id, status=RentStatus.BUSY)
            _register_order(ro)

    if not acc:
        reason = f"Нет свободных аккаунтов (тег: {tag})"
        logger.warning(f"[ASRplus] Нет свободных аккаунтов для #{order_id} (тег: {tag})")
        if lot_id:
            _send_fp(c, chat_id, SETTINGS.messages.no_accounts)
        if _do_refund(c, order_id):
            if lot_id:
                _send_fp(c, chat_id, SETTINGS.messages.refunded)
            if tg_logs:
                tg_logs.refund(order_id, reason)
        else:
            if tg_logs:
                tg_logs.error(f"Нет аккаунтов для заказа #{order_id[:12]} (тег: {tag})")
        _disable_if_empty(c, tag)
        return

    estimate = _fmt(_now() + timedelta(hours=hours))
    if ro.status != RentStatus.BUSY or acc.current_order != order_id:
        return
    sent = _send_fp(c, chat_id, _tmpl(SETTINGS.messages.order_completed,
                    login=acc.login, password=acc.password, id=order_id,
                    hours=str(hours), end_time=estimate, remaining=_remaining_str(estimate),
                    code="", link="", stock_list="", commands_list=BUYER_COMMANDS_TEXT))
    with _data_lock:
        if acc.current_order != order_id or acc.status != RentStatus.BUSY or ro.status != RentStatus.BUSY:
            return
        if sent:
            now = _now()
            acc.rental_start = _fmt(now)
            acc.rental_end = _fmt(now + timedelta(hours=hours))
            acc.allocated_hours = hours
            acc.status = RentStatus.ACTIVE
            _save_accounts()
            ro.update(status=RentStatus.ACTIVE)
        else:
            # Неизвестно, дошло ли сообщение. Не выдавать эти данные другому покупателю.
            AccountRepo.release(acc.id, error=True)
            ro.update(status=RentStatus.ERROR)
    if tg_logs:
        if sent:
            tg_logs.order_completed(ro, acc.login)
        else:
            tg_logs.error(f"Заказ #{_esc(order_id)}. Отправка данных не подтверждена. "
                          f"Аренда не запущена. Проверьте чат и аккаунт <code>{_esc(acc.login)}</code>.")
    _disable_if_empty(c, tag)


def _disable_if_empty(c, tag):
    if not SETTINGS.auto_disable_lots or AccountRepo.count_free(tag):
        return

    def disable():
        if not SETTINGS.auto_disable_lots or AccountRepo.count_free(tag):
            return
        toggled = _toggle_fp_lots_for_tag(c, tag, False)
        if toggled and tg_logs:
            tg_logs.lots_auto_disabled(tag, toggled)

    threading.Thread(target=disable, daemon=True).start()

def process_message(c, event):
    if _stop_event.is_set() or not SETTINGS or not SETTINGS.enabled:
        return
    msg = event.message
    if not msg or not msg.text:
        return
    if msg.author_id == 0:
        is_feedback_related = (
            msg.type == MessageTypes.NEW_FEEDBACK
            or msg.type == getattr(MessageTypes, "FEEDBACK_CHANGED", object())
            or msg.type == getattr(MessageTypes, "FEEDBACK_DELETED", object())
            or "отзыв" in (msg.text or "").lower()
        )
        if is_feedback_related:
            _handle_feedback_event(c, msg)
        return

    with _extend_account_choice_lock:
        acc_pending = _extend_account_choice_pending.get(msg.chat_id)
        if acc_pending and acc_pending["expire"] < time.time():
            _extend_account_choice_pending.pop(msg.chat_id, None)
            acc_pending = None
    if acc_pending and acc_pending.get("buyer_id") == msg.author_id:
        raw_txt = msg.text.strip()
        idx = None
        if raw_txt.isascii() and raw_txt.isdigit() and len(raw_txt) <= 8:
            idx = int(raw_txt) - 1
        order_ids = acc_pending["order_ids"]
        if idx is not None and 0 <= idx < len(order_ids):
            with _extend_account_choice_lock:
                _extend_account_choice_pending.pop(msg.chat_id, None)
            sel_order = ORDERS.get(order_ids[idx])
            sel_acc = AccountRepo.get(sel_order.acc_id) if sel_order else None
            if not sel_order or not sel_acc or sel_order.buyer_id != msg.author_id or sel_acc.current_order != sel_order.id:
                _send_fp(c, msg.chat_id, SETTINGS.messages.error_msg)
                return
            _process_extend_for_target(c, msg, sel_order, sel_acc)
            return
        elif raw_txt.isdigit():
            _send_fp(c, msg.chat_id,
                      f"❌ Такого номера нет. Введите число от 1 до {len(order_ids)}.")
            return

    with _extend_choice_lock:
        pending = _extend_choice_pending.get(msg.chat_id)
        if pending and pending["expire"] < time.time():
            _extend_choice_pending.pop(msg.chat_id, None)
            pending = None
    if pending and pending.get("buyer_id") == msg.author_id:
        raw_txt = msg.text.strip().replace(",", ".")
        try:
            hours_val = float(raw_txt)
        except ValueError:
            hours_val = None
        if hours_val is not None:
            matches = [o for o in pending["options"] if float(o["hours"]) == hours_val]
            if len(matches) != 1:
                available = ", ".join(_fmt_hours(o["hours"]) for o in pending["options"])
                _send_fp(c, msg.chat_id, f"Введите один из доступных сроков в часах: {available}.")
                return
            opt = matches[0]
            with _extend_choice_lock:
                if _extend_choice_pending.get(msg.chat_id) is not pending:
                    return
                _extend_choice_pending.pop(msg.chat_id, None)
            order = ORDERS.get(pending["order_id"])
            if not order or order.buyer_id != msg.author_id:
                _send_fp(c, msg.chat_id, SETTINGS.messages.error_msg)
                return
            _send_extension_link(c, msg.chat_id, order, opt)
            return

    fl = msg.text.strip().split('\n', 1)[0].strip().lower()
    is_code = fl in _CMD_CODE
    is_time = fl in _CMD_TIME
    is_extend = fl in _CMD_EXTEND
    is_stock = fl in _CMD_STOCK
    is_account = fl in _CMD_ACCOUNT
    is_seller = fl in _CMD_SELLER
    is_help = fl in _CMD_HELP
    if not (is_code or is_time or is_extend or is_stock or is_account or is_seller or is_help):
        return
    try:
        _process_buyer_command(c, event, msg, is_code, is_time, is_extend, is_stock, is_account, is_seller, is_help)
    except Exception as e:
        code, desc, _ = _classify_error(e)
        logger.error(
            f"[ASRplus] Ошибка обработки команды '{fl}' от чата {getattr(msg, 'chat_id', '?')}: "
            f"[{code}] {desc} (raw: {_safe_err(e)})"
        )
        if tg_logs:
            try:
                tg_logs.error(f"Команда «{fl}»\n∟ Причина: {desc}\n∟ Код: <code>{code}</code>")
            except Exception:
                pass
        try:
            _send_fp(c, msg.chat_id, SETTINGS.messages.error_msg)
        except Exception:
            pass

def _process_buyer_command(c, event, msg, is_code, is_time, is_extend, is_stock, is_account, is_seller, is_help=False):
    author_name = getattr(msg, 'author', None) or getattr(msg, 'author_username', None)
    author_id = getattr(msg, 'author_id', None) or 0
    if is_help:
        _send_fp(c, msg.chat_id, (
            "━━━━━━━━━━━━━━━━━━━\n"
            "📋  ДОСТУПНЫЕ КОМАНДЫ\n"
            "━━━━━━━━━━━━━━━━━━━\n\n"
            f"{BUYER_COMMANDS_TEXT}\n"
            "━━━━━━━━━━━━━━━━━━━"
        ))
        return
    if is_stock:
        tag = AccountRepo.find_tag_by_chat(msg.chat_id, author_id, author_name)
        _send_fp(c, msg.chat_id, _build_stock_message(tag))
        return
    if is_seller:
        cd_key = f"seller:{msg.chat_id}"
        now_ts = time.time()
        with _cooldowns_lock:
            if _code_cooldowns.get(cd_key, 0) > now_ts - SELLER_CALL_COOLDOWN:
                _send_fp(c, msg.chat_id, SETTINGS.messages.seller_call_cooldown)
                return
            _code_cooldowns[cd_key] = now_ts
        order_for_seller = AccountRepo.find_order_by_chat(msg.chat_id, author_id, author_name)
        buyer_display = author_name or (order_for_seller.buyer if order_for_seller else "неизвестен")
        order_id_for_seller = order_for_seller.id if order_for_seller else ""
        if tg_logs:
            tg_logs.seller_called(msg.chat_id, buyer_display, order_id_for_seller)
        _send_fp(c, msg.chat_id, SETTINGS.messages.seller_called)
        return
    if is_account:
        order = AccountRepo.find_order_by_chat(msg.chat_id, author_id, author_name)
        if not order or order.status != RentStatus.ACTIVE:
            _send_fp(c, msg.chat_id, SETTINGS.messages.no_order)
            return
        acc = AccountRepo.get(order.acc_id)
        if not acc:
            _send_fp(c, msg.chat_id, SETTINGS.messages.no_account)
            with _data_lock:
                order.update(status=RentStatus.ERROR)
            logger.warning(
                f"[ASRplus] !аккаунт: acc_id={order.acc_id} не найден для заказа #{order.id}, "
                f"заказ переведён в ERROR"
            )
            return
        if order.chat_id != msg.chat_id:
            order.update(chat_id=msg.chat_id)
        if acc.owner_chat_id != msg.chat_id:
            with _data_lock:
                acc.owner_chat_id = msg.chat_id
                _save_accounts()
        end_time = acc.rental_end or "—"
        remaining_str = _remaining_str(acc.rental_end) if acc.rental_end else "—"
        sent = _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.order_completed,
                                        login=acc.login, password=acc.password, id=order.id,
                                        hours=_fmt_hours(order.hours), end_time=end_time,
                                        remaining=remaining_str,
                                        code="", link="", stock_list="",
                                        commands_list=BUYER_COMMANDS_TEXT))
        if sent and tg_logs and SETTINGS.notification_order_completed:
            tg_logs._send(f"🔄 Повторная выдача по !аккаунт\n∟ Покупатель: {order.buyer}\n∟ Аккаунт: {acc.login}\n∟ Заказ: #{order.id[:12]}...")
        return
    if is_code and author_id and author_id > 0:
        multi_pairs = _get_buyer_active_targets(author_id)
        if len(multi_pairs) >= 2:
            cd_key = str(msg.chat_id)
            now_ts = time.time()
            with _cooldowns_lock:
                if _code_cooldowns.get(cd_key, 0) > now_ts - CODE_COOLDOWN:
                    return
                _code_cooldowns[cd_key] = now_ts
            lines = []
            for o, acc_o in multi_pairs:
                ss = acc_o.mafile.get("shared_secret", "")
                if not ss:
                    continue
                code = SteamGuard.code_sync(ss)
                if code in ("ERROR", "NO_SECRET"):
                    continue
                lines.append(f"{acc_o.login} : {code}")
                with _data_lock:
                    acc_o.access_count += 1
                if o.chat_id != msg.chat_id:
                    o.update(chat_id=msg.chat_id)
                if acc_o.owner_chat_id != msg.chat_id:
                    acc_o.owner_chat_id = msg.chat_id
            with _data_lock:
                _save_accounts()
            if lines:
                _send_fp(c, msg.chat_id, "\n".join(lines))
            else:
                _send_fp(c, msg.chat_id, SETTINGS.messages.code_error)
            return

    order = AccountRepo.find_order_by_chat(msg.chat_id, author_id, author_name)
    if not order:
        if is_extend:
            return
        _send_fp(c, msg.chat_id, SETTINGS.messages.no_order)
        return
    if order.status != RentStatus.ACTIVE:
        _send_fp(c, msg.chat_id, SETTINGS.messages.no_order)
        return
    acc = AccountRepo.get(order.acc_id)
    if not acc:
        _send_fp(c, msg.chat_id, SETTINGS.messages.no_account)
        return
    if order.chat_id != msg.chat_id:
        order.update(chat_id=msg.chat_id)
    if acc.owner_chat_id != msg.chat_id:
        with _data_lock:
            acc.owner_chat_id = msg.chat_id
            _save_accounts()
    if is_code:
        cd_key = str(msg.chat_id)
        now_ts = time.time()
        with _cooldowns_lock:
            if _code_cooldowns.get(cd_key, 0) > now_ts - CODE_COOLDOWN:
                return
            _code_cooldowns[cd_key] = now_ts
        ss = acc.mafile.get("shared_secret", "")
        if not ss:
            _send_fp(c, msg.chat_id, SETTINGS.messages.config_error)
            return
        code = SteamGuard.code_sync(ss)
        if code in ("ERROR", "NO_SECRET"):
            _send_fp(c, msg.chat_id, SETTINGS.messages.code_error)
            return
        end_time_str = acc.rental_end
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.guard_code,
                                        code=code, end_time=end_time_str or "неизвестно"))
        with _data_lock:
            acc.access_count += 1
            _save_accounts()
    elif is_time:
        if not acc.rental_end:
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_not_started)
        elif (_parse(acc.rental_end) - _now()).total_seconds() <= 0:
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_expired)
        else:
            _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.time_info,
                                            remaining=_remaining_str(acc.rental_end),
                                            end_time=acc.rental_end))
    elif is_extend:
        with _extend_choice_lock:
            _extend_choice_pending.pop(msg.chat_id, None)
        with _extend_account_choice_lock:
            _extend_account_choice_pending.pop(msg.chat_id, None)
        targets = _get_buyer_active_targets(author_id) if author_id and author_id > 0 else []
        if len(targets) >= 2:
            lines = "\n".join(f"{i + 1}. {acc_o.login}" for i, (_, acc_o) in enumerate(targets))
            with _extend_account_choice_lock:
                _extend_account_choice_pending[msg.chat_id] = {
                    "order_ids": [o.id for o, _ in targets], "buyer_id": author_id,
                    "expire": time.time() + EXTEND_ACCOUNT_CHOICE_TIMEOUT,
                }
            _send_fp(c, msg.chat_id,
                     f"У вас несколько активных аккаунтов. Напишите номер аккаунта, который хотите продлить:\n{lines}")
            return

        _process_extend_for_target(c, msg, order, acc)

def _send_extension_link(c, chat_id, order, opt):
    ext = str(opt["lot_id"])
    link = _enable_extend_lot_target(c, order, ext, expected_hours=opt["hours"])
    if not link:
        _send_fp(c, chat_id, "Продление недоступно. Запросите варианты заново через !продлить или обратитесь к продавцу.")
        return
    acc = AccountRepo.get(order.acc_id)
    remaining = _remaining_str(acc.rental_end) if acc and acc.rental_end else "—"
    text = _tmpl(SETTINGS.messages.extend_link, link=link, remaining=remaining,
                 login=order.acc_login, hours=_fmt_hours(opt["hours"]))
    if "$hours" not in SETTINGS.messages.extend_link:
        text = f"{order.acc_login} · +{_fmt_hours(opt['hours'])} ч за 1 шт.\n{text}"
    if not _send_fp(c, chat_id, text):
        with _data_lock:
            key = (order.buyer_id, ext)
            if _extension_targets.get(key, (None,))[0] == order.id:
                _extension_targets.pop(key, None)
                _save_links()
        _disable_unused_extension(c, ext)
        if tg_logs:
            tg_logs.error(f"Не удалось отправить ссылку для продления #{_esc(order.id)}.")


def _process_extend_for_target(c, msg, order, acc):
    cfg = SETTINGS.get_lot(order.lot_id) if order.lot_id else None
    variants = _effective_extend_options(cfg)
    if not variants:
        _send_fp(c, msg.chat_id, SETTINGS.messages.extend_no_lot)
        return
    options = [opt for opt in variants if AccountRepo.can_extend(acc, opt["hours"])]
    if not options:
        _send_fp(c, msg.chat_id, "Нет вариантов продления в пределах лимита аренды.")
        return
    if len(options) == 1:
        _send_extension_link(c, msg.chat_id, order, options[0])
        return
    with _extend_choice_lock:
        _extend_choice_pending[msg.chat_id] = {
            "order_id": order.id, "buyer_id": order.buyer_id, "options": options,
            "expire": time.time() + EXTEND_CHOICE_TIMEOUT,
        }
    hours = ", ".join(_fmt_hours(o["hours"]) for o in options)
    _send_fp(c, msg.chat_id, f"Продление для {acc.login}\nДоступно часов: {hours}.\n"
             "Напишите нужное количество часов в чат.")


def _handle_feedback_event(c, message):
    try:
        from FunPayAPI.common.utils import RegularExpressions
        oids = RegularExpressions().ORDER_ID.findall(message.text or "")
    except Exception:
        return
    if not oids:
        return
    oid = oids[0].replace("#", "")
    order = ORDERS.get(oid)
    if not order or order.status in (RentStatus.ERROR, RentStatus.BUSY, RentStatus.REFUND):
        return

    stars = None
    for attr in ("review_stars", "stars", "rating", "vote"):
        val = getattr(message, attr, None)
        if val is not None:
            try:
                stars = int(val)
            except Exception:
                pass
            break
    try:
        fp_order = getattr(message, "_order", None)
        if getattr(fp_order, "id", None) != oid:
            fp_order = c.account.get_order(oid)
        review = getattr(fp_order, "review", None)
        if review is not None:
            api_stars = getattr(review, "stars", None) or getattr(review, "rating", None)
            if api_stars is not None:
                stars = int(api_stars)
    except Exception as e:
        logger.debug(f"[ASRplus] #{oid}: не удалось проверить текущую оценку отзыва: {e}")

    if stars == 1:
        _auto_refund_1star(c, order, oid)
        return
    if stars is not None and stars >= 5:
        _handle_feedback(c, message, order)

def _auto_refund_1star(c, order, oid):
    if not SETTINGS.auto_refund_1star or order.partial_refund:
        return
    if order.status in (RentStatus.FINISHED, RentStatus.REFUND):
        return
    try:
        elapsed = (_now() - _parse(order.created_at)).total_seconds()
    except Exception:
        elapsed = None
    if elapsed is None or elapsed >= ONE_STAR_REFUND_WINDOW_SECONDS:
        if tg_logs:
            mins = "?" if elapsed is None else f"{int(elapsed // 60)}"
            tg_logs.error(
                f"⭐️ Заказ #{oid}: отзыв 1⭐, но с начала аренды прошло уже "
                f"{mins} мин (порог {ONE_STAR_REFUND_WINDOW_SECONDS // 60} мин) — "
                f"автовозврат НЕ выполнен, нужно решение продавца вручную."
            )
        return
    with _data_lock:
        acc = AccountRepo.get(order.acc_id)
        same_rental = bool(
            acc and acc.id == order.acc_id and acc.owner_id == order.buyer_id
            and acc.status in (RentStatus.ACTIVE, RentStatus.FROZEN)
        )
    if not same_rental:
        if tg_logs:
            tg_logs.error(
                f"⭐️ Заказ #{oid}: отзыв 1⭐ в пределах "
                f"{ONE_STAR_REFUND_WINDOW_SECONDS // 60} мин, но аккаунт уже не "
                f"привязан к этому заказу/покупателю — автовозврат пропущен, "
                f"нужна проверка вручную."
            )
        return
    try:
        c.account.refund(order.id)
        refund_ok = True
    except Exception as e:
        refund_ok = False
        refund_err = _safe_err(e)
        logger.warning(f"[ASRplus] 1⭐-возврат #{oid}: FunPay отклонил возврат — {refund_err}")
    if not refund_ok:
        if tg_logs:
            tg_logs.error(
                f"⭐️ Заказ #{oid}: отзыв 1⭐, но возврат через FunPay не прошёл.\n"
                f"∟ Причина: {refund_err}\n"
                f"∟ Нужна проверка вручную."
            )
        return
    order.update(status=RentStatus.REFUND)
    if tg_logs:
        tg_logs.refund(order.id, f"Отзыв 1⭐ в первые {ONE_STAR_REFUND_WINDOW_SECONDS // 60} мин аренды")
    if order.chat_id:
        _send_fp(c, order.chat_id,
                 "💰 Оформлен автоматический возврат средств: аренда только началась, "
                 "и была поставлена низкая оценка. Если это ошибка или проблема с "
                 "аккаунтом — напишите продавцу.")

    def _reset_after_1star(a=acc, o=order):
        try:
            np = _change_password_with_retry(a)
            AccountRepo.release(a.id, np)
        except Exception as e:
            code, desc, _ = _classify_error(e)
            logger.error(f"[ASRplus] Автосброс после 1⭐-возврата: смена пароля не удалась {a.login} — [{code}] {desc}")
            AccountRepo.release(a.id, error=True)
            if tg_logs:
                tg_logs.error(
                    f"🔑 Возврат по отзыву 1⭐ (заказ #{o.id}) оформлен, но смену "
                    f"пароля выполнить не удалось: <b>{a.login}</b>\n∟ Причина: {desc}\n"
                    f"∟ Требуется сменить пароль вручную."
                )
    threading.Thread(target=_reset_after_1star, daemon=True).start()

def _handle_feedback(c, message, order):
    oid = order.id
    if order.status in (RentStatus.ERROR, RentStatus.BUSY, RentStatus.REFUND) or order.review_claimed:
        return
    msg_chat_id = getattr(message, "chat_id", None)
    if msg_chat_id and order.chat_id != msg_chat_id and re.fullmatch(r"(?:users-\d+-)?\d+", str(msg_chat_id)):
        order.update(chat_id=msg_chat_id)
    bonus = SETTINGS.get_bonus_for_hours(order.hours)
    if bonus > 0:
        with _data_lock:
            acc = AccountRepo.get(order.acc_id)
            same_active_rental = bool(
                acc and acc.id == order.acc_id and acc.owner_id == order.buyer_id
                and (acc.current_order == order.id or order.is_extension) and acc.status in (RentStatus.ACTIVE, RentStatus.FROZEN)
            )
            acc_is_free = bool(acc and acc.status == RentStatus.FREE)
        if same_active_rental:
            ne = AccountRepo.extend_rent(order.acc_id, bonus)
        elif acc_is_free:
            ne = AccountRepo.reactivate_for_bonus(order, bonus) if not order.is_extension else None
        else:
            ne = None
            if tg_logs:
                tg_logs.error(
                    f"🎁 Бонус +{_fmt_hours(bonus)}ч по заказу #{oid} не начислен "
                    f"автоматически: аккаунт <b>{order.acc_login}</b> сейчас занят "
                    f"другим арендатором. Начислите вручную."
                )
        if not ne and (same_active_rental or acc_is_free) and tg_logs:
            tg_logs.error(f"Заказ #{_esc(oid)}. Бонус не начислен. Проверьте аренду и лимит часов.")
        if ne:
            order.update(review_claimed=True, review_bonus_hours=bonus)
            _send_fp(c, order.chat_id, _tmpl(SETTINGS.messages.bonus, hours=str(bonus)))

def _can_issue(order):
    if order is None:
        return False
    status = getattr(order, "status", None)
    # У некоторых старых объектов NewOrderEvent нет status.
    return status is None or status == OrderStatuses.CLOSED or status == getattr(OrderStatuses, "PAID", "paid")


def _notify_partial(oid, issued=True):
    detail = ("Срок аренды оставлен без изменений. Проверьте расчёт вручную." if issued else
              "Выдача остановлена до проверки оплаты.")
    text = f"Частичный возврат по заказу #{_esc(oid)}. {detail}"
    logger.info("[ASRplus] %s", text)
    if tg_logs and SETTINGS.notification_refund:
        tg_logs._send(f"💸 {text}")


def process_order_status_changed(c, event):
    if _stop_event.is_set() or not SETTINGS or not SETTINGS.enabled or getattr(event, "is_repeat", False):
        return
    order = getattr(event, "order", None)
    oid = getattr(order, "id", None)
    status = getattr(order, "status", None)
    feed = getattr(event, "feed_event", None)
    if feed is not None:
        if feed.role != "seller" or (oid and feed.order_id != oid):
            return
        oid = feed.order_id
        kind = {"order.partially_refunded": "partial", "order.reopened": "reopened"}.get(feed.type)
        if not kind:
            return
        # Снимок заказа может быть новее отдельной записи ленты.
        if status == OrderStatuses.REFUNDED:
            kind = "refunded"
    elif status == OrderStatuses.CLOSED:
        kind = "closed"
    elif status == OrderStatuses.REFUNDED:
        kind = "refunded"
    elif status is not None and status == getattr(OrderStatuses, "PARTIALLY_REFUNDED", None):
        kind = "partial"
    elif status is not None and status == getattr(OrderStatuses, "PAID", None):
        kind = "paid"
    else:
        return
    if oid:
        _apply_market_status(c, oid, kind)


def _apply_market_status(c, oid, kind):
    with _data_lock:
        order = ORDERS.get(oid)
        if order is None:
            pending = _pending_events.get(oid)
            if pending is not None and (not pending or pending[-1] != kind):
                pending.append(kind)
            return
        if order.status == RentStatus.REFUND:
            return
        if kind == "partial":
            if order.partial_refund:
                return
            order.update(partial_refund=True)
        elif kind in ("reopened", "paid"):
            # PAID при новом заказе не означает повторного открытия.
            if order.reopened or (kind == "paid" and not order.buyer_confirmed):
                return
            order.update(buyer_confirmed=False, reopened=True)
        elif kind == "closed":
            if order.buyer_confirmed and not order.reopened:
                return
            acc = AccountRepo.by_order(oid)
            active = acc and acc.status in (RentStatus.ACTIVE, RentStatus.BUSY, RentStatus.FROZEN)
            # Закрытие сделки и окончание аренды — разные события.
            state = order.status
            if not active and state == RentStatus.ACTIVE:
                state = RentStatus.FINISHED
            order.update(status=state, buyer_confirmed=True, reopened=False)
            return
        elif kind == "refunded":
            acc = AccountRepo.by_order(oid)
            order.update(status=RentStatus.REFUND, reopened=False)
        else:
            return

    if kind == "partial":
        _notify_partial(oid)
        return
    if kind in ("reopened", "paid"):
        if tg_logs and SETTINGS.notification_order_completed:
            tg_logs._send(f"🔄 Заказ #{_esc(oid)} открыт повторно. Повторной выдачи нет, срок не изменён.")
        return
    if not acc:
        if order.is_extension and tg_logs and SETTINGS.notification_refund:
            tg_logs._send(f"Возврат продления #{_esc(oid)}. Проверьте время основной аренды.")
        return
    with _recovering_lock:
        if acc.id in _recovering_accounts:
            return
        _recovering_accounts.add(acc.id)

    def _do_refund_recover():
        try:
            _recover_account(c, acc, order, "REFUND_EXT")
        finally:
            with _recovering_lock:
                _recovering_accounts.discard(acc.id)

    threading.Thread(target=_do_refund_recover, daemon=True, name=f"ASRplus-Refund-{oid}").start()


_recovering_accounts: Set[int] = set()
_recovering_lock = threading.Lock()

_extend_lot_timers: Dict[str, threading.Timer] = {}
_extend_lot_timers_lock = threading.Lock()

EXTEND_LOT_TIMEOUT = 300

def _schedule_extend_lot_disable(c, extend_lot_id: str, order_id: str = "", delay=EXTEND_LOT_TIMEOUT):
    def _do_disable():
        _disable_unused_extension(c, extend_lot_id, timer=t)

    with _extend_lot_timers_lock:
        if _stop_event.is_set():
            return
        old = _extend_lot_timers.pop(extend_lot_id, None)
        if old:
            try:
                old.cancel()
            except Exception:
                pass
        t = threading.Timer(delay, _do_disable)
        t.daemon = True
        _extend_lot_timers[extend_lot_id] = t
        t.start()
    logger.info(f"[ASRplus] Запущен таймер отключения лот-продления #{extend_lot_id} ({delay:.0f}с)")

def _cancel_extend_lot_timer(extend_lot_id: str):
    with _extend_lot_timers_lock:
        t = _extend_lot_timers.pop(extend_lot_id, None)
        if t:
            try:
                t.cancel()
            except Exception:
                pass
            logger.info(f"[ASRplus] Таймер лот-продления #{extend_lot_id} отменён (куплено)")

def rental_check_loop(c):
    cleanup_counter = 0
    while not _stop_event.is_set():
        try:
            now = _now()
            with _data_lock:
                accounts_snapshot = list(ACCOUNTS)
            for acc in accounts_snapshot:
                if _stop_event.is_set():
                    return
                with _data_lock:
                    acc_status = acc.status
                    acc_order_id = acc.current_order
                    acc_rental_end = acc.rental_end
                    acc_id = acc.id
                if acc_status != RentStatus.ACTIVE or not acc_order_id:
                    continue
                order = ORDERS.get(acc_order_id)
                if not order:
                    AccountRepo.release(acc_id, error=True)
                    continue
                if acc_rental_end:
                    rem = (_parse(acc_rental_end) - now).total_seconds()
                    if 0 < rem < 600 and not order.warned:
                        try:
                            _notify_rent_ending_soon(c, order)
                        except Exception as e:
                            logger.error(f"[ASRplus] Ошибка отправки предупреждения #{order.id}: {_safe_err(e)}")

                    if rem <= 0:
                        with _recovering_lock:
                            if acc_id in _recovering_accounts:
                                continue
                            _recovering_accounts.add(acc_id)
                        with _data_lock:
                            acc_snapshot = AccountRepo.get(acc_id)
                        order_snapshot = order
                        def _do_recover(a=acc_snapshot, o=order_snapshot):
                            try:
                                _recover_account(c, a, o, "TIME")
                            finally:
                                with _recovering_lock:
                                    _recovering_accounts.discard(a.id)
                        threading.Thread(target=_do_recover, daemon=True).start()
        except Exception as e:
            logger.error(f"[ASRplus] rental_check_loop ошибка: {e}")
        if _stop_event.is_set():
            return
        cleanup_counter += 1
        if cleanup_counter >= 10:
            cleanup_counter = 0
            try:
                _cleanup_orders()
                _cleanup_cooldowns()
                _cleanup_processed()
            except Exception:
                logger.exception("[ASRplus] Ошибка фоновой очистки")
        _stop_event.wait(60)

class CBT:
    SP = f'{_CBT.PLUGIN_SETTINGS}:{UUID}'
    MAIN = "asr_main"
    CONFIG = "asr_config"
    ACC_MENU = "asr_accs"
    ACC_ADD = "asr_add"
    ERRORS = "asr_errors"
    ACC_DEL_CONFIRM = "asr_adlcf"
    ACC_DEL_YES = "asr_adlyes"
    ACC_DEL_NO = "asr_adlno"
    ACC_LIST = "asr_lst"
    ACC_DETAIL = "asr_det"
    ACC_CODE = "asr_code"
    ACC_STOP = "asr_stop"
    ACC_CHPWD = "asr_chpwd"
    ACC_EXTEND = "asr_ext"
    ACC_EXTEND_DO = "asr_extdo"
    ACC_MANUAL = "asr_man"
    ACC_RESET = "asr_rst"
    ACC_FREEZE = "asr_frz"
    ACC_UNFREEZE = "asr_unfrz"
    ACC_REPLACE = "asr_repl"
    LOTS_BULK_DOWNLOAD = "asr_lots_bulk_dl"
    LOTS_BULK_UPLOAD = "asr_lots_bulk_up"
    LOTS_BULK_CONFIRM = "asr_lots_bulk_cf"
    CONFIRM_1STAR_REFUND = "asr_cf1star_prompt"
    ACC_SET_PWD = "asr_setpwd"
    ACC_EDIT_MAFILE = "asr_editma"
    LOTS = "asr_lots"
    LOT_ADD = "asr_ladd"
    LOT_TAG = "asr_ltag"
    LOT_DETAIL = "asr_ldet"
    LOT_AUTO_TAG = "asr_lautotag"
    LOT_EDIT = "asr_ledt"
    LOT_EDIT_TAG = "asr_letag"
    LOT_RENAME = "asr_lren"
    LOT_DEL_CONFIRM = "asr_ldlcf"
    LOT_DEL_YES = "asr_ldlyes"
    LOT_DEL_NO = "asr_ldlno"
    LOT_TOGGLE_FP = "asr_ltglfp"
    LOTS_DISABLE_ALL = "asr_ldisall"
    LOTS_ENABLE_ALL = "asr_lenall"
    REVS = "asr_revs"
    REV_ADD = "asr_radd"
    REV_DEL = "asr_rdel"
    REV_HRS = "asr_rhrs"
    REV_BON = "asr_rbon"
    NOTIFS = "asr_ntf"
    MSGS = "asr_msgs"
    MSG_EDIT = "asr_medt"
    MSG_RESET = "asr_mrst"
    STATS = "asr_stat"
    FULL_STATS = "asr_fstat"
    HIST = "asr_hist"
    HIST_DETAIL = "asr_hdet"
    TOGGLE = "asr_tgl"
    ACTIVE_RENTS = "asr_active"
    PENDING_ORDERS = "asr_pending"
    ACC_BY_TAG = "asr_bytag"
    ACC_SEARCH = "asr_search"
    FREE_ACCS = "asr_free"
    HIST_CLEAR = "asr_hclr"
    HIST_CLEAR_YES = "asr_hclryes"
    FUNCTIONS = "asr_func"
    BLACKLIST = "asr_bl"
    BLACKLIST_ADD = "asr_bladd"
    BLACKLIST_DEL = "asr_bldel"
    ACC_SET_LIMIT = "asr_setlim"
    LOT_NOTE = "asr_lnote"
    LOT_HOURS_PER_UNIT = "asr_lhpu"
    TOP_TAGS = "asr_toptags"
    BULK_ACCS = "asr_bulk"
    BULK_UPLOAD = "asr_bulk_up"
    BULK_DOWNLOAD = "asr_bulk_dl"
    BULK_CONFIRM = "asr_bulk_cf"
    LOT_EXTEND_LOT = "asr_lexlot"
    LOT_EXTEND_LOT_SET = "asr_lexlotset"
    LOT_EXTEND_LOT_DEL = "asr_lexlotdel"
    LOT_UPGRADE = "asr_lupgrade"
    LOT_EXTOPT_ADD = "asr_lexoadd"
    LOT_EXTOPT_DEL = "asr_lexodel"
    ABOUT = "asr_about"
    PWD_BACKUPS = "asr_pwdbk"
    PWD_BACKUP_ACC = "asr_pwdbkacc"
    PWD_BACKUP_DL_ALL = "asr_pwdbkdlall"
    PWD_BACKUP_DL_ACC = "asr_pwdbkdlacc"

class States:
    LOGIN = "ASR_LOGIN"
    PASS = "ASR_PASS"
    TAG = "ASR_TAG"
    MAFILE = "ASR_MAFILE"
    MAN_BUYER = "ASR_MAN_BUYER"
    LOT_ID = "ASR_LOT_ID"
    LOT_RENAME = "ASR_LOT_RENAME"
    LOT_NOTE = "ASR_LOT_NOTE"
    LOT_HOURS_PER_UNIT = "ASR_LOT_HOURS_PER_UNIT"
    LOT_HOURS_PER_UNIT_ADD = "ASR_LOT_HOURS_PER_UNIT_ADD"
    MSG_EDIT = "ASR_MSG_EDIT"
    SET_PWD = "ASR_SET_PWD"
    EDIT_MAFILE = "ASR_MAFILE_EDIT"
    ACC_SEARCH = "ASR_ACC_SEARCH"
    MAN_HOURS = "ASR_MAN_HOURS"
    BLACKLIST_ADD = "ASR_BL_ADD"
    SET_LIMIT = "ASR_SET_LIMIT"
    REV_HRS_CUSTOM = "ASR_REV_HRS_CUSTOM"
    REV_BON_CUSTOM = "ASR_REV_BON_CUSTOM"
    BULK_MAFILE = "ASR_BULK_MAFILE"
    BULK_LOTS_JSON = "ASR_BULK_LOTS_JSON"
    EXTEND_LOT_ID = "ASR_EXTEND_LOT_ID"
    EXTOPT_LOT_ID = "ASR_EXTOPT_LOT_ID"
    EXTOPT_HOURS = "ASR_EXTOPT_HOURS"

_setup_lock = threading.Lock()


def _check_browser():
    from playwright.sync_api import sync_playwright
    with sync_playwright() as pw:
        browser = pw.chromium.launch(headless=True, timeout=15000)
        try:
            if not browser.is_connected():
                raise SetupError("Chromium отключился при запуске.")
        finally:
            browser.close()


def _prepare_browser():
    _ensure_packages("playwright")
    try:
        _check_browser()
        return
    except Exception as exc:
        logger.info("[ASRplus] Проверка Chromium: %s", type(exc).__name__)
    _install_step("Установка Chromium", sys.executable, "-m", "playwright",
                  "install", "chromium", timeout=600)
    try:
        _check_browser()
        return
    except Exception as exc:
        cause = str(exc).lower()
        missing_libs = any(s in cause for s in ("missing dependencies", "install-deps",
                                                "shared libraries", "cannot open shared object"))
        if not missing_libs:
            raise SetupError("Chromium установлен, но не запускается. Проверьте права и ограничения хостинга.") from exc
        if not _can_install_system():
            raise SetupError("Не хватает системных библиотек Chromium. Попросите администратора "
                             "выполнить python3 -m playwright install-deps chromium на сервере.") from exc
    _install_step("Системные библиотеки", sys.executable, "-m", "playwright",
                  "install-deps", "chromium", timeout=600)
    try:
        _check_browser()
    except Exception as exc:
        raise SetupError("После установки библиотек Chromium не запустился. Проверьте ограничения сервера.") from exc


def _check_steam_page():
    import requests
    # Только публичная страница, без учётных данных. Проверку TLS не отключаем.
    try:
        with requests.get("https://store.steampowered.com/login/", timeout=(5, 10),
                          headers={"User-Agent": "Mozilla/5.0"}, stream=True) as response:
            url = urllib.parse.urlsplit(response.url)
            if (response.status_code != 200 or url.scheme != "https"
                    or url.hostname != "store.steampowered.com" or not url.path.startswith("/login")):
                raise SetupError(f"Страница входа Steam недоступна или перенаправлена (HTTP {response.status_code}).")
    except requests.RequestException as exc:
        raise SetupError("Нет соединения со Steam. Проверьте сеть, DNS и сертификаты сервера.") from exc


def _setup_worker():
    try:
        _prepare_browser()
        _check_steam_page()
    except Exception as exc:
        detail = str(exc) if isinstance(exc, SetupError) else f"Ошибка подготовки ASR+ ({type(exc).__name__}). Проверьте журнал Cardinal."
        logger.warning("[ASRplus] %s", detail, exc_info=not isinstance(exc, SetupError))
        if not _stop_event.is_set() and tg_logs:
            tg_logs.error(_html.escape(detail))
    finally:
        _setup_lock.release()


def _start_setup():
    if not _setup_lock.acquire(blocking=False):
        return False
    try:
        threading.Thread(target=_setup_worker, name="ASRplus-Setup", daemon=True).start()
    except Exception:
        _setup_lock.release()
        raise
    return True


def _esc(value, limit=64):
    value = str(value)
    return _html.escape(value if len(value) <= limit else value[:limit - 1] + "…")


def _toggle_single_lot(c, lot_id: str, enable: bool) -> bool:
    with _offer_lock(lot_id):
        return _toggle_lot_locked(c, lot_id, enable)


def _toggle_lot_locked(c, lot_id, enable):
    try:
        lf = c.account.get_lot_fields(int(lot_id))
        if not lf or _has_rent(_descriptions(lf).values()):
            return False
        if lf.active != enable:
            lf.active = enable
            if c.account.save_lot(lf) is False:
                return False
            logger.debug(f"[ASRplus] Лот-продление #{lot_id} {'включён' if enable else 'выключен'}")
        _invalidate_lots_cache()
        return True
    except Exception as e:
        logger.warning(f"[ASRplus] Ошибка переключения лота-продления #{lot_id}: {e}")
        return False

def init(card: Cardinal):
    global cardinal_ref, tg_logs
    cardinal_ref = card
    tg_logs = TgLogs(card) if card.telegram else None
    _stop_event.clear()
    _start_setup()
    threading.Thread(target=SteamGuard.sync_time_sync, name="ASRplus-Time", daemon=True).start()
    threading.Thread(target=rental_check_loop, args=(card,), name="ASRplus-Rents", daemon=True).start()
    if not card.telegram:
        return
    tg, bot = card.telegram, card.telegram.bot

    def send(cid, text, kb=None):
        real_id = cid.chat.id if hasattr(cid, 'chat') else cid
        return bot.send_message(real_id, text, reply_markup=kb, parse_mode='HTML')

    def edit(msg_or_cb, text, kb=None):
        msg = getattr(msg_or_cb, "message", msg_or_cb)
        if getattr(msg, "photo", None):
            return send(msg.chat.id, text, kb)
        try:
            return bot.edit_message_text(text, msg.chat.id, msg.message_id,
                                         reply_markup=kb, parse_mode="HTML")
        except Exception as exc:
            if "message is not modified" in str(exc).lower():
                return
            logger.warning("[ASRplus] Не удалось обновить меню: %s", type(exc).__name__)
            return send(msg.chat.id, text, kb)

    def answer(cb, msg=None, alert=False):
        if getattr(_callback, "answered", None) == cb.id:
            return
        _callback.answered = cb.id
        try:
            return bot.answer_callback_query(cb.id, msg, show_alert=alert)
        except Exception:
            pass

    def _p(c, idx=-1):
        try:
            return c.data.split(":")[idx]
        except (IndexError, AttributeError):
            return ""

    def _pid(c, idx=-1):
        try:
            return int(_p(c, idx))
        except (ValueError, TypeError):
            logger.warning(f"[ASRplus] Некорректный callback_data (устаревшая кнопка?): {getattr(c, 'data', None)!r}")
            return 0

    def _back_kb(cb=None):
        return K().add(B("⬅️ Назад", None, cb or CBT.MAIN))

    def _send_txt_file(chat_id, fname, content, caption):
        data = content.encode("utf-8")
        try:
            bot.send_document(chat_id, (fname, data), caption=caption, parse_mode="HTML")
        except Exception as e:
            logger.warning(f"[ASRplus] Ошибка отправки {fname}: {e}")
            bot.send_message(chat_id, f"❌ Не удалось отправить {fname}: {_safe_err(e)}", parse_mode="HTML")

    def _ask(chat_id, user_id, state, text, kb=None):
        msg = bot.send_message(chat_id, text, reply_markup=kb, parse_mode='HTML')
        _temp_storage.setdefault(user_id, {})["bot_msg_id"] = msg.message_id
        tg.set_state(chat_id, msg.message_id, user_id, state, {})
        return msg.message_id

    def _cleanup_dialog(chat_id, user_id, user_msg_id):
        d = _temp_storage.get(user_id, {})
        bot_msg_id = d.get("bot_msg_id")
        tg.clear_state(chat_id, user_id, False)
        if bot_msg_id:
            try:
                bot.delete_message(chat_id, bot_msg_id)
            except Exception:
                pass
        if user_msg_id:
            try:
                bot.delete_message(chat_id, user_msg_id)
            except Exception:
                pass
        if "bot_msg_id" in d:
            del d["bot_msg_id"]

    def _main_text():
        s = AccountRepo.get_stats()
        lines = [
            f"<b>ASR+ · Аренда Steam</b>   <code>v{VERSION}</code>", "",
            f"Свободно  <b>{s[RentStatus.FREE]}</b>     В аренде  <b>{s[RentStatus.ACTIVE]}</b>",
            f"На паузе  <b>{s[RentStatus.FROZEN]}</b>     Ошибки  <b>{s[RentStatus.ERROR]}</b>",
            f"Всего аккаунтов  <b>{s['total']}</b>     Лотов  <b>{len(SETTINGS.lots)}</b>",
        ]
        if s[RentStatus.BUSY]:
            lines.append(f"В обработке  <b>{s[RentStatus.BUSY]}</b>")
        if not s["total"] or not SETTINGS.lots:
            lines.extend(["", "<i>Добавьте аккаунт и лот с одинаковым тегом.</i>"])
        return "\n".join(lines)

    def _main_kb():
        kb = K()
        label = "🟢 Автовыдача включена" if SETTINGS.enabled else "⚪ Автовыдача выключена"
        kb.row(B(label, None, f"{CBT.TOGGLE}:enabled"))
        kb.row(B("👤 Аккаунты", None, CBT.ACC_MENU), B("🏷 Лоты", None, CBT.LOTS))
        kb.row(B("⏱ Аренды", None, CBT.ACTIVE_RENTS), B("📊 Статистика", None, CBT.STATS))
        kb.row(B("⚙️ Настройки", None, CBT.FUNCTIONS))
        kb.row(B("‹ Плагины", None, f"{_CBT.EDIT_PLUGIN}:{UUID}:0"), B("↻ Обновить", None, CBT.MAIN))
        return kb

    def _config_kb():
        kb = K(row_width=1)
        for key, label in [
            ("auto_disable_lots", "Скрывать пустые лоты"),
            ("auto_enable_lots", "Включать при пополнении"),
            ("autoback_on_error", "Возврат при ошибке"),
            ("save_deleted_acc", "Копия при удалении в чат"),
            ("auto_refund_1star", "Возврат за 1 ⭐"),
        ]:
            enabled = getattr(SETTINGS, key)
            cb = f"{CBT.TOGGLE}:{key}"
            if key == "auto_refund_1star" and not enabled:
                cb = CBT.CONFIRM_1STAR_REFUND
            kb.add(B(f"{_is_on(enabled)} {label}", None, cb))
        kb.add(B("‹ Настройки", None, CBT.FUNCTIONS))
        return kb

    def confirm_1star_refund_prompt(c):
        answer(c)
        mins = ONE_STAR_REFUND_WINDOW_SECONDS // 60
        text = (
            "⭐️ <b>АВТО-ВОЗВРАТ 1 ЗВЕЗДА</b>\n\n"
            "Как это работает:\n"
            f"∟ Покупатель ставит отзыв 1⭐ в первые {mins} минут аренды → "
            "оформляется автоматический возврат средств, аккаунту меняется "
            "пароль, аренда прекращается.\n"
            f"∟ Если с начала аренды прошло больше {mins} минут → возврата "
            "НЕ будет, решение остаётся за продавцом вручную.\n\n"
            "Включить эту функцию?"
        )
        kb = K(row_width=2)
        kb.add(B("✅ Да, включить", None, f"{CBT.TOGGLE}:auto_refund_1star"),
               B("❌ Отмена", None, CBT.FUNCTIONS))
        edit(c.message, text, kb)

    def open_main(c):
        edit(c.message, _main_text(), _main_kb())

    def open_main_cmd(m):
        uid = m.from_user.id
        if _temp_storage.get(uid, {}).get("bot_msg_id"):
            tg.clear_state(m.chat.id, uid, False)
        _temp_storage.pop(uid, None)
        send(m.chat.id, _main_text(), _main_kb())

    def open_about(c):
        text = (
            f"<b>ASR+ {VERSION}</b> · @DzhantDev\n\n"
            "<b>Первая аренда</b>\n"
            "1. Добавьте аккаунт и задайте тег, например <code>cs2</code>.\n"
            "2. Добавьте лот по ссылке или ID. Выберите тот же тег и часы за единицу.\n"
            "3. Проверьте служебный ID в описании лота и включите автовыдачу.\n\n"
            "Если за единицу задано 2 часа, покупка 3 единиц даст 6 часов. "
            "Для команды <code>!продлить</code> привяжите лот продления.\n\n"
            "<b>Команды покупателя</b>\n" + BUYER_COMMANDS_TEXT
        )
        edit(c.message, text, _back_kb(CBT.FUNCTIONS))

    def cmd_free(m):
        send(m.chat.id, *_account_page(CBT.FREE_ACCS, 0))

    def cmd_busy(m):
        send(m.chat.id, *_account_page(CBT.ACTIVE_RENTS, 0))

    def open_config(c):
        edit(c.message, "<b>Автоматика</b>\n\n🟢 Включено   🔴 Выключено\n"
             "После сбоя смены пароля аккаунт остаётся в ошибках до проверки.", _config_kb())

    def open_functions(c):
        kb = K()
        for left, right in [
            (("⚙️ Автоматика", CBT.CONFIG), ("⭐ Бонусы", CBT.REVS)),
            (("💬 Сообщения", CBT.MSGS), ("🔔 Уведомления", CBT.NOTIFS)),
            (("🚫 Чёрный список", CBT.BLACKLIST), ("🔐 Копии паролей", CBT.PWD_BACKUPS)),
        ]:
            kb.row(B(left[0], None, left[1]), B(right[0], None, right[1]))
        kb.row(B("📖 Как настроить ASR+", None, CBT.ABOUT))
        kb.row(B("‹ Главное меню", None, CBT.MAIN))
        edit(c.message, "<b>Настройки ASR+</b>\n\nВыберите раздел.", kb)

    def open_pwd_backups(c):
        with _pwd_backup_lock:
            items = sorted(
                ((k, v) for k, v in PWD_BACKUPS.items() if v.get("bot") or v.get("human")),
                key=lambda kv: (kv[1].get("login") or "").lower()
            )
        kb = K(row_width=1)
        if not items:
            edit(c.message,
                 "💾 <b>Бэкапы паролей</b>\n\nПока нет сохранённых паролей.\n\n"
                 "∟ Сюда попадают пароли, которые менял <b>бот</b> (хранятся последние "
                 f"{PWD_BACKUP_LIMIT} шт.), и пароли, заданные <b>вручную</b> (хранятся последние "
                 f"{PWD_BACKUP_HUMAN_LIMIT} шт.).",
                 _back_kb(CBT.FUNCTIONS))
            return
        for acc_id, data in items:
            login = data.get("login") or f"#{acc_id}"
            bcount = len(data.get("bot", []))
            hcount = len(data.get("human", []))
            kb.add(B(f"🔑 {login}  (бот: {bcount} / ручн: {hcount})", None,
                     f"{CBT.PWD_BACKUP_ACC}:{acc_id}"))
        kb.add(B("📄 Скачать все (.txt)", None, CBT.PWD_BACKUP_DL_ALL))
        kb.add(B("⬅️ Назад", None, CBT.FUNCTIONS))
        edit(c.message,
             "💾 <b>Бэкапы паролей</b>\n\n"
             "∟ <i>бот</i> — пароли, изменённые автоматически/ботом (хранятся последние "
             f"{PWD_BACKUP_LIMIT} шт., старые удаляются)\n"
             "∟ <i>ручн</i> — пароли, заданные администратором вручную (хранятся последние "
             f"{PWD_BACKUP_HUMAN_LIMIT} шт., старые удаляются)\n\n"
             "Выберите аккаунт:",
             kb)

    def open_pwd_backup_detail(c):
        acc_id = _pid(c)
        data = PWD_BACKUPS.get(str(acc_id))
        if not data:
            return answer(c, "❌ Нет данных", True)
        login = data.get("login") or f"#{acc_id}"
        bot_list = list(reversed(data.get("bot", [])))
        human_list = list(reversed(data.get("human", [])))
        lines = [f"💾 <b>Бэкап паролей: <code>{login}</code></b>\n"]
        lines.append(f"🤖 <b>Изменено ботом</b> ({len(bot_list)}/{PWD_BACKUP_LIMIT}):")
        if bot_list:
            for r in bot_list:
                lines.append(f"  ∟ <code>{r.get('password','')}</code>  —  {r.get('changed_at','')}")
        else:
            lines.append("  ∟ (пусто)")
        lines.append("")
        lines.append(f"✏️ <b>Изменено вручную</b> ({len(human_list)}/{PWD_BACKUP_HUMAN_LIMIT}):")
        if human_list:
            for r in human_list:
                lines.append(f"  ∟ <code>{r.get('password','')}</code>  —  {r.get('changed_at','')}")
        else:
            lines.append("  ∟ (пусто)")
        kb = K(row_width=1)
        kb.add(B("📄 Скачать .txt", None, f"{CBT.PWD_BACKUP_DL_ACC}:{acc_id}"))
        kb.add(B("⬅️ Назад", None, CBT.PWD_BACKUPS))
        edit(c.message, "\n".join(lines)[:4000], kb)

    def _pwd_backup_txt_block(acc_id, data) -> str:
        login = data.get("login") or f"#{acc_id}"
        bot_list = data.get("bot", [])
        human_list = data.get("human", [])
        lines = [
            f"  #{acc_id}  {login}",
            f"  {'─' * 36}",
            f"  [БОТ — последние {len(bot_list)}/{PWD_BACKUP_LIMIT}]",
        ]
        if bot_list:
            for r in reversed(bot_list):
                lines.append(f"    {r.get('changed_at','—')}  :  {r.get('password','')}")
        else:
            lines.append("    (пусто)")
        lines.append(f"  [ВРУЧНУЮ — последние {len(human_list)}/{PWD_BACKUP_HUMAN_LIMIT}]")
        if human_list:
            for r in reversed(human_list):
                lines.append(f"    {r.get('changed_at','—')}  :  {r.get('password','')}")
        else:
            lines.append("    (пусто)")
        return "\n".join(lines)

    def pwd_backup_download_all(c):
        answer(c)
        chat_id = c.message.chat.id
        now_str = _fmt(_now())
        with _pwd_backup_lock:
            bk_snapshot = {k: v for k, v in PWD_BACKUPS.items() if v.get("bot") or v.get("human")}
        if not bk_snapshot:
            return bot.send_message(chat_id, "❌ Нет сохранённых паролей для экспорта", parse_mode="HTML")
        lines = [
            "ASRplus — БЭКАПЫ ПАРОЛЕЙ (все аккаунты)",
            f"Экспорт: {now_str}",
            f"Аккаунтов: {len(bk_snapshot)} шт.",
            "=" * 40,
        ]
        for acc_id, data in sorted(bk_snapshot.items(), key=lambda kv: (kv[1].get("login") or "").lower()):
            lines.append("")
            lines.append(_pwd_backup_txt_block(acc_id, data))
        lines += ["", "=" * 40]
        _send_txt_file(
            chat_id, "pwd_backups.txt", "\n".join(lines),
            f"💾 <b>pwd_backups.txt</b>\n∟ Бэкапы паролей\n∟ {len(bk_snapshot)} аккаунтов  |  {now_str}"
        )

    def pwd_backup_download_acc(c):
        acc_id = _pid(c)
        answer(c)
        chat_id = c.message.chat.id
        now_str = _fmt(_now())
        data = PWD_BACKUPS.get(str(acc_id))
        if not data:
            return bot.send_message(chat_id, "❌ Нет данных для этого аккаунта", parse_mode="HTML")
        login = data.get("login") or f"#{acc_id}"
        lines = [
            f"ASRplus — БЭКАП ПАРОЛЕЙ: {login}",
            f"Экспорт: {now_str}",
            "=" * 40,
            "",
            _pwd_backup_txt_block(acc_id, data),
            "",
            "=" * 40,
        ]
        _send_txt_file(
            chat_id, f"pwd_backup_{login}.txt", "\n".join(lines),
            f"💾 <b>pwd_backup_{login}.txt</b>\n∟ Бэкап паролей: <code>{login}</code>  |  {now_str}"
        )

    def open_blacklist(c):
        bl = SETTINGS.blacklist
        kb = K(row_width=1)
        for uname in bl:
            kb.add(B(f"🚫 {uname}  ❌", None, f"{CBT.BLACKLIST_DEL}:{uname}"))
        kb.add(B("➕ Добавить в ЧС", None, CBT.BLACKLIST_ADD))
        kb.add(B("⬅️ Назад", None, CBT.FUNCTIONS))
        txt = f"<b>🚫 Чёрный список</b> ({len(bl)} польз.)\n\n"
        if bl:
            txt += "\n".join(f"∟ <code>{u}</code>" for u in bl)
            txt += "\n\nНажмите на пользователя чтобы удалить."
        else:
            txt += "Список пуст."
        edit(c.message, txt, kb)

    def blacklist_add_start(c):
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})
        _ask(c.message.chat.id, c.from_user.id, States.BLACKLIST_ADD,
             "🚫 <b>Добавить в чёрный список</b>\n\nВведите <b>ник покупателя</b> (как на FunPay):",
             _back_kb(CBT.BLACKLIST))

    def _h_blacklist_add(m):
        uname = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not uname:
            send(m.chat.id, "❌ Ник не может быть пустым", _back_kb(CBT.BLACKLIST))
            return
        SETTINGS.add_to_blacklist(uname)
        send(m.chat.id, f"✅ <code>{uname}</code> добавлен в чёрный список", _back_kb(CBT.BLACKLIST))

    def blacklist_del(c):
        uname = c.data.split(":", 1)[1] if ":" in c.data else ""
        if not uname:
            return answer(c, "❌ Ошибка", True)
        SETTINGS.remove_from_blacklist(uname)
        answer(c, f"✅ {uname} удалён из ЧС")
        open_blacklist(c)

    def acc_set_limit_start(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})["lim_acc_id"] = acc.id
        cur = f"{acc.time_limit_hours}ч" if acc.time_limit_hours else "не задан"
        _ask(c.message.chat.id, c.from_user.id, States.SET_LIMIT,
             f"⏱ <b>Лимит времени аренды</b>\n"
             f"∟ Аккаунт: <code>{acc.login}</code>\n"
             f"∟ Текущий лимит: <code>{cur}</code>\n\n"
             f"Введите максимальное кол-во часов аренды (или <code>0</code> чтобы убрать лимит):",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _h_set_limit(m):
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("lim_acc_id")
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not aid:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        try:
            val = float((m.text or "").strip())
            if val < 0:
                raise ValueError
        except ValueError:
            send(m.chat.id, "❌ Введите положительное число или 0", _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
            return
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc:
                send(m.chat.id, "❌ Аккаунт не найден", _main_kb())
                return
            acc.time_limit_hours = val if val > 0 else None
            _save_accounts()
        if val > 0:
            send(m.chat.id, f"✅ Лимит для <code>{acc.login}</code> установлен: <code>{val}ч</code>",
                 _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
        else:
            send(m.chat.id, f"✅ Лимит для <code>{acc.login}</code> снят",
                 _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))

    def toggle_setting(c):
        p = _p(c)
        if p not in ("enabled", "autoback_on_error", "auto_disable_lots", "auto_enable_lots",
                     "save_deleted_acc", "auto_refund_1star", "notification_order_completed",
                     "notification_error", "notification_refund"):
            return answer(c, "❌ Недопустимое поле", True)
        SETTINGS.toggle(p)
        if p.startswith("notification"):
            open_notifs(c)
        elif p == "enabled":
            open_main(c)
        else:
            open_config(c)

    def open_acc_menu(c):
        kb = K()
        if ACCOUNTS:
            kb.row(B("📋 Все", None, f"{CBT.ACC_LIST}:0"), B("🏷 По тегам", None, f"{CBT.ACC_BY_TAG}:0"))
            kb.row(B("🔎 Поиск", None, CBT.ACC_SEARCH), B("🟢 Свободные", None, CBT.FREE_ACCS))
            if any(a.status == RentStatus.ERROR for a in ACCOUNTS):
                kb.row(B("⚠️ Аккаунты с ошибками", None, CBT.ERRORS))
        kb.row(B("＋ Добавить", None, CBT.ACC_ADD), B("📦 Импорт и экспорт", None, CBT.BULK_ACCS))
        kb.row(B("‹ Главное меню", None, CBT.MAIN))
        edit(c.message, f"<b>Аккаунты · {len(ACCOUNTS)}</b>\n\n"
             "Связь с лотами задаётся общим тегом.", kb)

    def open_bulk_accs(c):
        _temp_storage.get(c.from_user.id, {}).pop("bulk_data", None)
        answer(c)
        total = len(ACCOUNTS)
        text = (
            f"<b>📦 Массовая загрузка аккаунтов</b>\n\n"
            f"∟ Сейчас в базе: <b>{total}</b> аккаунтов\n\n"
            f"<b>Загрузить:</b> отправьте файл <code>accounts_bulk.json</code>\n"
            f"<i>Формат: список объектов, каждый содержит login, password, tag, mafile</i>\n\n"
            f"<b>Выгрузить:</b> бот отправит файл который можно загрузить обратно"
        )
        kb = K(row_width=1)
        kb.add(B("⬆️ Загрузить аккаунты (JSON)", None, CBT.BULK_UPLOAD))
        kb.add(B("⬇️ Выгрузить аккаунты (JSON)", None, CBT.BULK_DOWNLOAD))
        kb.add(B("⬅️ Назад", None, CBT.ACC_MENU))
        edit(c.message, text, kb)

    def bulk_upload_start(c):
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})
        _ask(
            c.message.chat.id, c.from_user.id, States.BULK_MAFILE,
            "📤 <b>Загрузка аккаунтов</b>\n\n"
            "Отправьте файл <code>accounts_bulk.json</code>\n\n"
            "Формат файла:\n"
            "<pre>[\n"
            "  {\n"
            '    "login": "username",\n'
            '    "password": "pass123",\n'
            '    "tag": "default",\n'
            '    "mafile": { ... }\n'
            "  },\n"
            "  ...\n"
            "]</pre>\n\n"
            "⚠️ Поле <code>mafile</code> должно содержать полный JSON содержимый .maFile",
            _back_kb(CBT.BULK_ACCS)
        )

    def _h_bulk_mafile(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.BULK_MAFILE):
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        content = None
        if m.document:
            try:
                fi = bot.get_file(m.document.file_id)
                raw = bot.download_file(fi.file_path)
                content = raw.decode("utf-8")
            except Exception as e:
                send(m.chat.id, f"❌ Ошибка чтения файла: {_safe_err(e)}", _back_kb(CBT.BULK_ACCS))
                return
        elif m.text:
            content = m.text.strip()

        if not content:
            send(m.chat.id, "❌ Отправьте файл accounts_bulk.json или JSON текст", _back_kb(CBT.BULK_ACCS))
            return

        try:
            data = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _back_kb(CBT.BULK_ACCS))
            return

        if not isinstance(data, list):
            send(m.chat.id, "❌ Ожидается список (массив) аккаунтов", _back_kb(CBT.BULK_ACCS))
            return

        if not data:
            send(m.chat.id, "❌ Файл пустой (нет аккаунтов)", _back_kb(CBT.BULK_ACCS))
            return

        errors = []
        valid = []
        for i, item in enumerate(data):
            if not isinstance(item, dict):
                errors.append(f"[{i+1}] не словарь")
                continue
            login = (item.get("login") or "").strip()
            password = (item.get("password") or "").strip()
            tag = _ntag(item.get("tag") or "default")
            mafile = item.get("mafile")

            if not login:
                errors.append(f"[{i+1}] нет поля login")
                continue
            if not password:
                errors.append(f"[{i+1}] {login}: нет поля password")
                continue
            if not isinstance(mafile, dict):
                errors.append(f"[{i+1}] {login}: mafile должен быть объектом")
                continue
            missing = _validate_mafile(mafile)
            if missing:
                errors.append(f"[{i+1}] {login}: в mafile нет {', '.join(missing)}")
                continue
            valid.append({"login": login, "password": password, "tag": tag, "mafile": mafile})

        if not valid:
            err_lines = "\n".join(errors[:15])
            send(m.chat.id, f"❌ Нет валидных аккаунтов.\n\nОшибки:\n{err_lines}", _back_kb(CBT.BULK_ACCS))
            return

        _temp_storage.setdefault(m.from_user.id, {})["bulk_data"] = valid

        skip_existing = sum(1 for v in valid if any(a.login.lower() == v["login"].lower() for a in ACCOUNTS))
        to_add = len(valid) - skip_existing

        warn_text = ""
        if errors:
            warn_text = f"\n⚠️ Пропущено с ошибками: {len(errors)}"
        if skip_existing:
            warn_text += f"\n⚠️ Уже существует (будут пропущены): {skip_existing}"

        kb = K(row_width=2)
        kb.add(B("✅ Добавить", None, f"{CBT.BULK_CONFIRM}:yes"),
               B("❌ Отмена", None, CBT.BULK_ACCS))

        send(m.chat.id,
             f"📦 <b>Подтверждение загрузки</b>\n\n"
             f"∟ Всего в файле: <b>{len(data)}</b>\n"
             f"∟ Будет добавлено: <b>{to_add}</b>{warn_text}\n\n"
             f"Продолжить?",
             kb)

    def bulk_confirm(c):
        action = _p(c)
        answer(c)
        if action != "yes":
            open_bulk_accs(c)
            return
        data = _temp_storage.get(c.from_user.id, {}).pop("bulk_data", [])
        if not data:
            return answer(c, "❌ Данные утеряны", True)

        added = []
        skipped = []
        errors_add = []
        for item in data:
            login = item["login"]
            password = item["password"]
            tag = item["tag"]
            mafile = item["mafile"]
            mafile_login = (mafile.get("account_name") or "").strip()
            actual_login = mafile_login if mafile_login else login
            ok, msg = AccountRepo.add(actual_login, password, mafile, tag)
            if ok:
                added.append(actual_login)
            else:
                if "уже существует" in msg:
                    skipped.append(actual_login)
                else:
                    errors_add.append(f"{actual_login}: {msg}")

        _save_accounts()
        _invalidate_lots_cache()

        if added and SETTINGS.auto_enable_lots and cardinal_ref:
            tags_to_enable = list({_ntag(item["tag"]) for item in data if (item.get("login") or "").strip() in added or
                                   (item.get("mafile", {}).get("account_name") or "").strip() in added})
            def _auto_enable_bulk(tags=tags_to_enable):
                for tag in tags:
                    toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                    if toggled and tg_logs:
                        tg_logs.lots_auto_enabled(tag, toggled)
            threading.Thread(target=_auto_enable_bulk, daemon=True).start()

        result_lines = [f"✅ <b>Загрузка завершена</b>\n",
                        f"∟ Добавлено: <b>{len(added)}</b>"]
        if skipped:
            result_lines.append(f"∟ Пропущено (уже есть): <b>{len(skipped)}</b>")
        if errors_add:
            result_lines.append(f"∟ Ошибки: <b>{len(errors_add)}</b>")
            result_lines.append("\nОшибки:")
            result_lines.extend(f"  ∟ {e}" for e in errors_add[:10])
        if added:
            result_lines.append(f"\nДобавленные ({min(len(added),10)} из {len(added)}):")
            result_lines.extend(f"  ∟ <code>{l}</code>" for l in added[:10])
            if len(added) > 10:
                result_lines.append(f"  ... и ещё {len(added)-10}")

        kb = K(row_width=1)
        kb.add(B("⬅️ Назад", None, CBT.ACC_MENU))
        edit(c.message, "\n".join(result_lines), kb)

    def bulk_download(c):
        answer(c)
        chat_id = c.message.chat.id
        with _data_lock:
            accs_snapshot = list(ACCOUNTS)

        if not accs_snapshot:
            return answer(c, "❌ Нет аккаунтов для выгрузки", True)

        export_data = []
        for a in accs_snapshot:
            export_data.append({
                "login": a.login,
                "password": a.password,
                "tag": a.tag,
                "mafile": a.mafile
            })

        content = json.dumps(export_data, indent=2, ensure_ascii=False, default=str)
        data_bytes = content.encode("utf-8")
        now_str = _fmt(_now()).replace(":", "-").replace(" ", "_")
        filename = f"accounts_bulk_{now_str}.json"

        try:
            bot.send_document(
                chat_id,
                (filename, data_bytes),
                caption=(
                    f"📦 <b>{filename}</b>\n"
                    f"∟ Аккаунтов: {len(export_data)}\n"
                    f"∟ Содержит: login, password, tag, mafile\n"
                    f"∟ Для загрузки: Аккаунты → Массовая загрузка → Загрузить"
                ),
                parse_mode="HTML"
            )
            logger.info(f"[ASRplus] Выгружено {len(export_data)} аккаунтов в {filename}")
        except Exception as e:
            logger.warning(f"[ASRplus] Ошибка выгрузки аккаунтов: {e}")
            bot.send_message(chat_id, f"❌ Не удалось отправить файл: {_safe_err(e)}", parse_mode="HTML")

    def open_acc_list(c):
        pg = _pid(c)
        kb = K(row_width=1)
        with _data_lock:
            accounts = list(ACCOUNTS)
        items, nav = _paginate(accounts, pg, CBT.ACC_LIST)
        for acc in items:
            icon = ICON_STATUS.get(acc.status, "❓")
            owner = f" · {acc.owner}" if acc.owner else ""
            kb.add(B(f"{icon} {acc.login} [{acc.tag}]{owner}", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        if nav:
            kb.row(*nav)
        kb.add(B("‹ Аккаунты", None, CBT.ACC_MENU))
        edit(c.message, f"<b>Аккаунты · {len(accounts)}</b>", kb)

    def open_acc_by_tag(c):
        parts = c.data.split(':')
        selected_tag = parts[1] if len(parts) > 1 and parts[1] else None
        tags = AccountRepo.all_tags()
        if not tags:
            return answer(c, '❌ Нет аккаунтов', True)
        if not selected_tag or selected_tag == '0':
            kb = K(row_width=2)
            for tag in sorted(tags):
                free = AccountRepo.count_free(tag).get(_ntag(tag), 0)
                total_tag = sum(1 for a in ACCOUNTS if _ntag(a.tag) == _ntag(tag))
                free_icon = "🟢" if free > 0 else "🔴"
                kb.add(B(f'🏷 {tag}  ({total_tag} акк / {free} {free_icon})', None, f'{CBT.ACC_BY_TAG}:{tag}'))
            kb.add(B('⬅️ Назад', None, CBT.ACC_MENU))
            edit(c.message, '<b>🏷 Сортировка по тегам</b>\n\nВыберите тег:', kb)
        else:
            accs = [a for a in ACCOUNTS if _ntag(a.tag) == _ntag(selected_tag)]
            try:
                pg = int(parts[2]) if len(parts) > 2 else 0
            except ValueError:
                pg = 0
            total = len(accs)
            tp = max(1, (total + PAGE_SIZE - 1) // PAGE_SIZE)
            pg = max(0, min(pg, tp - 1))
            start, end = pg * PAGE_SIZE, (pg + 1) * PAGE_SIZE
            kb = K(row_width=1)
            for acc in accs[start:end]:
                icon = ICON_STATUS.get(acc.status, '❓')
                owner = f' | {acc.owner}' if acc.owner else ''
                kb.add(B(f'{icon} {acc.login}{owner}', None, f'{CBT.ACC_DETAIL}:{acc.id}'))
            nav = []
            if pg > 0:
                nav.append(B('⬅️', None, f'{CBT.ACC_BY_TAG}:{selected_tag}:{pg-1}'))
            nav.append(B(f'{pg+1}/{tp}', None, _CBT.EMPTY))
            if end < total:
                nav.append(B('➡️', None, f'{CBT.ACC_BY_TAG}:{selected_tag}:{pg+1}'))
            if nav:
                kb.row(*nav)
            kb.add(B('🔙 К тегам', None, f'{CBT.ACC_BY_TAG}:0'))
            edit(c.message, f'<b>🏷 Тег: {selected_tag} ({total})</b>', kb)

    def acc_search_start(c):
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})
        _ask(c.message.chat.id, c.from_user.id, States.ACC_SEARCH,
             "🔍 <b>Поиск аккаунта</b>\n\nВведите логин (или часть):", _back_kb(CBT.ACC_MENU))

    def _h_acc_search(m):
        query = (m.text or "").strip().lower()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not query:
            send(m.chat.id, "❌ Введите логин для поиска", _back_kb(CBT.ACC_MENU))
            return
        results = [a for a in ACCOUNTS if query in a.login.lower() or query in _ntag(a.tag)]
        if not results:
            send(m.chat.id, f"🔍 <b>Ничего не найдено</b> по запросу: <code>{query}</code>", _back_kb(CBT.ACC_MENU))
            return
        kb = K(row_width=1)
        for acc in results[:20]:
            icon = ICON_STATUS.get(acc.status, "❓")
            owner = f" | {acc.owner}" if acc.owner else ""
            kb.add(B(f"{icon} {acc.login} [{acc.tag}]{owner}", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        kb.add(B("⬅️ Назад", None, CBT.ACC_MENU))
        send(m.chat.id, f"🔍 <b>Результаты ({len(results)})</b> по: <code>{query}</code>", kb)

    _STATUS_LABEL = {
        RentStatus.FREE: "Свободен",
        RentStatus.ACTIVE: "В аренде",
        RentStatus.BUSY: "Занят",
        RentStatus.ERROR: "Ошибка",
        RentStatus.FINISHED: "Завершён",
        RentStatus.REFUND: "Возврат",
        RentStatus.FROZEN: "На паузе",
    }

    def _acc_text(acc):
        icon = ICON_STATUS.get(acc.status, "❓")
        status_lbl = _STATUS_LABEL.get(acc.status, acc.status)
        if acc.status == RentStatus.FROZEN:
            status_lbl = "На паузе (был свободен)" if acc.frozen_from == RentStatus.FREE else "На паузе (аренда приостановлена)"
        lines = [
            f"{icon} <b>{_esc(acc.login)}</b>  <code>#{acc.id}</code>",
            "",
            f"∟ 🏷 Тег: <code>{_esc(acc.tag)}</code>",
            f"∟ 📶 Статус: <b>{status_lbl}</b>",
        ]
        if acc.status == RentStatus.ACTIVE:
            if acc.owner:
                lines.append(f"∟ 👤 Арендатор: <code>{_esc(acc.owner)}</code>")
            if acc.rental_start:
                lines.append(f"∟ 🟢 Начало: <code>{acc.rental_start}</code>")
            if acc.rental_end:
                lines.append(f"∟ 🔴 Конец: <code>{acc.rental_end}</code>")
                lines.append(f"∟ ⏳ Осталось: <b>{_remaining_str(acc.rental_end)}</b>")
            if acc.current_order:
                lines.append(f"∟ 🧾 Заказ: <code>{acc.current_order[:20]}...</code>")
        lines.append(f"∟ 🔢 Доступов: <code>{acc.access_count}</code>")
        if acc.time_limit_hours:
            lines.append(f"∟ ⏱ Лимит аренды: <code>{acc.time_limit_hours}ч</code>")
        if acc.status == RentStatus.ERROR:
            lines.append("")
            lines.append("⚠️ <i>Требуется внимание: аккаунт помечен как неисправный</i>")
        return "\n".join(lines)

    def _acc_kb(acc):
        kb = K(row_width=2)
        kb.add(B("🔑 Выдать код", None, f"{CBT.ACC_CODE}:{acc.id}"),
               B("🔄 Сменить пароль", None, f"{CBT.ACC_CHPWD}:{acc.id}"))
        kb.add(B("✏️ Обновить пароль", None, f"{CBT.ACC_SET_PWD}:{acc.id}"),
               B("🗂 Обновить maFile", None, f"{CBT.ACC_EDIT_MAFILE}:{acc.id}"))
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            kb.add(B("⏹ Остановить", None, f"{CBT.ACC_STOP}:{acc.id}"),
                   B("⏰ Продлить", None, f"{CBT.ACC_EXTEND}:{acc.id}"))
        if acc.status in (RentStatus.ACTIVE, RentStatus.FREE):
            kb.add(B("⏸ Заморозить", None, f"{CBT.ACC_FREEZE}:{acc.id}"))
        if acc.status == RentStatus.FROZEN:
            kb.add(B("▶️ Разморозить", None, f"{CBT.ACC_UNFREEZE}:{acc.id}"))
        if acc.status in (RentStatus.ACTIVE, RentStatus.FROZEN):
            kb.add(B("♻️ Заменить аккаунт", None, f"{CBT.ACC_REPLACE}:{acc.id}"))
        if acc.status == RentStatus.FREE:
            kb.add(B("🤝 Ручная аренда", None, f"{CBT.ACC_MANUAL}:{acc.id}"))
        if acc.status == RentStatus.ERROR:
            kb.add(B("🔓 Проверил, вернуть в выдачу", None, f"{CBT.ACC_RESET}:{acc.id}"))
        kb.add(B("⏱ Установить лимит", None, f"{CBT.ACC_SET_LIMIT}:{acc.id}"))
        kb.add(B("🗑 Удалить", None, f"{CBT.ACC_DEL_CONFIRM}:{acc.id}"))
        kb.add(B("⬅️ К списку", None, f"{CBT.ACC_LIST}:0"))
        return kb

    def open_acc_detail(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        edit(c.message, _acc_text(acc), _acc_kb(acc))

    def acc_del_confirm(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.current_order or acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            return answer(c, "❌ Аккаунт сейчас в аренде!", True)
        text = (f"⚠️ <b>Удалить аккаунт?</b>\n\n∟ Логин: <code>{acc.login}</code>\n"
                f"∟ Тег: <code>{acc.tag}</code>\n∟ Статус: <code>{acc.status}</code>\n\n❗ Это действие необратимо!")
        kb = K(row_width=2)
        kb.add(B("✅ Да", None, f"{CBT.ACC_DEL_YES}:{aid}"), B("❌ Нет", None, f"{CBT.ACC_DEL_NO}:{aid}"))
        edit(c.message, text, kb)

    def acc_del_yes(c):
        aid = _pid(c)
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc or not AccountRepo.delete(aid):
                return answer(c, "Аккаунт уже удалён или занят", True)
        login = acc.login
        if SETTINGS.save_deleted_acc:
            try:
                backup_text = (
                    f"🗑 <b>Аккаунт удалён — резервная копия</b>\n\n"
                    f"∟ Логин: <code>{_esc(acc.login)}</code>\n"
                    f"∟ Пароль: <code>{_html.escape(acc.password)}</code>\n"
                    f"∟ Тег: <code>{_esc(acc.tag)}</code>\n"
                    f"∟ Статус: <code>{acc.status}</code>\n"
                    f"∟ Удалён: <code>{_fmt(_now())}</code>"
                )
                bot.send_message(c.message.chat.id, backup_text, parse_mode="HTML")
            except Exception as _be:
                logger.warning(f"[ASRplus] Ошибка отправки резервной копии: {_be}")
        answer(c, f"✅ {login} удалён")
        c.data = f"{CBT.ACC_LIST}:0"
        open_acc_list(c)

    def acc_del_no(c):
        aid = _pid(c)
        answer(c, "❌ Удаление отменено")
        c.data = f"{CBT.ACC_DETAIL}:{aid}"
        open_acc_detail(c)

    def acc_code(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        ss = acc.mafile.get("shared_secret", "")
        if not ss:
            return answer(c, "❌ Нет shared_secret", True)
        code = SteamGuard.code_sync(ss)
        if code in ("ERROR", "NO_SECRET"):
            return answer(c, "❌ Ошибка генерации", True)
        if acc.status == RentStatus.ACTIVE and acc.owner_chat_id:
            end_time_str = acc.rental_end
            if not end_time_str:
                order = ORDERS.get(acc.current_order) if acc.current_order else None
                if order and hasattr(order, 'hours') and order.hours:
                    try:
                        recovered_end = _fmt(_now() + timedelta(hours=float(order.hours)))
                        with _data_lock:
                            acc.rental_end = recovered_end
                            _save_accounts()
                        end_time_str = recovered_end
                        logger.warning(f"[ASRplus] rental_end был None для acc_id={acc.id}, восстановлен: {recovered_end}")
                    except Exception:
                        pass
            _send_fp(card, acc.owner_chat_id,
                     _tmpl(SETTINGS.messages.guard_code, code=code, end_time=end_time_str or "неизвестно"))
        kb = K(row_width=2)
        kb.add(B("🔄 Новый код", None, f"{CBT.ACC_CODE}:{acc.id}"),
               B("⬅️ К аккаунту", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        edit(c.message, f"🔑 <b>Steam Guard код</b>\n\n∟ Аккаунт: <code>{acc.login}</code>\n"
                        f"∟ Код: <code>{code}</code>\n∟ Действителен ~30 сек", kb)

    def acc_stop(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
            return answer(c, "ℹ️ Не активна", True)
        with _recovering_lock:
            if acc.id in _recovering_accounts:
                return answer(c, "⏳ Уже идёт остановка", True)
            _recovering_accounts.add(acc.id)
        order = ORDERS.get(acc.current_order) if acc.current_order else None
        owner_chat_id = acc.owner_chat_id
        chat_id = c.message.chat.id
        acc_id = acc.id
        def _do():
            try:
                a = AccountRepo.get(acc_id)
                if a:
                    detail = _recover_account(card, a, order, "MANUAL_STOP")
                    if owner_chat_id and a.status == RentStatus.FREE:
                        _send_fp(card, owner_chat_id, SETTINGS.messages.rent_over)
                    if a.status == RentStatus.ERROR:
                        send(chat_id, f"⚠️ Проверьте пароль <code>{_esc(a.login)}</code>. Аккаунт исключён из выдачи. {detail or ''}")
                    else:
                        send(chat_id, f"✅ Аренда <code>{_esc(a.login)}</code> остановлена.")
            except Exception as e:
                send(chat_id, f"❌ Ошибка остановки: {_safe_err(e)}")
            finally:
                with _recovering_lock:
                    _recovering_accounts.discard(acc_id)
        answer(c)
        edit(c.message, f"⏳ Остановка <code>{acc.login}</code>...", _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))
        threading.Thread(target=_do, daemon=True).start()

    def acc_chpwd(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        chat_id = c.message.chat.id
        acc_id = acc.id
        def _do():
            a = None
            try:
                a = AccountRepo.get(acc_id)
                if not a:
                    send(chat_id, "❌ Аккаунт не найден")
                    return
                np = _change_password_with_retry(a)
                AccountRepo.set_password_bot(a.id, np)
                send(chat_id, f"✅ Пароль <code>{a.login}</code> изменён:\n<code>{np}</code>")
            except Exception as e:
                code, desc, _ = _classify_error(e)
                login = a.login if a else str(acc_id)
                send(chat_id, f"❌ Не удалось сменить пароль <code>{login}</code>\n∟ [{code}] {desc}")
        answer(c)
        edit(c.message, f"⏳ Смена пароля <code>{acc.login}</code>...", _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))
        threading.Thread(target=_do, daemon=True).start()

    def acc_extend_menu(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        kb = K(row_width=3)
        for h in [1, 2, 3, 6, 12, 24]:
            kb.add(B(f"+{h}ч", None, f"{CBT.ACC_EXTEND_DO}:{acc.id}:{h}"))
        kb.add(B("⬅️", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        edit(c.message, f"⏰ Продлить <code>{acc.login}</code> (часы):", kb)

    def acc_extend_do(c):
        try:
            parts = c.data.split(":")
            aid, h = int(parts[1]), int(parts[2])
        except (IndexError, ValueError):
            return answer(c, "❌ Неверные данные", True)
        ne = AccountRepo.extend_rent(aid, h)
        acc = AccountRepo.get(aid)
        if ne:
            if acc and acc.owner_chat_id:
                _send_fp(card, acc.owner_chat_id, _tmpl(SETTINGS.messages.extended, hours=str(h), end_time=ne))
            edit(c.message, f"✅ <code>{acc.login if acc else aid}</code> +{h}ч\n∟ Окончание: <code>{ne}</code>",
                 _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
        else:
            answer(c, "❌ Проверьте срок аренды и лимит часов", True)

    def acc_reset(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status != RentStatus.ERROR:
            return answer(c, "ℹ️ Не в ERROR", True)
        acc_tag = _ntag(acc.tag)
        if acc.current_order:
            order = ORDERS.get(acc.current_order)
            if order and order.status not in (RentStatus.FINISHED, RentStatus.REFUND):
                order.update(status=RentStatus.FINISHED)
        AccountRepo.reset_to_free(aid)
        answer(c, f"✅ {acc.login} → FREE")
        acc = AccountRepo.get(aid)
        edit(c.message, _acc_text(acc), _acc_kb(acc))
        if SETTINGS.auto_enable_lots and cardinal_ref:
            def _auto_enable_reset(tag=acc_tag):
                toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                if toggled and tg_logs:
                    tg_logs.lots_auto_enabled(tag, toggled)
            threading.Thread(target=_auto_enable_reset, daemon=True).start()

    def acc_freeze(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        was_free = acc.status == RentStatus.FREE
        if AccountRepo.freeze_account(aid):
            answer(c, "⏸ Аккаунт поставлен на паузу" if was_free else "⏸ Аренда заморожена")
            acc = AccountRepo.get(aid)
            edit(c.message, _acc_text(acc), _acc_kb(acc))
            order = ORDERS.get(acc.current_order) if acc.current_order else None
            if order:
                _send_fp(c, order.chat_id, "⏸ Ваша аренда временно приостановлена продавцом. "
                                            "Время аренды не расходуется.")
        else:
            answer(c, "❌ Заморозить можно только свободный или арендуемый аккаунт", True)

    def acc_unfreeze(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        was_free = acc.frozen_from == RentStatus.FREE
        if AccountRepo.unfreeze_account(aid):
            answer(c, "▶️ Аккаунт снят с паузы" if was_free else "▶️ Аренда возобновлена")
            acc = AccountRepo.get(aid)
            edit(c.message, _acc_text(acc), _acc_kb(acc))
            order = ORDERS.get(acc.current_order) if acc.current_order else None
            if order:
                remaining_str = _remaining_str(acc.rental_end) if acc.rental_end else "—"
                _send_fp(c, order.chat_id, _tmpl(
                    "▶️ Ваша аренда возобновлена. Осталось: $remaining",
                    remaining=remaining_str))
        else:
            answer(c, "❌ Не удалось разморозить (аккаунт не в заморозке)", True)

    def acc_replace(c):
        aid = _pid(c)
        old_acc, new_acc = AccountRepo.replace_account(aid)
        if not old_acc:
            return answer(c, "❌ Не найден", True)
        if not new_acc:
            return answer(c, f"❌ Нет свободных аккаунтов [{old_acc.tag}] с подходящим лимитом времени", True)

        order = ORDERS.get(new_acc.current_order) if new_acc.current_order else None
        sent = True
        if order and order.chat_id:
            remaining_str = _remaining_str(new_acc.rental_end) if new_acc.rental_end else "—"
            sent = _send_fp(c, order.chat_id, _tmpl(
                "♻️ Продавец заменил ваш аккаунт на новый (по техническим причинам).\n"
                "🔑 Логин: $login\n🔒 Пароль: $password\n⏳ Осталось: $remaining",
                login=new_acc.login, password=new_acc.password, remaining=remaining_str))
        if not sent:
            if new_acc.status == RentStatus.ACTIVE:
                AccountRepo.freeze_account(new_acc.id)
            answer(c, "Отправка данных не подтверждена. Аренда на паузе. Проверьте чат.", True)
        else:
            answer(c, f"♻️ Заменено: {old_acc.login} → {new_acc.login}")
        if tg_logs:
            tg_logs._send(f"♻️ Замена по заказу #{_esc(new_acc.current_order)}: "
                          f"{_esc(old_acc.login)} → {_esc(new_acc.login)}."
                          + ("" if sent else " Проверьте чат, отправка не подтверждена."))
        edit(c.message, _acc_text(new_acc), _acc_kb(new_acc))

    def acc_set_pwd(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["sp_acc_id"] = acc.id
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.SET_PWD,
             f"✏️ Введите новый пароль для <code>{acc.login}</code>:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _h_set_pwd(m):
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("sp_acc_id")
        pwd = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not aid:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        if not pwd:
            send(m.chat.id, "❌ Пароль не может быть пустым", _main_kb())
            return
        ok = AccountRepo.set_password(aid, pwd)
        acc = AccountRepo.get(aid)
        if ok and acc:
            send(m.chat.id, f"✅ Пароль для <code>{acc.login}</code> обновлён", _acc_kb(acc))
        else:
            send(m.chat.id, "❌ Не удалось обновить пароль", _main_kb())

    def acc_edit_mafile(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["em_acc_id"] = acc.id
        _temp_storage[c.from_user.id]["em_current_login"] = acc.login
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.EDIT_MAFILE,
             f"🗂 Отправьте <b>.maFile</b> для <code>{acc.login}</code> файлом или JSON текстом:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _read_mafile_content(m):
        if m.content_type == 'document' and m.document:
            file_info = bot.get_file(m.document.file_id)
            file_bytes = bot.download_file(file_info.file_path)
            return file_bytes.decode('utf-8')
        elif m.text:
            return m.text.strip()
        return None

    def _h_mafile_edit(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.EDIT_MAFILE):
            return
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("em_acc_id")
        if not aid:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        try:
            content = _read_mafile_content(m)
        except Exception as e:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, f"❌ Ошибка чтения: {_safe_err(e)}", _main_kb())
            return
        if content is None:
            _cleanup_dialog(m.chat.id, m.from_user.id, None)
            send(m.chat.id, "❌ Отправьте .maFile файлом или JSON текстом", _main_kb())
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        try:
            mf = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _main_kb())
            return
        if not isinstance(mf, dict):
            send(m.chat.id, "❌ Неверный формат maFile.", _main_kb())
            return
        missing = _validate_mafile(mf)
        if missing:
            send(m.chat.id, f"❌ Отсутствуют поля: <code>{', '.join(missing)}</code>", _main_kb())
            return
        current_login = d.get("em_current_login", "")
        mafile_login = mf.get("account_name", "").strip()
        ok, err = AccountRepo.set_mafile(aid, mf)
        acc = AccountRepo.get(aid)
        if ok and acc:
            extra = ""
            if mafile_login and current_login and mafile_login.lower() != current_login.lower():
                extra += f"\nℹ️ Логин обновлён: <code>{acc.login}</code>"
            warn = _warn_mafile(mf)
            if warn:
                extra += f"\n⚠️ Нет полей для смены пароля: <code>{', '.join(warn)}</code>"
            send(m.chat.id, f"✅ maFile обновлён{extra}", _acc_kb(acc))
        else:
            send(m.chat.id, f"❌ {err or 'Не удалось обновить maFile'}", _main_kb())

    def acc_manual_start(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status != RentStatus.FREE:
            return answer(c, "ℹ️ Не свободен", True)
        _temp_storage.setdefault(c.from_user.id, {})["man_id"] = acc.id
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.MAN_BUYER,
             f"🤝 Ручная аренда <code>{acc.login}</code>\n\nВведите <b>ник покупателя</b>:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _h_manual_buyer(m):
        _temp_storage.setdefault(m.from_user.id, {})["man_buyer"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id, States.MAN_HOURS,
             "Введите <b>количество часов</b> аренды (целое число):",
             _back_kb(f"{CBT.ACC_DETAIL}:{_temp_storage.get(m.from_user.id, {}).get('man_id', 0)}"))

    def _h_manual_hours(m):
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("man_id")
        buyer = d.get("man_buyer")
        if not aid or not buyer:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        try:
            hours = float(m.text.strip())
            if hours <= 0:
                raise ValueError
        except ValueError:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, "❌ Введите положительное число часов.", _main_kb())
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        acc = AccountRepo.manual_assign(aid, buyer, hours)
        if acc:
            send(m.chat.id, f"✅ <code>{acc.login}</code> → <code>{acc.owner}</code> на {hours} ч\n"
                            f"∟ Окончание: <code>{acc.rental_end}</code>", _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
        else:
            send(m.chat.id, "❌ Не удалось (занят?)", _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))

    def start_add(c):
        answer(c)
        _temp_storage[c.from_user.id] = {}
        _ask(c.message.chat.id, c.from_user.id, States.LOGIN, "1️⃣ Введите <b>логин</b>:", _back_kb(CBT.ACC_MENU))

    def _h_login(m):
        if m.text.startswith("/"):
            return
        login = m.text.strip()
        _temp_storage.setdefault(m.from_user.id, {})["login"] = login
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id, States.PASS, "2️⃣ Введите <b>пароль</b>:", _back_kb(CBT.ACC_MENU))

    def _h_pass(m):
        _temp_storage.setdefault(m.from_user.id, {})["password"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id, States.TAG, "3️⃣ Введите <b>тег</b> (например, default):", _back_kb(CBT.ACC_MENU))

    def _h_tag(m):
        d = _temp_storage.setdefault(m.from_user.id, {})
        d["tag"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id, States.MAFILE, "4️⃣ Отправьте <b>.maFile</b> (файлом или JSON текстом):",
             _back_kb(CBT.ACC_MENU))

    def _h_mafile(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.MAFILE):
            return
        d = _temp_storage.get(m.from_user.id, {})
        try:
            return _finish_mafile(m, d)
        finally:
            d.pop("password", None)

    def _finish_mafile(m, d):
        try:
            content = _read_mafile_content(m)
        except Exception as e:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, f"❌ Ошибка чтения: {_safe_err(e)}", _main_kb())
            return
        if content is None:
            _cleanup_dialog(m.chat.id, m.from_user.id, None)
            send(m.chat.id, "❌ Отправьте .maFile файлом или JSON текстом", _main_kb())
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        try:
            mf = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _main_kb())
            return
        if not isinstance(mf, dict):
            send(m.chat.id, "❌ Неверный формат maFile.", _main_kb())
            return
        missing = _validate_mafile(mf)
        if missing:
            send(m.chat.id, f"❌ Отсутствуют поля: <code>{', '.join(missing)}</code>", _main_kb())
            return
        if not {"login", "password", "tag"}.issubset(d):
            send(m.chat.id, "❌ Данные потеряны", _main_kb())
            return
        mafile_login = mf.get("account_name", "").strip()
        entered_login = d["login"].strip()
        actual_login = mafile_login if mafile_login else entered_login
        ok, txt = AccountRepo.add(actual_login, d["password"], mf, d["tag"])
        _invalidate_lots_cache()
        if ok:
            extra = ""
            if mafile_login and entered_login.lower() != mafile_login.lower():
                extra += f"\nℹ️ Логин из maFile: <code>{actual_login}</code>"
            warn = _warn_mafile(mf)
            if warn:
                extra += f"\n⚠️ Нет полей для смены пароля: <code>{', '.join(warn)}</code>"
            send(m.chat.id, f"✅ {txt}{extra}", _main_kb())
            if SETTINGS.auto_enable_lots and cardinal_ref:
                acc_tag = _ntag(d["tag"])
                def _auto_enable_add(tag=acc_tag):
                    toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                    if toggled and tg_logs:
                        tg_logs.lots_auto_enabled(tag, toggled)
                threading.Thread(target=_auto_enable_add, daemon=True).start()
        else:
            send(m.chat.id, f"❌ {txt}", _main_kb())

    def open_lots(c):
        _temp_storage.get(c.from_user.id, {}).pop("lots_bulk_data", None)
        lots = [(lid, SETTINGS.get_lot(lid)) for lid in list(SETTINGS.lots)]
        lots = sorted(((lid, lot) for lid, lot in lots if lot), key=lambda x: (x[1].tag, x[0]))
        stock = AccountRepo.count_free()
        kb = K(row_width=1)
        page = _pid(c) if c.data.startswith(CBT.LOTS + ":") else 0
        items, nav = _paginate(lots, page, CBT.LOTS)
        for lid, lot in items:
            free = stock.get(_ntag(lot.tag), 0)
            title = (lot.note or f"#{lid}")[:22]
            label = f"{'🟢' if free else '⚪'} {lot.tag} · {title} · {_fmt_hours(lot.hours_per_unit)} ч · {free} св."
            kb.add(B(label, None, f"{CBT.LOT_DETAIL}:{lid}"))
        if nav:
            kb.row(*nav)
        kb.row(B("＋ Добавить лот", None, CBT.LOT_ADD))
        if lots:
            kb.row(B("Включить все", None, CBT.LOTS_ENABLE_ALL), B("Выключить все", None, CBT.LOTS_DISABLE_ALL))
            kb.row(B("↑ Импорт", None, CBT.LOTS_BULK_UPLOAD), B("↓ Экспорт", None, CBT.LOTS_BULK_DOWNLOAD))
        else:
            kb.add(B("↑ Импорт из JSON", None, CBT.LOTS_BULK_UPLOAD))
        kb.row(B("‹ Главное меню", None, CBT.MAIN), B("↻ Обновить", None, f"{CBT.LOTS}:{page}"))
        edit(c.message, f"<b>Лоты · {len(lots)}</b>\n\nТег · лот · часы за единицу · свободно", kb)

    def open_lot_detail(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        lot_url = FUNPAY_LOT_URL.format(lot_id=lid)
        free_count = AccountRepo.count_free(lc.tag).get(_ntag(lc.tag), 0)
        fp_active = None
        lf = None
        try:
            # Публичный список лотов (get_user().get_lots()) не показывает лоты,
            # у которых сейчас 0 в наличии — из-за этого статус всегда был
            # "Нет данных" для таких лотов. Берём статус напрямую со страницы
            # редактирования лота (тот же способ, что использует переключение
            # лотов), это работает независимо от наличия остатка.
            lf = cardinal_ref.account.get_lot_fields(int(lid))
            if lf is not None and lf.active is not None:
                fp_active = bool(lf.active)
        except Exception:
            # Фоллбэк на кэш публичного профиля, если запрос полей лота не удался
            try:
                fp_lots = _get_cached_lots(cardinal_ref)
                fp_lot = next((l for l in fp_lots if str(l.id) == lid), None)
                if fp_lot and fp_lot.active is not None:
                    fp_active = bool(fp_lot.active)
            except Exception:
                pass
        active_str = "🟢 Включён" if fp_active is True else ("🔴 Выключен" if fp_active is False else "⚪ Нет данных")
        note_str = f"\n∟ 📝 Заметка: <code>{_esc(lc.note, 512)}</code>" if lc.note else ""
        variants = _effective_extend_options(lc)
        extend_info = ""
        if variants:
            lines = [f"{_fmt_hours(o['hours'])} ч · #{o['lot_id']} · <code>{_marker_text(o.get('write_tag'))}</code>"
                     for o in variants[:12]]
            if len(variants) > 12:
                lines.append(f"Ещё {len(variants)-12} в меню продлений")
            extend_info = "\n\n<b>Продления</b>\n" + "\n".join(lines)
        service_code = _marker_text(lc.match_tag)
        warn_str = ""
        if lf is not None:
            texts = _descriptions(lf).values()
            if _has_rent(texts):
                warn_str = "\n\n⚠️ Найдена метка Rent. ASR+ пропускает этот лот."
            elif not lc.match_tag or not all(_markers(text) == {_ntag(lc.match_tag)} for text in texts):
                warn_str = "\n\n⚠️ Проверьте метку в описании. Для восстановления нажмите «Сверить метки»."
        rate_line = f"\n∟ ⏱ 1 шт = <code>{_fmt_hours(lc.hours_per_unit)}ч</code>"
        text = (
            f"🔗 <b>Лот #{lid}</b>\n\n"
            f"∟ 🏷 Пул аккаунтов: <code>{_esc(lc.tag)}</code>{rate_line}\n"
            f"∟ 🆔 Метка заказа: <code>{service_code}</code>\n"
            f"∟ 📦 Свободных аккаунтов: <code>{free_count}</code>\n"
            f"∟ 📶 Статус на FunPay: {active_str}\n"
            f"∟ 🌐 Ссылка: {lot_url}{note_str}{extend_info}{warn_str}"
        )
        kb = K(row_width=2)
        kb.add(B("✏️ Пул аккаунтов", None, f"{CBT.LOT_EDIT}:{lid}"),
               B("🔢 Изменить ID", None, f"{CBT.LOT_RENAME}:{lid}"))
        if _needs_upgrade(lid, lc):
            kb.add(B("🏷 Обновить тег", None, f"{CBT.LOT_UPGRADE}:{lid}"))
        kb.add(B("↻ Сверить метки", None, f"{CBT.LOT_AUTO_TAG}:{lid}"))
        note_label = "✏️ Изменить заметку" if lc.note else "📝 Добавить заметку"
        kb.add(B(note_label, None, f"{CBT.LOT_NOTE}:{lid}"))
        kb.add(B(f"⏱ 1 шт = {_fmt_hours(lc.hours_per_unit)}ч ✏️", None, f"{CBT.LOT_HOURS_PER_UNIT}:{lid}"))
        # Кнопка лот-продление (единая система вариантов "часов за 1 шт" для всех лотов)
        n_opts = len(variants)
        if n_opts:
            opt_label = f"🔄 Продления · {n_opts}"
        elif lc.extend_lot_id:
            opt_label = f"🔄 Лот-продление: #{lc.extend_lot_id} ✏️"
        else:
            opt_label = "🔄 Настроить продления"
        kb.add(B(opt_label, None, f"{CBT.LOT_EXTEND_LOT}:{lid}"))
        if fp_active is True:
            kb.add(B("🔴 Выключить", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:0"))
        elif fp_active is False:
            kb.add(B("🟢 Включить", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:1"))
        else:
            kb.add(B("⚡ Вкл/Выкл", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:toggle"))
        kb.add(B("🗑 Удалить", None, f"{CBT.LOT_DEL_CONFIRM}:{lid}"))
        kb.add(B("⬅️ К списку", None, CBT.LOTS))
        edit(c.message, text, kb)

    def lots_bulk_download(c):
        answer(c)
        chat_id = c.message.chat.id
        ids = list(SETTINGS.lots.keys())
        if not ids:
            return answer(c, "❌ Нет настроенных лотов для выгрузки", True)
        export_data = []
        for lid in ids:
            lc = SETTINGS.get_lot(lid)
            if not lc:
                continue
            export_data.append({
                "lot_id": lid,
                "tag": lc.tag,
                "note": lc.note,
                "hours_per_unit": lc.hours_per_unit,
                "extend_lot_id": lc.extend_lot_id,
                "extend_options": lc.extend_options,
                "subcategory_id": lc.subcategory_id,
            })
        content = json.dumps(export_data, indent=2, ensure_ascii=False, default=str)
        data_bytes = content.encode("utf-8")
        now_str = _fmt(_now()).replace(":", "-").replace(" ", "_")
        filename = f"lots_bulk_{now_str}.json"
        try:
            bot.send_document(
                chat_id,
                (filename, data_bytes),
                caption=(
                    f"📦 <b>{filename}</b>\n"
                    f"∟ Лотов: {len(export_data)}\n"
                    f"∟ Содержит: lot_id, tag, note, hours_per_unit, "
                    f"extend_lot_id, extend_options, subcategory_id"
                ),
                parse_mode="HTML"
            )
            logger.info(f"[ASRplus] Выгружено {len(export_data)} лотов в {filename}")
        except Exception as e:
            logger.warning(f"[ASRplus] Ошибка выгрузки лотов: {e}")
            bot.send_message(chat_id, f"❌ Не удалось отправить файл: {_safe_err(e)}", parse_mode="HTML")

    def lots_bulk_upload_start(c):
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})
        _ask(
            c.message.chat.id, c.from_user.id, States.BULK_LOTS_JSON,
            "📤 <b>Загрузка лотов</b>\n\n"
            "Отправьте файл <code>lots_bulk_*.json</code> (полученный через "
            "«Массовая выгрузка лотов»).\n\n"
            "Формат файла:\n"
            "<pre>[\n"
            "  {\n"
            '    "lot_id": "12345",\n'
            '    "tag": "default",\n'
            '    "hours_per_unit": 1.0,\n'
            '    "note": "...",\n'
            '    "extend_lot_id": null,\n'
            '    "extend_options": [],\n'
            '    "subcategory_id": null\n'
            "  },\n"
            "  ...\n"
            "]</pre>\n\n"
            "⚠️ Лоты с ID, которые уже есть в базе, будут пропущены "
            "(перезаписи существующих не будет).",
            _back_kb(CBT.LOTS)
        )

    def _h_lots_bulk_upload(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.BULK_LOTS_JSON):
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        content = None
        if m.document:
            try:
                fi = bot.get_file(m.document.file_id)
                raw = bot.download_file(fi.file_path)
                content = raw.decode("utf-8")
            except Exception as e:
                send(m.chat.id, f"❌ Ошибка чтения файла: {_safe_err(e)}", _back_kb(CBT.LOTS))
                return
        elif m.text:
            content = m.text.strip()

        if not content:
            send(m.chat.id, "❌ Отправьте файл lots_bulk.json или JSON текст", _back_kb(CBT.LOTS))
            return

        try:
            data = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _back_kb(CBT.LOTS))
            return

        if not isinstance(data, list):
            send(m.chat.id, "❌ Ожидается список (массив) лотов", _back_kb(CBT.LOTS))
            return
        if not data:
            send(m.chat.id, "❌ Файл пустой (нет лотов)", _back_kb(CBT.LOTS))
            return

        errors = []
        valid = []
        for i, item in enumerate(data):
            if not isinstance(item, dict):
                errors.append(f"[{i+1}] не словарь")
                continue
            lot_id = str(item.get("lot_id") or "").strip()
            tag = str(item.get("tag") or "").strip()
            if not lot_id:
                errors.append(f"[{i+1}] нет поля lot_id")
                continue
            if not tag:
                errors.append(f"[{i+1}] {lot_id}: нет поля tag")
                continue
            try:
                hours_per_unit = _hours_value(item.get("hours_per_unit", 1.0))
                lot_id = _offer_number(lot_id)
            except (TypeError, ValueError):
                errors.append(f"[{i+1}] неверный ID или срок")
                continue
            valid.append({
                "lot_id": lot_id,
                "tag": _ntag(tag),
                "note": item.get("note"),
                "hours_per_unit": hours_per_unit,
                "extend_lot_id": item.get("extend_lot_id"),
                "extend_options": item.get("extend_options") or [],
                "subcategory_id": item.get("subcategory_id"),
            })

        if not valid:
            err_lines = "\n".join(errors[:15])
            send(m.chat.id, f"❌ Нет валидных лотов.\n\nОшибки:\n{err_lines}", _back_kb(CBT.LOTS))
            return

        _temp_storage.setdefault(m.from_user.id, {})["lots_bulk_data"] = valid
        skip_existing = sum(1 for v in valid if SETTINGS.has_lot(v["lot_id"]))
        to_add = len(valid) - skip_existing

        warn_text = ""
        if errors:
            warn_text = f"\n⚠️ Пропущено с ошибками: {len(errors)}"
        if skip_existing:
            warn_text += f"\n⚠️ Уже существуют (будут пропущены): {skip_existing}"

        kb = K(row_width=2)
        kb.add(B("✅ Добавить", None, f"{CBT.LOTS_BULK_CONFIRM}:yes"),
               B("❌ Отмена", None, CBT.LOTS))
        send(m.chat.id,
             f"📦 <b>Подтверждение загрузки лотов</b>\n\n"
             f"∟ Всего в файле: <b>{len(data)}</b>\n"
             f"∟ Будет добавлено: <b>{to_add}</b>{warn_text}\n\n"
             f"Продолжить?",
             kb)

    def lots_bulk_confirm(c):
        action = _p(c)
        answer(c)
        if action != "yes":
            open_lots(c)
            return
        data = _temp_storage.get(c.from_user.id, {}).pop("lots_bulk_data", [])
        if not data:
            return answer(c, "❌ Данные утеряны", True)

        added = []
        skipped = []
        for item in data:
            lid = item["lot_id"]
            if SETTINGS.has_lot(lid):
                skipped.append(lid)
                continue
            try:
                SETTINGS.set_lot(lid, item["tag"], extend_lot_id=item["extend_lot_id"],
                                 note=item["note"], subcategory_id=item["subcategory_id"],
                                 hours_per_unit=item["hours_per_unit"], options=item["extend_options"],
                                 create_only=True)
            except (TypeError, ValueError, KeyError) as exc:
                skipped.append(lid)
                logger.warning("[ASRplus] Пропущен лот #%s: %s", lid, exc)
                continue
            added.append(lid)

        _invalidate_lots_cache()

        edit(c.message,
             f"✅ <b>Загрузка завершена</b>\n\n"
             f"∟ Добавлено: <b>{len(added)}</b>\n"
             f"∟ Пропущено (повтор или ошибка привязки): <b>{len(skipped)}</b>",
             _back_kb(CBT.LOTS))

        if added and cardinal_ref:
            def _write_ids(lids=list(added)):
                ok_count = 0
                for lid in lids:
                    try:
                        ok, _mtag, _msg = _auto_write_match_tag(cardinal_ref, str(lid))
                        if ok:
                            ok_count += 1
                    except Exception as e:
                        logger.debug(f"[ASRplus] Автозапись ID лота {lid}: {e}")
                    time.sleep(1)
                if tg_logs:
                    tg_logs.error(
                        f"📦 Массовая загрузка лотов: служебный ID дописан в описание "
                        f"{ok_count}/{len(lids)} лотов. Остальным — вручную кнопкой «Сверить метки»."
                    )
            threading.Thread(target=_write_ids, daemon=True).start()

    def lot_rename(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["rename_lot_old"] = lid
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.LOT_RENAME,
             f"🔢 Текущий ID: <code>{lid}</code>\n\nВведите <b>новый ID лота</b>:",
             _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def _h_lot_rename(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        old_id = _temp_storage.get(m.from_user.id, {}).get("rename_lot_old")
        if not old_id:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        new_id = _extract_lot_id(raw)
        if not new_id:
            send(m.chat.id, "❌ Не удалось распознать ID лота.", _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))
            return
        if SETTINGS.has_lot(new_id):
            send(m.chat.id, f"❌ Лот <code>{new_id}</code> уже существует", _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))
            return
        ok = SETTINGS.rename_lot(old_id, new_id)
        if ok:
            _invalidate_lots_cache()
            synced, _, detail = _sync_markers(cardinal_ref, new_id)
            if synced:
                old_code = SETTINGS.get_lot(new_id).match_tag
                threading.Thread(target=_unlink_extend_lot, args=(cardinal_ref, old_id, old_code),
                                 kwargs={"disable": False}, daemon=True).start()
            if not synced:
                return send(m.chat.id, f"ID изменён. {_esc(detail, 300)}", _back_kb(f"{CBT.LOT_DETAIL}:{new_id}"))
            send(m.chat.id, f"✅ ID изменён: <code>{old_id}</code> → <code>{new_id}</code>",
                 _back_kb(f"{CBT.LOT_DETAIL}:{new_id}"))
        else:
            send(m.chat.id, "❌ Не удалось", _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))

    def lot_note(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["note_lot_id"] = lid
        answer(c)
        cur_note = lc.note or "(не задана)"
        _ask(c.message.chat.id, c.from_user.id, States.LOT_NOTE,
             f"📝 <b>Заметка для лота #{lid}</b>\n\n"
             f"Текущая: <code>{cur_note}</code>\n\n"
             f"Введите новую заметку (или <code>0</code> чтобы убрать).\n"
             f"<i>Заметка только для вашего удобства — не влияет на работу плагина.</i>",
             _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def _h_lot_note(m):
        uid = m.from_user.id
        lid = (_temp_storage.get(uid) or {}).get("note_lot_id")
        _cleanup_dialog(m.chat.id, uid, m.message_id)
        if not lid:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        val = (m.text or "").strip()
        note = None if val in ("0", "", "убрать", "нет") else val
        SETTINGS.set_lot_note(lid, note or "")
        if note:
            send(m.chat.id, f"✅ Заметка для лота <code>{lid}</code> сохранена: <code>{note}</code>",
                 _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))
        else:
            send(m.chat.id, f"✅ Заметка для лота <code>{lid}</code> удалена",
                 _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def lot_extend_lot_menu(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        answer(c)
        return _open_extopt_list(c, lid)

    def _open_extopt_list(c, lid):
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "Лот не найден", True)
        options = _effective_extend_options(lc)
        kb = K(row_width=1)
        lines = [f"<b>Продления · #{lid}</b>", f"Основная метка  <code>{_marker_text(lc.match_tag)}</code>", ""]
        if not options:
            lines.append("Пока нет вариантов продления.")
        for opt in options:
            ext = str(opt["lot_id"])
            hours = _fmt_hours(opt["hours"])
            code = _marker_text(opt.get("write_tag"))
            with _extend_lot_timers_lock:
                waiting = "  ⏱" if ext in _extend_lot_timers else ""
            lines.append(f"<b>{hours} ч</b>  ·  <code>{code}</code>  ·  #{ext}{waiting}")
            route = (f"{CBT.LOT_EXTEND_LOT_DEL}:{lid}:{ext}" if opt.get("legacy")
                     else f"{CBT.LOT_EXTOPT_DEL}:{lid}:{ext}")
            kb.add(B(f"Отвязать {hours} ч · #{ext}", None, route))
        lines.extend(["", "Одна покупка добавляет выбранное время за каждую единицу.",
                      "При команде <code>!продлить</code> ссылка открывается на 5 минут.",
                      "Чтобы изменить часы варианта, добавьте его ID повторно. Метка сохранится."])
        kb.add(B("＋ Добавить или изменить", None, f"{CBT.LOT_EXTOPT_ADD}:{lid}"))
        kb.add(B("↻ Сверить метки", None, f"{CBT.LOT_AUTO_TAG}:{lid}"))
        kb.add(B("‹ К лоту", None, f"{CBT.LOT_DETAIL}:{lid}"))
        edit(c.message, "\n".join(lines), kb)

    def lot_extopt_add(c):
        lid = _p(c)
        if not SETTINGS.has_lot(lid):
            return answer(c, "Лот не найден", True)
        uid = c.from_user.id
        _temp_storage.setdefault(uid, {})["extopt_main_id"] = lid
        _temp_storage[uid].pop("extopt_ext_id", None)
        answer(c)
        _ask(c.message.chat.id, uid, States.EXTOPT_LOT_ID,
             f"<b>Продление для лота #{lid}</b>\n\nПришлите ID или ссылку на отдельный лот FunPay. "
             "Часы можно дописать через пробел.\n\n<code>12345678 3</code> — продление на 3 часа.\n"
             "<code>12345678 1,5</code> — на 90 минут.",
             _back_kb(f"{CBT.LOT_EXTEND_LOT}:{lid}"))

    def _h_extopt_lot_id(m):
        uid = m.from_user.id
        temp = _temp_storage.setdefault(uid, {})
        lid = temp.get("extopt_main_id")
        _cleanup_dialog(m.chat.id, uid, m.message_id)
        if not lid or not SETTINGS.has_lot(lid):
            return send(m.chat.id, "Лот не найден.", _back_kb(CBT.LOTS))
        parts = (m.text or "").strip().split(maxsplit=1)
        ext = _extract_lot_id(parts[0]) if parts else None
        back = _back_kb(f"{CBT.LOT_EXTEND_LOT}:{lid}")
        try:
            if not ext:
                raise ValueError("Пришлите ID лота или ссылку FunPay.")
            SETTINGS._check_extension(lid, ext)
        except ValueError as exc:
            return _ask(m.chat.id, uid, States.EXTOPT_LOT_ID, _esc(exc, 180), back)
        temp["extopt_ext_id"] = ext
        if len(parts) == 2:
            return _save_extopt(m, parts[1])
        _ask(m.chat.id, uid, States.EXTOPT_HOURS,
             f"Сколько часов добавит одна покупка лота <code>#{ext}</code>?\nНапример, <code>1,5</code> или <code>6</code>.", back)

    def _h_extopt_hours(m):
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        return _save_extopt(m, m.text or "")

    def _save_extopt(m, raw):
        uid = m.from_user.id
        temp = _temp_storage.get(uid, {})
        lid, ext = temp.get("extopt_main_id"), temp.get("extopt_ext_id")
        if not lid or not ext or not SETTINGS.has_lot(lid):
            return send(m.chat.id, "Откройте лот заново.", _back_kb(CBT.LOTS))
        back = _back_kb(f"{CBT.LOT_EXTEND_LOT}:{lid}")
        try:
            hours = _hours_value(raw)
            SETTINGS.add_lot_extend_option(lid, ext, hours)
        except ValueError as exc:
            return _ask(m.chat.id, uid, States.EXTOPT_HOURS,
                        f"{_esc(exc, 180)}\nВведите срок ещё раз или вернитесь к вариантам.", back)
        temp.pop("extopt_ext_id", None)
        temp.pop("extopt_main_id", None)
        _invalidate_lots_cache()
        code = _marker_text(_tag_links(lid, SETTINGS.get_lot(lid)).get(ext))
        progress = send(m.chat.id, f"Сохраняю <code>{code}</code> на FunPay…")
        def writer():
            try:
                ok, _, detail = _sync_markers(cardinal_ref, lid, only=ext)
                if ext not in _tag_links(lid, SETTINGS.get_lot(lid)):
                    return edit(progress, "Привязка уже удалена.", back)
                result = (f"✅ <b>Продление на {_fmt_hours(hours)} ч</b>\nЛот #{ext} · <code>{code}</code>"
                          if ok else f"⚠️ Вариант сохранён в ASR+. {_esc(detail, 280)}\n"
                          "Проверьте описание и нажмите «Сверить метки».")
                edit(progress, result, back)
            except Exception as exc:
                edit(progress, f"Не удалось записать метку. {_esc(_safe_err(exc), 160)}", back)
        threading.Thread(target=writer, daemon=True).start()

    def _detach(c, legacy):
        parts = c.data.split(":")
        lid = parts[1]
        with _data_lock:
            lc = SETTINGS.get_lot(lid)
            if not lc:
                return answer(c, "Лот не найден", True)
            ext = parts[2] if len(parts) > 2 else lc.extend_lot_id
            previous = _tag_links(lid, lc)
            if not ext or ext == lid or ext not in previous or (legacy and ext != lc.extend_lot_id):
                return answer(c, "Привязка уже изменилась. Откройте лот заново.", True)
            if legacy:
                SETTINGS.set_lot(lid, lc.tag, extend_lot_id=None)
            else:
                SETTINGS.remove_lot_extend_option(lid, ext)
        _invalidate_lots_cache()
        threading.Thread(target=_unlink_extend_lot, args=(cardinal_ref, ext, previous[ext]), daemon=True).start()
        answer(c, f"Лот #{ext} отвязан.")
        _open_extopt_list(c, lid)

    def lot_extopt_del(c):
        _detach(c, False)

    def lot_extend_lot_del(c):
        _detach(c, True)

    def lot_del_confirm(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        text = (f"⚠️ <b>Удалить лот?</b>\n\n∟ ID: <code>{lid}</code>\n∟ Тег: <code>{lc.tag}</code>\n\n❗ Необратимо!")
        kb = K(row_width=2)
        kb.add(B("✅ Да", None, f"{CBT.LOT_DEL_YES}:{lid}"), B("❌ Нет", None, f"{CBT.LOT_DEL_NO}:{lid}"))
        edit(c.message, text, kb)

    def lot_del_yes(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        name = f"#{lid} ({lc.tag})" if lc else f"#{lid}"
        SETTINGS.del_lot(lid)
        threading.Thread(target=_unlink_group, args=(cardinal_ref, lid, lc), daemon=True).start()
        _invalidate_lots_cache()
        answer(c, f"✅ Лот {name} удалён")
        open_lots(c)

    def lot_del_no(c):
        lid = _p(c)
        answer(c, "❌ Отменено")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lot_edit(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["edit_lot_id"] = lid
        _temp_storage[c.from_user.id]["edit_lot_tag"] = lc.tag
        tags = AccountRepo.all_tags()
        if not tags:
            return answer(c, "❌ Нет аккаунтов!", True)
        kb = K(row_width=2)
        for tag in tags:
            prefix = "✅ " if tag == lc.tag else ""
            kb.add(B(f"{prefix}{tag}", None, f"{CBT.LOT_EDIT_TAG}:{lid}:{tag}"))
        kb.add(B("⬅️ Назад", None, f"{CBT.LOT_DETAIL}:{lid}"))
        edit(c.message, f"✏️ <b>Изменить лот #{lid}</b>\n\nТекущий тег: <code>{lc.tag}</code>\n\nВыберите новый тег:", kb)

    def lot_edit_tag(c):
        parts = c.data.split(":")
        lid = parts[1]
        new_tag = _ntag(parts[2])
        SETTINGS.set_lot(lid, new_tag)
        _invalidate_lots_cache()
        answer(c, f"✅ Тег изменён на {new_tag}")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def _refresh_tags(c, upgrade):
        lid = _p(c)
        if not SETTINGS.has_lot(lid):
            return answer(c, "Лот уже удалён.", True)
        answer(c, "Обновляю метки…" if upgrade else "Сверяю метки…")
        def worker():
            try:
                if upgrade:
                    problems = _upgrade_markers(cardinal_ref, lid)
                else:
                    ok, _, detail = _sync_markers(cardinal_ref, lid)
                    problems = [] if ok else [detail]
                if problems:
                    send(c.message.chat.id, "⚠️ Проверьте метки\n" + _esc("\n".join(problems), 700),
                         _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))
                c.data = f"{CBT.LOT_DETAIL}:{lid}"
                open_lot_detail(c)
            except Exception as exc:
                send(c.message.chat.id, f"Не удалось обновить метки. {_esc(_safe_err(exc), 250)}",
                     _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))
        threading.Thread(target=worker, daemon=True).start()

    def lot_auto_tag(c):
        _refresh_tags(c, False)

    def lot_upgrade(c):
        _refresh_tags(c, True)

    def lot_toggle_fp(c):
        parts = c.data.split(":")
        lid = parts[1]
        action = parts[2] if len(parts) > 2 else "toggle"
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        try:
            with _offer_lock(lid):
                lf = cardinal_ref.account.get_lot_fields(int(lid))
                if _has_rent(_descriptions(lf).values()):
                    return answer(c, "Лот с меткой Rent оставлен без изменений.", True)
                lf.active = not lf.active if action == "toggle" else bool(int(action))
                cardinal_ref.account.save_lot(lf)
            _invalidate_lots_cache()
            state = "🟢 включён" if lf.active else "🔴 выключен"
            answer(c, f"✅ Лот #{lid} {state}")
        except Exception as e:
            answer(c, f"❌ Ошибка: {_safe_err(e)}", True)
            return
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lots_disable_all(c):
        answer(c)
        edit(c.message, "⏳ Выключаю лоты...", _back_kb(CBT.LOTS))
        chat_id = c.message.chat.id
        def _do():
            tags = list({_ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default")).tag) for lid in SETTINGS.lots})
            total = []
            for tag in tags:
                total.extend(_toggle_fp_lots_for_tag(cardinal_ref, tag, False))
            if total and tg_logs:
                tg_logs.lots_auto_disabled("all", total)
            send(chat_id, f"🔴 Выключено лотов: {len(total)}" if total else "ℹ️ Нечего выключать")
        threading.Thread(target=_do, daemon=True).start()

    def lots_enable_all(c):
        answer(c)
        edit(c.message, "⏳ Включаю лоты...", _back_kb(CBT.LOTS))
        chat_id = c.message.chat.id
        def _do():
            tags = list({_ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default")).tag) for lid in SETTINGS.lots})
            total = []
            for tag in tags:
                total.extend(_toggle_fp_lots_for_tag(cardinal_ref, tag, True))
            if total and tg_logs:
                tg_logs.lots_auto_enabled("all", total)
            send(chat_id, f"🟢 Включено лотов: {len(total)}" if total else "ℹ️ Нечего включать")
        threading.Thread(target=_do, daemon=True).start()

    def lot_add(c):
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.LOT_ID,
             "Введите <b>ID лота</b> или ссылку на лот:", _back_kb(CBT.LOTS))

    def _h_lot_id(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        lot_id = _extract_lot_id(raw)
        if not lot_id:
            send(m.chat.id, "❌ Не удалось распознать ID.", _back_kb(CBT.LOTS))
            return
        if SETTINGS.has_lot(lot_id) or SETTINGS.find_main_lot_by_configured_extend_id(lot_id):
            send(m.chat.id, f"❌ Лот <code>{lot_id}</code> уже добавлен", _back_kb(CBT.LOTS))
            return
        tags = AccountRepo.all_tags()
        if not tags:
            send(m.chat.id, "❌ Сначала добавьте аккаунты!", _main_kb())
            return
        _temp_storage.setdefault(m.from_user.id, {})["lot_id"] = lot_id
        kb = K()
        for tag in tags:
            kb.add(B(tag, None, f"{CBT.LOT_TAG}:{tag}"))
        kb.add(B("⬅️ Назад", None, CBT.LOTS))
        send(m.chat.id, "Выберите <b>тег</b> для лота:", kb)

    def _finalize_lot_add(chat_id, lid, tag, sub_id, hours_per_unit=1.0, edit_msg=None):
        try:
            SETTINGS.set_lot(str(lid), tag, subcategory_id=sub_id, hours_per_unit=hours_per_unit, create_only=True)
        except (ValueError, TypeError) as exc:
            return send(chat_id, _esc(exc, 160), _back_kb(CBT.LOTS))
        _invalidate_lots_cache()
        ok, mtag, msg = _auto_write_match_tag(cardinal_ref, str(lid))
        if ok:
            id_line = f"\n🆔 Метка: <code>{_marker_text(mtag)}</code> (автоматически добавлен в описание)"
        else:
            id_line = (
                f"\n⚠️ Не удалось автоматически дописать ID в описание лота ({msg}). "
                f"Откройте лот и нажмите «Сверить метки» вручную."
            )
        hours_line = f"\n⏱ 1 шт = <code>{_fmt_hours(hours_per_unit)}ч</code>"
        text = f"✅ Лот {lid} привязан к тегу <code>{tag}</code>{hours_line}{id_line}"
        if edit_msg is not None:
            edit(edit_msg, text, _back_kb(CBT.LOTS))
        else:
            send(chat_id, text, _back_kb(CBT.LOTS))

    def lot_tag(c):
        tag = _ntag(_p(c))
        uid = c.from_user.id
        lid = _temp_storage.get(uid, {}).get("lot_id")
        if not lid:
            return answer(c, "❌ Данные утеряны", True)
        sub_id = None
        try:
            fp_lots = _get_cached_lots(cardinal_ref)
            fp_lot = next((l for l in fp_lots if str(l.id) == str(lid)), None)
            if fp_lot:
                sub = getattr(fp_lot, "subcategory", None)
                sub_id = getattr(sub, "id", None) if sub else None
        except Exception:
            pass
        _temp_storage[uid]["add_lot_tag"] = tag
        _temp_storage[uid]["add_lot_sub_id"] = sub_id
        answer(c)
        _ask(c.message.chat.id, uid, States.LOT_HOURS_PER_UNIT_ADD,
             f"📌 Лот <code>{lid}</code> привязан к тегу <code>{tag}</code>.\n\n"
             f"⏱ Укажите, <b>сколько часов аренды даёт 1 купленная штука</b> "
             f"этого лота (например: 1 — если 1 шт = 1 час, или 12 — если "
             f"1 шт = 12 часов).\n"
             f"<i>Если купят несколько штук, время умножится (12ч × 2шт = 24ч). "
             f"Значение можно изменить позже в настройках лота.</i>",
             _back_kb(CBT.LOTS))

    def _h_lot_hours_per_unit_add(m):
        uid = m.from_user.id
        d = _temp_storage.get(uid, {})
        lid = d.get("lot_id")
        tag = d.get("add_lot_tag")
        sub_id = d.get("add_lot_sub_id")
        _cleanup_dialog(m.chat.id, uid, m.message_id)
        if not lid or not tag:
            send(m.chat.id, "❌ Данные утеряны", _back_kb(CBT.LOTS))
            return
        raw = (m.text or "").strip().replace(",", ".")
        try:
            hours = float(raw)
            if hours <= 0:
                raise ValueError
        except (ValueError, TypeError):
            send(m.chat.id, "❌ Введите положительное число часов (например: 1 или 12)",
                 _back_kb(CBT.LOTS))
            return
        _finalize_lot_add(m.chat.id, lid, tag, sub_id, hours_per_unit=hours)

    def lot_hours_per_unit(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["hpu_lot_id"] = lid
        answer(c)
        cur = _fmt_hours(lc.hours_per_unit)
        _ask(c.message.chat.id, c.from_user.id, States.LOT_HOURS_PER_UNIT,
             f"⏱ <b>Часов за 1 шт для лота #{lid}</b>\n\n"
             f"Текущее: <code>{cur}ч</code> за 1 шт\n\n"
             f"Введите новое значение (например: 1, 12 или 12.5):",
             _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def _h_lot_hours_per_unit(m):
        uid = m.from_user.id
        lid = (_temp_storage.get(uid) or {}).get("hpu_lot_id")
        _cleanup_dialog(m.chat.id, uid, m.message_id)
        if not lid:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())
            return
        raw = (m.text or "").strip().replace(",", ".")
        try:
            hours = float(raw)
            if hours <= 0:
                raise ValueError
        except (ValueError, TypeError):
            send(m.chat.id, "❌ Введите положительное число часов (например: 1 или 12)",
                 _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))
            return
        try:
            SETTINGS.set_lot_hours_per_unit(lid, hours)
        except ValueError as exc:
            return send(m.chat.id, _esc(exc, 160), _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))
        _invalidate_lots_cache()
        send(m.chat.id, f"✅ Для лота <code>{lid}</code> установлено: 1 шт = <code>{_fmt_hours(hours)}ч</code>",
             _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def open_reviews(c):
        rules = SETTINGS.get_review_rules()
        kb = K(row_width=1)
        for r in rules:
            bl = f"{int(r.bonus_hours)}ч" if r.bonus_hours == int(r.bonus_hours) else f"{r.bonus_hours}ч"
            kb.add(B(f"🎁 {r.rent_hours}ч → +{bl} ❌", None, f"{CBT.REV_DEL}:{r.rent_hours}"))
        kb.add(B("➕ Добавить", None, CBT.REV_ADD))
        kb.add(B("⬅️ Назад", None, CBT.FUNCTIONS))
        txt = "<b>⭐️ Бонусы за отзывы</b>\n\n"
        if rules:
            txt += "".join(f"∟ от <code>{r.rent_hours}ч</code> → <code>+{r.bonus_hours}ч</code>\n" for r in rules)
            txt += "\nНажмите для удаления."
        else:
            txt += "Правил нет."
        edit(c.message, txt, kb)

    def rev_add(c):
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})
        _ask(c.message.chat.id, c.from_user.id, States.REV_HRS_CUSTOM,
             "⭐️ <b>Добавить бонус за отзыв</b>\n\n"
             "Введите <b>минимальное количество часов аренды</b> для получения бонуса:\n"
             "<i>Например: 5 или 10.5</i>",
             _back_kb(CBT.REVS))

    def _h_rev_hrs_custom(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        try:
            h = float(raw)
            if h <= 0:
                raise ValueError
        except (ValueError, TypeError):
            send(m.chat.id, "❌ Введите положительное число часов", _back_kb(CBT.REVS))
            return
        _temp_storage.setdefault(m.from_user.id, {})["rev_rh"] = h
        _ask(m.chat.id, m.from_user.id, States.REV_BON_CUSTOM,
             f"⭐️ Мин. часов аренды: <code>{h}</code>\n\n"
             "Теперь введите <b>количество бонусных часов</b>:\n"
             "<i>Например: 2 или 1.5</i>",
             _back_kb(CBT.REVS))

    def _h_rev_bon_custom(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        rh = _temp_storage.get(m.from_user.id, {}).get("rev_rh")
        if rh is None:
            send(m.chat.id, "❌ Данные утеряны", _back_kb(CBT.REVS))
            return
        try:
            bh = float(raw)
            if bh <= 0:
                raise ValueError
        except (ValueError, TypeError):
            send(m.chat.id, "❌ Введите положительное число часов", _back_kb(CBT.REVS))
            return
        SETTINGS.add_review_rule(int(rh) if rh == int(rh) else rh, bh)
        send(m.chat.id,
             f"✅ Добавлено правило: от <code>{rh}ч</code> аренды → бонус <code>+{bh}ч</code>",
             _back_kb(CBT.REVS))

    def rev_hours(c):
        h = _pid(c)
        _temp_storage.setdefault(c.from_user.id, {})["rev_rh"] = h
        kb = K(row_width=3)
        for bh in [1,2,3,6,12,24]:
            kb.add(B(f"{bh}ч", None, f"{CBT.REV_BON}:{bh}"))
        kb.add(B("⬅️", None, CBT.REVS))
        edit(c.message, f"Аренда от: <code>{h}ч</code>\n\n<b>Бонус (часов)</b>:", kb)

    def rev_bonus(c):
        bh = _pid(c)
        rh = _temp_storage.get(c.from_user.id, {}).get("rev_rh", 3)
        SETTINGS.add_review_rule(rh, float(bh))
        answer(c, f"✅ {rh}ч → +{bh}ч")
        open_reviews(c)

    def rev_del(c):
        SETTINGS.del_review_rule(_pid(c))
        open_reviews(c)

    def open_notifs(c):
        kb = K(row_width=1)
        for attr, label in [("notification_order_completed", "Выдача"),
                            ("notification_error", "Ошибки"),
                            ("notification_refund", "Возвраты")]:
            kb.add(B(f"{_is_on(getattr(SETTINGS, attr))} {label}", None, f"{CBT.TOGGLE}:{attr}"))
        kb.add(B("⬅️ Назад", None, CBT.FUNCTIONS))
        edit(c.message, "<b>🔔 Уведомления</b>", kb)

    def open_msgs(c):
        kb = K(row_width=2)
        row_buf = []
        for key, desc in MessagesConfig.DESCRIPTIONS.items():
            btn = B(desc, None, f"{CBT.MSG_EDIT}:{key}")
            if len(desc) > 18:
                if row_buf:
                    kb.row(*row_buf)
                    row_buf = []
                kb.row(btn)
            else:
                row_buf.append(btn)
                if len(row_buf) == 2:
                    kb.row(*row_buf)
                    row_buf = []
        if row_buf:
            kb.row(*row_buf)
        kb.row(B("⬅️ Назад", None, CBT.FUNCTIONS))
        edit(c.message, "<b>💬 Тексты сообщений</b>", kb)

    def msg_edit(c):
        key = _p(c)
        _temp_storage.setdefault(c.from_user.id, {})["edit_key"] = key
        answer(c)
        cur = getattr(SETTINGS.messages, key, "")
        desc = MessagesConfig.DESCRIPTIONS.get(key, "")
        txt = (f"<b>{desc}</b>\n\nТекущий:\n<code>{_esc(cur, 1200)}</code>\n\n"
               f"Переменные: $login $password $hours $code $end_time $remaining $id $link $stock_list $commands_list $accounts_list\n\nВведите новый текст:")
        kb = K().add(B("♻️ Сбросить по умолчанию", None, f"{CBT.MSG_RESET}:{key}"))
        kb.add(B("⬅️ Назад", None, CBT.MSGS))
        _ask(c.message.chat.id, c.from_user.id, States.MSG_EDIT, txt, kb)

    def msg_reset(c):
        key = _p(c)
        _defaults = MessagesConfig()
        if not hasattr(_defaults, key):
            return answer(c, "❌ Неизвестное сообщение", True)
        default_val = getattr(_defaults, key)
        SETTINGS.set_message(key, default_val)
        tg.clear_state(c.message.chat.id, c.from_user.id, False)
        answer(c, "✅ Сброшено по умолчанию")
        desc = MessagesConfig.DESCRIPTIONS.get(key, "")
        edit(c.message, f"✅ <b>{desc}</b> возвращено к значению по умолчанию:\n\n<code>{_esc(default_val, 1200)}</code>",
             _back_kb(CBT.MSGS))

    def _h_msg_edit(m):
        key = _temp_storage.get(m.from_user.id, {}).get("edit_key")
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if key:
            SETTINGS.set_message(key, m.text.strip())
            send(m.chat.id, "✅ Сохранено!", _main_kb())
        else:
            send(m.chat.id, "❌ Данные утеряны", _main_kb())

    def open_stats(c):
        kb = K(row_width=1)
        kb.add(B("📈 Полная статистика", None, CBT.FULL_STATS))
        kb.row(B("📜 История", None, f"{CBT.HIST}:1"), B("🏷 Топ тегов", None, CBT.TOP_TAGS))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, _stats_text(), kb)

    def open_top_tags(c):
        answer(c)
        with _data_lock:
            orders_snapshot = list(ORDERS.values())
        finished = [o for o in orders_snapshot if o.status in (RentStatus.FINISHED, RentStatus.ACTIVE)]
        if not finished:
            return answer(c, "📭 Нет завершённых заказов для анализа", True)

        now_t = time.time()

        def _tag_block(name, from_ts):
            threshold = _fmt(datetime.fromtimestamp(from_ts, MOSCOW_TZ))
            arr = [o for o in finished if o.created_at >= threshold and o.status == RentStatus.FINISHED]
            if not arr:
                return f"— <b>{name}</b>\n  ∟ Нет данных\n"
            tag_stats: Dict[str, dict] = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
            for o in arr:
                tag = o.acc_tag or "default"
                tag_stats[tag]["cnt"] += 1
                tag_stats[tag]["hrs"] += o.hours
            top = sorted(tag_stats.items(), key=lambda x: x[1]["cnt"], reverse=True)[:10]
            lines = []
            for i, (tag, v) in enumerate(top, 1):
                medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(i, f"#{i}")
                lines.append(f"  {medal} <b>{_esc(tag, 16)}</b> — {v['cnt']} аренд | {v['hrs']:g}ч")
            return f"— <b>{name}</b>\n" + "\n".join(lines) + "\n"

        all_tags_stats: Dict[str, dict] = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
        for o in finished:
            if o.status == RentStatus.FINISHED:
                tag = o.acc_tag or "default"
                all_tags_stats[tag]["cnt"] += 1
                all_tags_stats[tag]["hrs"] += o.hours

        all_top = sorted(all_tags_stats.items(), key=lambda x: x[1]["cnt"], reverse=True)
        total_orders = sum(v["cnt"] for v in all_tags_stats.values())
        all_lines = []
        for i, (tag, v) in enumerate(all_top[:10], 1):
            medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(i, f"#{i}")
            pct = (v["cnt"] / total_orders * 100) if total_orders else 0
            all_lines.append(f"  {medal} <b>{_esc(tag, 16)}</b> — {v['cnt']} ({pct:g}%) | {v['hrs']:g}ч")

        txt = (
            f"🏷 <b>Самые продаваемые теги</b>\n"
            f"Всего завершённых: {total_orders}\n\n"
            f"— <b>За всё время</b>\n" + "\n".join(all_lines) + "\n\n"
            + _tag_block("24 часа", now_t - 86400) + "\n"
            + _tag_block("7 дней", now_t - 604800) + "\n"
            + _tag_block("30 дней", now_t - 2592000)
        )
        kb = K(row_width=1)
        kb.add(B("🔄 Обновить", None, CBT.TOP_TAGS), B("⬅️ Назад", None, CBT.STATS))
        edit(c.message, txt[:4000], kb)

    def _paginate(items, page, route):
        pages = max(1, (len(items) + PAGE_SIZE - 1) // PAGE_SIZE)
        page = min(max(0, page), pages - 1)
        nav = []
        if pages > 1:
            if page:
                nav.append(B("‹", None, f"{route}:{page-1}"))
            nav.append(B(f"{page+1}/{pages}", None, _CBT.EMPTY))
            if page + 1 < pages:
                nav.append(B("›", None, f"{route}:{page+1}"))
        return items[page * PAGE_SIZE:(page + 1) * PAGE_SIZE], nav

    def _account_page(route, page):
        status, title, back = {
            CBT.ACTIVE_RENTS: (RentStatus.ACTIVE, "Аренды", CBT.MAIN),
            CBT.PENDING_ORDERS: (RentStatus.ACTIVE, "Пока без кода", CBT.ACTIVE_RENTS),
            CBT.FREE_ACCS: (RentStatus.FREE, "Свободные", CBT.ACC_MENU),
            CBT.ERRORS: (RentStatus.ERROR, "Требуют проверки", CBT.ACC_MENU),
        }[route]
        with _data_lock:
            accounts = [a for a in ACCOUNTS if a.status == status]
            if route == CBT.PENDING_ORDERS:
                accounts = [a for a in accounts if not a.access_count and a.current_order
                            and not a.current_order.startswith("manual_")]
            if status == RentStatus.ACTIVE:
                accounts.sort(key=lambda a: a.rental_end or "")
            else:
                accounts.sort(key=lambda a: (a.tag, a.login))
            items, nav = _paginate(accounts, page, route)
            kb = K(row_width=1)
            for a in items:
                if status == RentStatus.ACTIVE:
                    remaining = _remaining_str(a.rental_end) if a.rental_end else "—"
                    label = f"{remaining} · {a.login} · {a.owner or '—'}"
                else:
                    label = f"{a.tag} · {a.login}"
                kb.add(B(label, None, f"{CBT.ACC_DETAIL}:{a.id}"))
        if nav:
            kb.row(*nav)
        if route == CBT.ACTIVE_RENTS:
            kb.row(B("Без запроса кода", None, CBT.PENDING_ORDERS), B("История", None, f"{CBT.HIST}:1"))
        kb.row(B("‹ Назад", None, back), B("↻ Обновить", None, f"{route}:{page}"))
        text = f"<b>{title} · {len(accounts)}</b>"
        if not accounts:
            text += "\n\nСписок пуст."
        elif status == RentStatus.ACTIVE:
            text += "\n\nОсталось · аккаунт · покупатель"
        else:
            text += "\n\nТег · аккаунт"
        return text, kb

    def open_account_page(c):
        route, _, page = c.data.partition(":")
        edit(c.message, *_account_page(route, int(page) if page.isdecimal() else 0))

    def open_full_stats(c):
        now_t = time.time()
        finished = [o for o in ORDERS.values() if o.status == RentStatus.FINISHED]
        def make_block(name, from_ts):
            threshold = _fmt(datetime.fromtimestamp(from_ts, MOSCOW_TZ))
            arr = [o for o in finished if o.created_at >= threshold]
            buyers = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
            accs = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
            for o in arr:
                buyers[o.buyer]["cnt"] += 1
                buyers[o.buyer]["hrs"] += o.hours
                label = o.acc_login or f"#{o.acc_id}"
                accs[label]["cnt"] += 1
                accs[label]["hrs"] += o.hours
            def fmt_top(dct):
                top = sorted(dct.items(), key=lambda x: x[1]["hrs"], reverse=True)[:5]
                return "\n".join(f"  ∟ {_esc(k, 24)}: {v['cnt']} | {v['hrs']:g}ч" for k, v in top) or "  ∟ Нет данных"
            cnt = len(arr)
            hrs = sum(o.hours for o in arr)
            return (f"— <b>{name}</b>\nВсего: {cnt} аренд | {hrs:g} ч\n"
                    f"Покупатели:\n{fmt_top(buyers)}\nАккаунты:\n{fmt_top(accs)}\n")
        all_cnt = len(finished)
        all_hrs = sum(o.hours for o in finished)
        txt = f"📈 <b>Полная статистика</b>\n{all_cnt} аренд | {all_hrs:g} ч\n\n"
        txt += "\n".join([make_block("24 часа", now_t - 86400),
                          make_block("7 дней", now_t - 604800),
                          make_block("30 дней", now_t - 2592000)])
        edit(c.message, txt, _back_kb(CBT.STATS))

    def open_history(c):
        page = _pid(c)
        all_orders = sorted(
            [o for o in ORDERS.values() if o.status in (RentStatus.FINISHED, RentStatus.REFUND, RentStatus.ERROR, RentStatus.ACTIVE)],
            key=lambda x: x.created_at, reverse=True)
        total = len(all_orders)
        per = 10
        pages = max(1, (total + per - 1) // per)
        page = min(max(1, page), pages)
        sl = all_orders[(page - 1) * per:page * per]
        kb = K(row_width=1)
        for o in sl:
            icons = {"FINISHED": "✅", "REFUND": "💰", "ERROR": "❌", "ACTIVE": "👤"}
            icon = icons.get(o.status, "❓")
            ext = " 🔄" if o.is_extension else ""
            acc_name = o.acc_login or f"#{o.acc_id}"
            kb.add(B(f"{icon} {o.buyer} | {acc_name} | {o.hours}ч{ext}", None, f"{CBT.HIST_DETAIL}:{o.id}"))
        if pages > 1:
            nav = []
            if page > 1:
                nav.append(B("⬅️", None, f"{CBT.HIST}:{page - 1}"))
            nav.append(B(f"{page}/{pages}", None, _CBT.EMPTY))
            if page < pages:
                nav.append(B("➡️", None, f"{CBT.HIST}:{page + 1}"))
            kb.row(*nav)
        kb.row(B("🗑 Очистить историю", None, f"{CBT.HIST_CLEAR}:confirm"))
        kb.add(B("⬅️ Назад", None, CBT.STATS))
        edit(c.message, f"<b>📜 История ({total})</b>", kb)

    def history_clear_confirm(c):
        answer(c)
        finished_count = sum(1 for o in ORDERS.values()
                             if o.status in (RentStatus.FINISHED, RentStatus.REFUND, RentStatus.ERROR))
        kb = K(row_width=2)
        kb.add(B("✅ Да, очистить", None, f"{CBT.HIST_CLEAR_YES}:do"),
               B("❌ Отмена", None, f"{CBT.HIST}:1"))
        edit(c.message,
             f"⚠️ <b>Очистить историю?</b>\n\n"
             f"Будет удалено <b>{finished_count}</b> завершённых/отменённых заказов.\n"
             f"<i>Активные аренды не затрагиваются.</i>",
             kb)

    def history_clear_do(c):
        answer(c)
        with _data_lock:
            to_delete = [k for k, o in ORDERS.items()
                         if o.status in (RentStatus.FINISHED, RentStatus.REFUND, RentStatus.ERROR)]
            count = len(to_delete)
            for k in to_delete:
                del ORDERS[k]
            _save_orders()
        with _processed_lock:
            for k in to_delete:
                _processed_orders.pop(k, None)
        logger.info(f"[ASRplus] История очищена: удалено {count} записей")
        kb = K(row_width=1)
        kb.add(B("⬅️ Назад", None, f"{CBT.HIST}:1"))
        edit(c.message, f"✅ <b>История очищена</b>\n\nУдалено записей: <b>{count}</b>", kb)

    def open_history_detail(c):
        oid = _p(c)
        txt, _ = _order_detail_text(oid)
        edit(c.message, txt, _back_kb(f"{CBT.HIST}:1"))


    _callback = threading.local()

    def register(handler, condition):
        def dispatch(c):
            if _stop_event.is_set():
                return
            _callback.answered = None
            try:
                if getattr(c.message, "photo", None):
                    # Старые кнопки на баннере не должны выполнять действия.
                    send(c.message.chat.id, _main_text(), _main_kb())
                    return
                uid = c.from_user.id
                prompt = _temp_storage.get(uid, {}).get("bot_msg_id")
                leaving = c.data.partition(":")[0] in (CBT.MAIN, CBT.ACC_MENU, CBT.LOTS, CBT.FUNCTIONS)
                if prompt and (leaving or prompt == c.message.message_id):
                    tg.clear_state(c.message.chat.id, uid, False)
                    _temp_storage.pop(uid, None)
                return handler(c)
            finally:
                answer(c)
        dispatch.__name__ = handler.__name__
        tg.cbq_handler(dispatch, lambda c: not _stop_event.is_set() and condition(c))

    # Cardinal хранит обработчики Telegram до перезапуска, в том числе для открытых меню.
    def live(handler):
        def dispatch(*args, **kwargs):
            if not _stop_event.is_set():
                return handler(*args, **kwargs)
        dispatch.__name__ = handler.__name__
        return dispatch

    tg.msg_handler(live(open_main_cmd), commands=["asr", "asrplus"])
    register(open_main, lambda c: c.data in ("asr_files:all", "asr_files_yes", "asr_strst:confirm"))

    register(open_main, lambda c: c.data == CBT.MAIN or c.data.startswith(CBT.SP))
    register(open_about, lambda c: c.data == CBT.ABOUT or c.data == f"{CBT.ABOUT}:howto")
    register(open_config, lambda c: c.data == CBT.CONFIG)
    register(open_functions, lambda c: c.data == CBT.FUNCTIONS)
    register(open_pwd_backups, lambda c: c.data == CBT.PWD_BACKUPS)
    register(pwd_backup_download_all, lambda c: c.data == CBT.PWD_BACKUP_DL_ALL)
    register(open_blacklist, lambda c: c.data == CBT.BLACKLIST)
    register(blacklist_add_start, lambda c: c.data == CBT.BLACKLIST_ADD)
    register(open_acc_menu, lambda c: c.data == CBT.ACC_MENU)
    register(open_bulk_accs, lambda c: c.data == CBT.BULK_ACCS)
    register(bulk_upload_start, lambda c: c.data == CBT.BULK_UPLOAD)
    register(bulk_download, lambda c: c.data == CBT.BULK_DOWNLOAD)
    register(lots_bulk_download, lambda c: c.data == CBT.LOTS_BULK_DOWNLOAD)
    register(lots_bulk_upload_start, lambda c: c.data == CBT.LOTS_BULK_UPLOAD)
    register(lots_bulk_confirm, lambda c: c.data.split(":")[0] == CBT.LOTS_BULK_CONFIRM)
    register(confirm_1star_refund_prompt, lambda c: c.data == CBT.CONFIRM_1STAR_REFUND)
    register(open_acc_by_tag, lambda c: c.data == CBT.ACC_BY_TAG or c.data.startswith(f"{CBT.ACC_BY_TAG}:"))
    register(acc_search_start, lambda c: c.data == CBT.ACC_SEARCH)
    register(start_add, lambda c: c.data == CBT.ACC_ADD)
    register(open_lots, lambda c: c.data.partition(":")[0] == CBT.LOTS)
    register(lot_add, lambda c: c.data.split(":")[0] == CBT.LOT_ADD)
    register(lots_disable_all, lambda c: c.data == CBT.LOTS_DISABLE_ALL)
    register(lots_enable_all, lambda c: c.data == CBT.LOTS_ENABLE_ALL)
    register(open_reviews, lambda c: c.data == CBT.REVS)
    register(rev_add, lambda c: c.data == CBT.REV_ADD)
    register(open_notifs, lambda c: c.data == CBT.NOTIFS)
    register(open_msgs, lambda c: c.data == CBT.MSGS)
    register(open_stats, lambda c: c.data == CBT.STATS)
    register(open_full_stats, lambda c: c.data == CBT.FULL_STATS)
    register(open_top_tags, lambda c: c.data == CBT.TOP_TAGS)
    for route in (CBT.ACTIVE_RENTS, CBT.PENDING_ORDERS, CBT.FREE_ACCS, CBT.ERRORS):
        register(open_account_page, lambda c, r=route: c.data.partition(":")[0] == r)
    for pfx, handler in [
        (CBT.ACC_LIST, open_acc_list), (CBT.ACC_DETAIL, open_acc_detail),
        (CBT.ACC_CODE, acc_code), (CBT.ACC_STOP, acc_stop),
        (CBT.ACC_CHPWD, acc_chpwd), (CBT.ACC_EXTEND_DO, acc_extend_do),
        (CBT.ACC_RESET, acc_reset),
        (CBT.ACC_FREEZE, acc_freeze), (CBT.ACC_UNFREEZE, acc_unfreeze),
        (CBT.ACC_REPLACE, acc_replace),
        (CBT.ACC_MANUAL, acc_manual_start),
        (CBT.ACC_DEL_CONFIRM, acc_del_confirm), (CBT.ACC_DEL_YES, acc_del_yes),
        (CBT.ACC_DEL_NO, acc_del_no),
        (CBT.LOT_DETAIL, open_lot_detail), (CBT.LOT_EDIT, lot_edit),
        (CBT.LOT_EDIT_TAG, lot_edit_tag),
        (CBT.LOT_RENAME, lot_rename),
        (CBT.LOT_NOTE, lot_note),
        (CBT.LOT_HOURS_PER_UNIT, lot_hours_per_unit),
        (CBT.LOT_DEL_CONFIRM, lot_del_confirm), (CBT.LOT_DEL_YES, lot_del_yes),
        (CBT.LOT_DEL_NO, lot_del_no), (CBT.LOT_TOGGLE_FP, lot_toggle_fp),
        (CBT.LOT_TAG, lot_tag),
        (CBT.LOT_AUTO_TAG, lot_auto_tag), (CBT.LOT_UPGRADE, lot_upgrade),
        (CBT.REV_HRS, rev_hours), (CBT.REV_BON, rev_bonus),
        (CBT.REV_DEL, rev_del), (CBT.MSG_EDIT, msg_edit),
        (CBT.MSG_RESET, msg_reset),
        (CBT.TOGGLE, toggle_setting), (CBT.HIST, open_history),
        (CBT.HIST_DETAIL, open_history_detail),
        (CBT.HIST_CLEAR, history_clear_confirm), (CBT.HIST_CLEAR_YES, history_clear_do),
        (CBT.ACC_SET_PWD, acc_set_pwd), (CBT.ACC_EDIT_MAFILE, acc_edit_mafile),
        (CBT.BLACKLIST_DEL, blacklist_del),
        (CBT.ACC_SET_LIMIT, acc_set_limit_start),
        (CBT.BULK_CONFIRM, bulk_confirm),
        (CBT.LOT_EXTEND_LOT, lot_extend_lot_menu),
        (CBT.LOT_EXTEND_LOT_SET, lot_extopt_add),
        (CBT.LOT_EXTEND_LOT_DEL, lot_extend_lot_del),
        (CBT.LOT_EXTOPT_ADD, lot_extopt_add),
        (CBT.LOT_EXTOPT_DEL, lot_extopt_del),
        (CBT.PWD_BACKUP_ACC, open_pwd_backup_detail),
        (CBT.PWD_BACKUP_DL_ACC, pwd_backup_download_acc),
    ]:
        register(handler, lambda c, p=pfx: c.data.startswith(f"{p}:"))
    register(acc_extend_menu, lambda c: c.data.startswith(f"{CBT.ACC_EXTEND}:") and c.data.count(":") == 1)

    for state, handler in [
        (States.LOGIN, _h_login), (States.PASS, _h_pass),
        (States.TAG, _h_tag), (States.MAN_BUYER, _h_manual_buyer),
        (States.MAN_HOURS, _h_manual_hours),
        (States.LOT_ID, _h_lot_id), (States.MSG_EDIT, _h_msg_edit),
        (States.SET_PWD, _h_set_pwd), (States.LOT_RENAME, _h_lot_rename),
        (States.LOT_NOTE, _h_lot_note),
        (States.LOT_HOURS_PER_UNIT, _h_lot_hours_per_unit),
        (States.LOT_HOURS_PER_UNIT_ADD, _h_lot_hours_per_unit_add),
        (States.REV_HRS_CUSTOM, _h_rev_hrs_custom),
        (States.REV_BON_CUSTOM, _h_rev_bon_custom),

        (States.EXTOPT_LOT_ID, _h_extopt_lot_id),
        (States.EXTOPT_HOURS, _h_extopt_hours),
    ]:
        tg.msg_handler(live(handler), func=lambda m, s=state: tg.check_state(m.chat.id, m.from_user.id, s))
    tg.msg_handler(live(_h_mafile), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.MAFILE))
    tg.msg_handler(live(_h_mafile_edit), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.EDIT_MAFILE))
    tg.msg_handler(live(_h_acc_search), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.ACC_SEARCH))
    tg.msg_handler(live(_h_blacklist_add), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.BLACKLIST_ADD))
    tg.msg_handler(live(_h_set_limit), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.SET_LIMIT))
    tg.msg_handler(live(_h_bulk_mafile), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.BULK_MAFILE))
    tg.msg_handler(live(_h_lots_bulk_upload), func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.BULK_LOTS_JSON))
    try:
        tg.file_handler(States.MAFILE, live(_h_mafile))
        tg.file_handler(States.EDIT_MAFILE, live(_h_mafile_edit))
        tg.file_handler(States.BULK_MAFILE, live(_h_bulk_mafile))
        tg.file_handler(States.BULK_LOTS_JSON, live(_h_lots_bulk_upload))
    except Exception:
        pass
    tg.msg_handler(live(cmd_free), commands=['free'])
    tg.msg_handler(live(cmd_busy), commands=['busy'])
    card.add_telegram_commands(UUID, [
        ("asr", "меню ASR+", True),
        ("asrplus", "меню ASR+", True),
        ("free", "свободные аккаунты", True),
        ("busy", "занятые аккаунты", True),
    ])

def cleanup(card: Cardinal, callback=None, *args, **kwargs):
    """Cardinal вызывает обработчик с (cardinal, callback) либо с одним аргументом.

    Все подтверждённые изменения сохраняются при записи. Не перезаписываем данные
    снимком из памяти при удалении и не трогаем файлы, ключ и привязки на FunPay.
    """
    _stop_event.set()
    _temp_storage.clear()
    with _extend_choice_lock:
        _extend_choice_pending.clear()
    with _extend_account_choice_lock:
        _extend_account_choice_pending.clear()
    with _extend_lot_timers_lock:
        for timer in _extend_lot_timers.values():
            timer.cancel()
        _extend_lot_timers.clear()

BIND_TO_PRE_INIT = [init]
BIND_TO_POST_INIT = [_restore_links]
BIND_TO_NEW_ORDER = [process_new_order]
BIND_TO_NEW_MESSAGE = [process_message]
BIND_TO_ORDER_STATUS_CHANGED = [process_order_status_changed]
# В старом Cardinal незнакомые подписки игнорируются. Выдача только через NEW_ORDER.
BIND_TO_ORDER_PARTIALLY_REFUNDED = [process_order_status_changed]
BIND_TO_ORDER_REOPENED = [process_order_status_changed]
BIND_TO_DELETE = cleanup
