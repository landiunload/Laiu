"""Paired duration estimates for the actual recordings, independent of ratings."""

import base64
from dataclasses import dataclass
import hashlib
import io
import wave


@dataclass(frozen=True)
class Timing:
    pcm: str
    file_ms: int
    # Spans at -40, -30 and -20 dB relative to the strongest window.
    spans: tuple[int, int, int]
    quiet_ms: tuple[int, int, int] = (0, 0, 0)


def measure(uri: str) -> Timing:
    """10 ms windows, no deletion of pauses between first and last active windows."""
    raw = base64.b64decode(uri.split(",", 1)[1], validate=True)
    with wave.open(io.BytesIO(raw)) as wav:
        rate, frames = wav.getframerate(), wav.getnframes()
        width, channels = wav.getsampwidth(), wav.getnchannels()
        pcm = wav.readframes(frames)
    stride = width * channels
    if rate < 100 or not frames or len(pcm) != frames * stride:
        raise ValueError("для замера нужен целый непустой WAV с частотой от 100 Гц")
    if pcm == pcm[:stride] * frames:
        raise ValueError("вместо переменного сигнала записана тишина или постоянный уровень")
    # Hash sample data and layout, independent of WAV metadata and the pace label.
    identity = hashlib.sha256(f"{width}/{channels}/".encode() + pcm).hexdigest()
    step = round(rate / 100)
    energy = []
    for start in range(0, frames, step):
        block = pcm[start * stride:(start + step) * stride]
        samples = (int.from_bytes(block[i:i + width], "little", signed=width != 1)
                   for i in range(0, len(block), width))
        offset = 128 if width == 1 else 0
        energy.append(sum((sample - offset) ** 2 for sample in samples) / (len(block) // width))
    peak = max(energy)

    def boundaries(divisor):
        threshold = peak / divisor
        active = (i for i, power in enumerate(energy) if power >= threshold)
        first = last = next(active)
        gap = 0
        for i in active:
            gap = max(gap, i - last - 1)
            last = i
        span = min(frames, (last + 1) * step) - first * step
        return round(1000 * span / rate), round(1000 * gap * step / rate)

    spans, quiet = zip(*(boundaries(d) for d in (10000, 1000, 100)), strict=True)
    return Timing(identity, round(1000 * frames / rate), spans, quiet)


def measure_sets(voices):
    seen = {}
    timings = {}
    for key, audio in voices.items():
        timings[key] = {}
        for phrase, uri in audio.items():
            try:
                clip = measure(uri)
            except ValueError as exc:
                raise ValueError(f"«{phrase}» — {exc}") from exc
            if clip.pcm in seen:
                raise ValueError(f"одна и та же запись для «{seen[clip.pcm]}» и «{phrase}». "
                                 "Проверьте дубли внутри набора и между темпами.")
            seen[clip.pcm] = phrase
            timings[key][phrase] = clip
    return timings


def timing_rows(trial, timings):
    yield "## Длительность реплик"
    yield ""
    yield ("В каждой колонке указаны полная длина файла и оценка от первого до последнего активного окна с внутренними паузами, в миллисекундах. "
           "Шаг около 10 мс. Порог равен −30 дБ относительно самого громкого окна этой записи. "
           "Фоновый шум и тихие звуки могут сместить границы.")
    yield ""
    scene = trial.get("study") in ("warm", "echo", "comfort", "locations", "desire", "water")
    if trial.get("study") == "desire":
        yield ("А — исходный вопрос, Б — вариант с паузой, ас или рамкой. "
               "Положительная разность означает, что вариант Б прозвучал быстрее.")
    elif trial.get("study") == "locations":
        yield ("А — полный ответ без отмеченной паузы. Б — краткий ответ, вариант с лэ или с паузой. "
               "Вопрос не входит в запись. Положительная разность означает, что вариант Б короче. "
               "Длительность сама по себе не подтверждает наличие паузы.")
    elif trial.get("study") == "water":
        yield ("А — полная сценка, Б — та же сценка с коротким ответом. "
               "Разность А минус Б включает вопрос и паузы. Положительное число означает, что сценка Б короче.")
    elif trial.get("study") in ("echo", "comfort"):
        yield ("А — полная сценка, Б — та же сценка с коротким ответом. "
               "Разность А минус Б включает и первую реплику, и обе паузы, если есть обращение. "
               "Положительное число означает, что сценка Б короче.")
    elif scene:
        yield ("Разность равна времени А минус время Б для всей сценки. Положительное число "
               "означает, что Б прозвучало быстрее. В просьбе об объятии меняется корень, "
               "поэтому эта пара не показывает выигрыш от сокращения.")
    else:
        yield ("Разность равна времени с мэли минус время с прозвищем. Положительное число означает, "
               "что прозвище прозвучало быстрее в этой паре.")
    yield ("Рядом показаны результаты при двух других порогах. Метка темпа задана при записи. "
           "По ней нельзя установить скорость, происхождение голоса или предпочтения слушателей.")
    labels = {"natural": "Обычный темп", "fast": "Быстрый темп", None: "Темп не указан"}
    for (digest, pace), clips in timings.items():
        yield ""
        yield f"### {labels[pace]} · `{digest}`"
        yield ""
        header = "А | Б | А, мс | Б, мс" if scene else "С мэли | С прозвищем | мэли, мс | -ун, мс"
        yield f"| {header} | Разность при −40 / −30 / −20 дБ, мс |"
        yield "| --- | --- | ---: | ---: | ---: |"
        for pair in trial["preference"]:
            a, b = pair["phrases"]
            if not scene and not a.startswith("мэли "):
                continue
            full, short = clips[a].spans, clips[b].spans
            differences = " / ".join(f"{x-y:+d}" for x, y in zip(full, short, strict=True))
            yield (f"| `{a}` | `{b}` | {clips[a].file_ms} / {full[1]} | "
                   f"{clips[b].file_ms} / {short[1]} | {differences} |")
        if trial.get("study") in ("locations", "desire"):
            desire = trial["study"] == "desire"
            yield ""
            yield "#### Тихий участок внутри вопроса" if desire else "#### Тихий участок внутри ответа"
            yield ""
            yield ("Самый длинный непрерывный участок ниже порога между активными окнами. "
                   "Тишина по краям исключена. Участок может приходиться на согласный. "
                   f"Положение паузы после {'би или бис' if desire else 'ри'} нужно проверить на слух.")
            yield ""
            yield "| Реплика | Без пометки, мс | С пометкой ·, мс |"
            yield "| --- | ---: | ---: |"
            for pair in trial["preference"]:
                a, b = pair["phrases"]
                if " · " in b:
                    values = [" / ".join(map(str, clips[w].quiet_ms)) for w in (a, b)]
                    yield f"| `{a}` | {values[0]} | {values[1]} |"
            yield ""
            yield "В каждой ячейке три порога в порядке −40 / −30 / −20 дБ."
