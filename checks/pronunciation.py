"""Public pronunciation clips, kept separate from blind listening tasks."""
import base64
import json
import re
import sys

from offline import ROOT

BANKS = {"words": "Звучание/words.js", "course": "Звучание/course.js", "trials": "Звучание/trials.js"}
PREFIX = "window.laiuClips = Object.assign(window.laiuClips || {}, "


def materials():
    import grammar_reference
    import study
    import trial_lexicon

    book, data = study.build()
    words = set(data["words"])
    examples = set(re.findall(r"<code>([^<]+)</code>", book))
    examples |= {turn[0] for scene in data["scenes"] for turn in scene}
    examples |= {row[0].text.lower() for group in grammar_reference.collect().values() for row in group}
    examples |= {key[0] for key in data["keys"].values()}
    examples |= {"и ки.", "ии ки."}
    examples = {s for s in examples if not s.isdigit() and re.search("[аиоуэ]", s)}
    dictionary = trial_lexicon.build()
    trials = set(dictionary["entries"])
    trials |= {line for e in dictionary["entries"].values()
               for line in (e.get("example", [None])[0], e.get("usage", {}).get("text")) if line}
    trials |= {line for _, a, b, *_ in dictionary["comparisons"] for line in (a, b)}
    result = {"words": words, "course": examples - words, "trials": trials - words - examples}
    for group in result.values():
        for line in group:
            if not re.fullmatch(r"[аэиоупбтквсмнрл ,.!?]+", line):
                raise ValueError(f"Недоступно для синтеза — {line}")
    return result


def check_mp3(key, encoded):
    if not isinstance(encoded, str) or len(encoded) > 670_000:
        raise ValueError(f"Недопустимая запись — {key}")
    raw = base64.b64decode(encoded, validate=True)
    if not 128 < len(raw) < 500_000:
        raise ValueError(f"Длина записи вне диапазона — {key}")
    # MPEG-2 Layer III, 48 kbit/s, 22050 Hz, mono. Padding adds one byte.
    offset = 0
    while offset < len(raw):
        if raw[offset:offset+4] not in (b"\xff\xf3\x60\xc4", b"\xff\xf3\x62\xc4"):
            raise ValueError(f"Неизвестный кадр MP3 — {key}")
        offset += 72_000 * 48 // 22_050 + ((raw[offset+2] >> 1) & 1)
    if offset != len(raw):
        raise ValueError(f"Неполный кадр MP3 — {key}")


def read_bank(group, source=None):
    if source is None:
        source = (ROOT / BANKS[group]).read_text(encoding="utf-8-sig")
    if not source.startswith(PREFIX) or not source.endswith(");\n"):
        raise ValueError("Незнакомый формат учебных записей")
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("Повтор записи")
        return result

    clips = json.loads(source[len(PREFIX):-3], object_pairs_hook=unique)
    if not isinstance(clips, dict):
        raise ValueError("Ожидается словарь записей")
    for key, encoded in clips.items():
        check_mp3(key, encoded)
    return clips


def check(files):
    for group, lines in materials().items():
        clips = read_bank(group, files[BANKS[group]].decode())
        if clips.keys() != lines:
            raise ValueError(f"Обновите учебное звучание {group} — {sorted(clips.keys() ^ lines)[:4]}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--list"]:
        print(json.dumps({key: sorted(lines) for key, lines in materials().items()}))
    elif sys.argv[1:] == ["--check"]:
        check({name: (ROOT / name).read_text(encoding="utf-8-sig").encode() for name in BANKS.values()})
    else:
        sys.exit("Укажите --list или --check")
