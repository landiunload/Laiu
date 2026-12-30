"""Check links and listening material shared by GitHub and Obsidian."""

import base64
import hashlib
import io
import json
import os
import re
import wave
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
WIKILINK = re.compile(r"\[\[([^\]|\n]+?)(?:\\?\|[^\]\n]+)?\]\]")
MARKDOWN_LINK = re.compile(r"(?<!\[)\[[^\]\n]+\]\((<[^>]+>|[^()\s]+)\)")
HTML_IMAGE = re.compile(r'<img\b[^>]*\bsrc="([^"]+)"')
HEADING = re.compile(r"^#{1,6}\s+(.+)$", re.MULTILINE)


def headings(path):
    return [item.replace("`", "").strip() for item in HEADING.findall(path.read_text(encoding="utf-8"))]


def github_slug(heading):
    return re.sub(r"[^\w\- ]", "", heading.lower()).replace(" ", "-")


def exact_path(path):
    """Require the spelling GitHub will see, even on a case-insensitive disk."""
    location = Path(os.path.abspath(path))
    if not location.is_relative_to(ROOT) or not location.exists():
        return False
    if os.name == "nt":
        for part in location.relative_to(ROOT).parts[::-1]:
            if part not in os.listdir(location.parent):
                return False
            location = location.parent
    return True


def missing_target(source, target, *, wiki=False):
    path, _, fragment = target.partition("#")
    if not wiki:
        url = urlsplit(path)
        if url.scheme or url.netloc:
            return False
        path, fragment = unquote(url.path), unquote(fragment)
    location = ((ROOT if wiki else source.parent) / path) if path else source
    if wiki and path:
        # A dot in a note title, for example «Диалоги 1.0», is not an extension.
        candidates = [location]
        if Path(path).name == path and source.parent != ROOT:
            candidates.append(source.parent / path)
        matches = [p for base in candidates if base.name
                   for p in (base, base.with_name(base.name + ".md")) if exact_path(p) and p.is_file()]
        if len(matches) != 1:
            return True
        location, = matches
    elif not exact_path(location):
        return True
    if not fragment or location.suffix != ".md":
        return False
    titles = headings(location)
    return fragment not in (titles if wiki else map(github_slug, titles))


def table_errors(label, text):
    """Validate pipe tables in notes. A wiki alias can hide an entire cell on GitHub."""
    width = None
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        body = line.lstrip(" >").rstrip()
        if fence:
            if body.startswith(fence) and not body.strip(fence[0]):
                fence = None
            continue
        if start := re.match(r"^(`{3,}|~{3,})", body):
            fence = start[0]
            continue
        if not body.startswith("|"):
            width = None
            continue
        if body.count("[[") != body.count("]]"):
            yield f"{label}:{number}: незакрытая внутренняя ссылка в таблице"
        cells = re.split(r"(?<!\\)\|", body)[1:]
        if cells and not cells[-1]:
            cells.pop()
        if width is None:
            width = len(cells)
        elif len(cells) != width:
            yield f"{label}:{number}: в строке {len(cells)} ячеек вместо {width}. Проверьте разделители |"


def check_notes():
    errors = []
    count = 0
    notes = list(ROOT.glob("*.md")) + list((ROOT / ".github").glob("*.md"))
    for folder in ("Письмо", "Корпус", "Звучание", "Атлас"):
        notes.extend((ROOT / folder).rglob("*.md"))
    for path in sorted(notes):
        label = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding="utf-8")
        errors.extend(table_errors(label, text))
        for target in WIKILINK.findall(text):
            count += 1
            if missing_target(path, target, wiki=True):
                errors.append(f"{label}: [[{target}]]")
        for target in MARKDOWN_LINK.findall(text) + HTML_IMAGE.findall(text):
            count += 1
            if missing_target(path, target.strip("<>")):
                errors.append(f"{label}: {target}")
    return count, errors


def check_canvas():
    path = ROOT / "canvas.canvas"
    canvas = json.loads(path.read_text(encoding="utf-8"))
    nodes = {node["id"] for node in canvas["nodes"]}
    errors = []
    if len(nodes) != len(canvas["nodes"]):
        errors.append("canvas.canvas: повторяющийся узел")
    for node in canvas["nodes"]:
        if node["type"] == "file":
            target = node["file"] + node.get("subpath", "")
            if missing_target(path, target, wiki=True):
                errors.append(f"canvas.canvas: {target}")
    for edge in canvas["edges"]:
        if edge["fromNode"] not in nodes or edge["toNode"] not in nodes:
            errors.append(f"canvas.canvas: связь {edge['id']} ведёт к отсутствующему узлу")
    return len(nodes), errors


def read_trial_script(path, target="laiuListening"):
    script = path.read_text(encoding="utf-8").strip()
    prefix = f"window.{target} = "
    if not script.startswith(prefix) or not script.endswith(";"):
        raise ValueError(f"Немашиночитаемый набор записей {path.name}")
    return json.loads(script[len(prefix):-1])


def listening_fingerprint(audio, phrases, pace=None):
    if set(audio) != set(phrases):
        raise ValueError("Набор WAV не соответствует фразам пробы")
    if pace not in (None, "natural", "fast"):
        raise ValueError("Неизвестный темп записи")
    fingerprint = hashlib.sha256()
    if pace is not None:
        fingerprint.update(f"Laiu recording profile\0{pace}\0".encode("utf-8"))
    audio_prefix = "data:audio/wav;base64,"
    for phrase in phrases:
        uri = audio[phrase]
        if not isinstance(uri, str) or not uri.startswith(audio_prefix):
            raise ValueError(f"Фраза «{phrase}» должна содержать локальную WAV-запись")
        decoded = base64.b64decode(uri[len(audio_prefix):], validate=True)
        with wave.open(io.BytesIO(decoded)) as wav:
            if wav.getnframes() <= 0:
                raise ValueError(f"Пустая запись для «{phrase}»")
            size = wav.getnframes() * wav.getsampwidth() * wav.getnchannels()
            if len(wav.readframes(wav.getnframes())) != size:
                raise ValueError(f"Неполная запись для «{phrase}»")
        fingerprint.update(phrase.encode("utf-8"))
        fingerprint.update(decoded)
    return fingerprint.hexdigest()


def general_listening_rows():
    notes = (ROOT / "Фонология.md").read_text(encoding="utf-8")
    rows = re.findall(
        r"^\| `([^`\n]+)` \| `([^`\n]+)` \| (сохраняется|теряется) \|$",
        notes, re.MULTILINE,
    )
    _, _, rating_section = notes.partition("\n### Оценка звучания\n")
    rating_rows = re.findall(
        r"^\| ([a-z]+) \| ([^|\n]+) \| `([^`\n]+)` \| `([^`\n]+)` \|$",
        rating_section.split("\n> [!note]", 1)[0], re.MULTILINE,
    )
    preference = [{"id": code, "title": title, "phrases": [first, second]}
                  for code, title, first, second in rating_rows]
    return rows, preference


def timing_listening_rows():
    notes = (ROOT / "Наречия.md").read_text(encoding="utf-8")
    _, _, section = notes.partition("\n### Близкое время в начале и в конце\n")
    triples = re.findall(r"^\| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \|$",
                         section.split("\n#", 1)[0], re.MULTILINE)
    labels = (("soon", "Скоро"), ("recent", "Недавно"))
    if len(triples) != len(labels):
        raise ValueError("Нужны две тройки для пробы времени")
    rows = [pair for bare, final, initial in triples
            for pair in ((bare, final, "сохраняется"), (bare, initial, "сохраняется"))]
    preference = [{"id": code, "title": title, "phrases": [final, initial]}
                  for (code, title), (_, final, initial) in zip(labels, triples, strict=True)]
    return rows, preference


def love_listening_rows():
    notes = (ROOT / "Залоги.md").read_text(encoding="utf-8")
    _, _, section = notes.partition("\n### Люблю или любил\n")
    matches = re.findall(r"^\| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \|$",
                         section.split("\n#", 1)[0], re.MULTILINE)
    if len(matches) != 1 or len(set(matches[0])) != 4:
        raise ValueError("Нужны четыре разные реплики для пробы «Люблю и любил»")
    present, past, marked_present, marked_past = matches[0]
    return [(present, past, "теряется"), (marked_present, marked_past, "сохраняется")], [
        {"id": "present", "title": "Люблю", "phrases": [present, marked_present]},
        {"id": "past", "title": "Любил", "phrases": [past, marked_past]},
    ]


def meaning_listening_rows(recognition_heading, rating_heading):
    notes = (ROOT / "Фонология.md").read_text(encoding="utf-8")
    _, _, recognition = notes.partition(f"\n### {recognition_heading}\n")
    matches = re.findall(
        r"^\| `([^`\n]+)` \| ([^|\n]+) \| `([^`\n]+)` \| ([^|\n]+) \| (сохраняется|теряется) \|$",
        recognition.split("\n#", 1)[0], re.MULTILINE,
    )
    rows = [(first, second, prediction, first_meaning, second_meaning)
            for first, first_meaning, second, second_meaning, prediction in matches]
    if any(first == second or first_meaning == second_meaning
           for first, second, _, first_meaning, second_meaning in rows):
        raise ValueError("Разговорное задание требует двух разных смыслов")
    _, _, ratings = notes.partition(f"\n### {rating_heading}\n")
    matches = re.findall(r"^\| ([a-z]+) \| ([^|\n]+) \| `([^`\n]+)` \| `([^`\n]+)` \|$",
                         ratings.split("\n#", 1)[0], re.MULTILINE)
    preference = [{"id": code, "title": title, "phrases": [first, second]}
                  for code, title, first, second in matches]
    return rows, preference


LISTENING_STUDIES = {
    None: ("practices.js", "laiuListening", general_listening_rows),
    "time": ("timing.js", "laiuTiming", timing_listening_rows),
    "love": ("love.js", "laiuLove", love_listening_rows),
    "dialogue": ("dialogue.js", "laiuDialogue", lambda: meaning_listening_rows(
        "Разборчивость реплик", "Мягкость разговорных реплик")),
    "invitation": ("invitation.js", "laiuInvitation", lambda: meaning_listening_rows(
        "Разборчивость приглашений", "Мягкость приглашений")),
    "conditions": ("conditions.js", "laiuConditions", lambda: meaning_listening_rows(
        "Разборчивость условий", "Мягкость условий")),
    "modal-time": ("modal-time.js", "laiuModalTime", lambda: meaning_listening_rows(
        "Разборчивость времени в условиях", "Мягкость условий со временем")),
    "group-time": ("group-time.js", "laiuGroupTime", lambda: meaning_listening_rows(
        "Разборчивость общего времени", "Мягкость общего времени")),
    "quantifiers": ("quantifiers.js", "laiuQuantifiers", lambda: meaning_listening_rows(
        "Разборчивость кванторов", "Мягкость кванторов")),
    "comfort": ("comfort.js", "laiuComfort", lambda: meaning_listening_rows(
        "Разборчивость ответов на просьбу", "Милота ответов на просьбу")),
    "echo": ("echo.js", "laiuEcho", lambda: meaning_listening_rows(
        "Разборчивость ответов на признание", "Милота ответов на признание")),
    "warm": ("warm.js", "laiuWarm", lambda: meaning_listening_rows(
        "Разборчивость тёплых ответов", "Милота тёплых ответов")),
    "locations": ("locations.js", "laiuLocations", lambda: meaning_listening_rows(
        "Разборчивость ответов о месте", "Милота ответов о месте")),
    "desire": ("desire.js", "laiuDesire", lambda: meaning_listening_rows(
        "Разборчивость вопросов о голосе", "Милота вопросов о голосе")),
    "water": ("water.js", "laiuWater", lambda: meaning_listening_rows(
        "Разборчивость ответов о воде", "Милота ответов о воде")),
    "affection": ("affection.js", "laiuAffection", lambda: meaning_listening_rows(
        "Распознавание ласковых обращений после знакомства", "Милота ласковых обращений")),
}


def listening_phrases(trial):
    intro = [item["phrase"] for item in trial.get("training", [])]
    return list(dict.fromkeys(intro + [phrase for row in trial["pairs"] + trial["preference"]
                                       for phrase in row["phrases"]]))


TRAINING_TOPICS = {"locations": "местом", "desire": "голосом", "water": "ответами о прогулке"}


def check_separate_training(trial):
    topic = TRAINING_TOPICS[trial["study"]]
    notes = (ROOT / "Фонология.md").read_text(encoding="utf-8")
    intro = notes.partition(f"\n### Знакомство с {topic}\n")[2].split("\n#", 1)[0]
    training = [dict(phrase=phrase, meaning=meaning) for phrase, meaning in re.findall(
        r"^\| `([^`\n]+)` \| ([^|\n]+) \|$", intro, re.MULTILINE)]
    if len(training) != 6 or trial.get("training") != training:
        raise ValueError(f"Нужны шесть отдельных примеров для знакомства с {topic}")
    pairs = trial["pairs"]
    water = trial["study"] == "water"
    count = 8 if water else 6
    clips = [s for pair in pairs for s in pair["phrases"]]
    if len(pairs) != count or len(set(clips + [item["phrase"] for item in training])) != 6 + count * 2:
        raise ValueError(f"Нужно пар без повторений — {count}, отдельно шесть записей для знакомства")
    if water and any(p["meanings"] != ["Хочет воды.", "Не хочет воды."] for p in pairs):
        raise ValueError("Сначала согласие на воду, затем отказ")
    targets = []
    comparisons = [(0, 1), (2, 3), (4, 5), (6, 7)] if water else [(0, 1), (0, 2), (0, 3), (4, 5)]
    for base, other in comparisons:
        if pairs[base]["meanings"] != pairs[other]["meanings"]:
            raise ValueError("Между вариантами изменился смысл реплики")
        targets.extend([pairs[base]["phrases"][i], pairs[other]["phrases"][i]] for i in (0, 1))
    if [row["phrases"] for row in trial["preference"]] != targets:
        raise ValueError("В оценку должны попасть реплики с одним смыслом из заданий на распознавание")


def load_listening_material(*, study=None):
    filename, target, read_rows = LISTENING_STUDIES[study]
    rows, preference = read_rows()
    pairs = []
    for index, (first, second, _, *meanings) in enumerate(rows, 1):
        pair = {"id": f"{index:02}", "phrases": [first, second]}
        if meanings:
            pair["meanings"] = meanings
        pairs.append(pair)
    if not preference or len({item["id"] for item in preference}) != len(preference):
        raise ValueError("У пар оценки должны быть разные коды")
    trial = read_trial_script(ROOT / "Звучание" / filename, target)
    if trial.get("study") != study:
        raise ValueError("Набор относится к другой пробе")
    if study in ("warm", "echo", "comfort", *TRAINING_TOPICS) and (trial.get("primaryRating") != "Милота" or not trial.get("studyNote")):
        raise ValueError("Для тёплых ответов нужны шкала милоты и пояснение для слушателя")
    if study == "affection":
        if trial.get("primaryRating") != "Милота":
            raise ValueError("В пробе ласковых обращений главным показателем должна быть милота")
        if trial.get("controlForms") != ["нулан", "нумун"] or not trial.get("studyNote"):
            raise ValueError("Звуковые контрольные формы должны быть явно помечены как неканонические")
        token = lambda text: [part.strip(".,?!") for part in text.split()]
        recognized = {word for pair in trial["pairs"] for phrase in pair["phrases"] for word in token(phrase)}
        rated = {word for pair in trial["preference"] for phrase in pair["phrases"] for word in token(phrase)}
        for control in trial["controlForms"]:
            if control not in rated:
                raise ValueError(f"Контрольная форма «{control}» отсутствует в оценке")
            if control in recognized:
                raise ValueError(f"Контрольную псевдоформу «{control}» нельзя считать словом в проверке смысла")
    if not pairs or trial["pairs"] != pairs or trial["preference"] != preference:
        raise ValueError("Фразы пробы расходятся с фонологией")
    if study in TRAINING_TOPICS:
        check_separate_training(trial)
    elif "training" in trial:
        raise ValueError("В этой пробе отдельное знакомство не предусмотрено")
    if study == "comfort":
        if len(pairs) != 6 or len({p for pair in pairs for p in pair["phrases"]}) != 12:
            raise ValueError("Для пробы с объятием нужны шесть пар без повторных предъявлений")
        for i in (0, 2):
            if pairs[i]["meanings"] != pairs[i+1]["meanings"]:
                raise ValueError("Смысл ответа поменялся при сокращении")
        targets = [[pairs[i]["phrases"][side], pairs[i+1]["phrases"][side]]
                   for i in (0, 2) for side in (0, 1)]
        if [item["phrases"] for item in preference] != targets:
            raise ValueError("В оценку милоты входят четыре пары полных и кратких ответов")
    if study == "echo":
        if len(pairs) != 8 or len(preference) != 5:
            raise ValueError("Для ответов на признание нужны восемь пар и пять сравнений")
        for i, (full, short) in enumerate(zip(pairs[::2], pairs[1::2], strict=True)):
            if full["meanings"] != short["meanings"]:
                raise ValueError("В двух версиях задания должны совпадать варианты смысла")
            if i < 3 and full["phrases"][1] != short["phrases"][1]:
                raise ValueError("В двух версиях задания нужна одна контрольная запись")
        targets = [[pairs[i]["phrases"][side], pairs[i+1]["phrases"][side]]
                   for i, side in [(0, 0), (2, 0), (4, 0), (6, 0), (6, 1)]]
        if [item["phrases"] for item in preference] != targets:
            raise ValueError("Полный и короткий ответы должны совпадать с заданиями на слух")
        recordings = [phrase for pair in pairs for phrase in pair["phrases"]]
        if len(set(recordings)) != 13 or any(recordings.count(p) != 1 for pair in targets for p in pair):
            raise ValueError("В сравнении ответов одно целевое предъявление на каждую форму")
    phrases = listening_phrases(trial)
    if study in ("quantifiers", "affection", "warm", "echo", "comfort", *TRAINING_TOPICS):
        if {"source", "audio", "audioSet"} & trial.keys():
            raise ValueError("Для этой пробы предусмотрена запись живого голоса")
    else:
        if trial["source"] != "synthetic":
            raise ValueError("Публичная проба должна использовать свой синтетический набор")
        if list(trial["audio"]) != phrases or trial["audioSet"] != listening_fingerprint(trial["audio"], phrases):
            raise ValueError("Идентификатор набора не совпадает с WAV-записями")
    predictions = {pair["id"]: row[2] for pair, row in zip(pairs, rows, strict=True)}
    return trial, predictions


if __name__ == "__main__":
    link_count, note_errors = check_notes()
    node_count, canvas_errors = check_canvas()
    if errors := note_errors + canvas_errors:
        raise SystemExit("\n".join(errors))
    print(f"Справочник: {link_count} ссылок и {node_count} узлов карты проверены.")
    for study, (filename, _, _) in LISTENING_STUDIES.items():
        trial, _ = load_listening_material(study=study)
        if "audio" in trial:
            print(f"Проба на слух: {filename}, проверено записей — {len(trial['audio'])}.")
        else:
            print(f"Проба на слух: {filename}, проверено реплик для записи — {len(listening_phrases(trial))}.")
