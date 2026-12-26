"""Build a Markdown summary from completed Laiu listening trials."""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
from statistics import median_high, median_low
import wave

from recording_timing import measure_sets, timing_rows
from check_docs import LISTENING_STUDIES, listening_fingerprint, listening_phrases, load_listening_material, read_trial_script


PACED = {"affection": "Луночка, спи", "warm": "Мне тоже", "echo": "Ответ на признание",
         "water": "Хочешь воды?",
         "comfort": "Можно тебя обнять?", "locations": "Где камень?", "desire": "Услышать или послушать?"}


# Existing v3–v5 exports identify the audio separately from the answer sheet.
# The second digest covers the new audio ID, source, prompts, choices and order.
PRIOR_DEMOS = {
    "conditions": ("6fca92d0138b789dfb85845aa04cf55bdd799f6ad09f34b0ddeee4ac17622a17",
             "e2db4ce186c5dc8cd3bdad1a90b6d1d95bb4a13594cc29e6cbe5c86f3044aec9"),
    "dialogue": ("3e530d8e0a4f8d48c3517d563d596eece9c86d918f605c0b3e5062f09d0ff95a",
             "4fc56f10344cb7f2433061e0b93c92dc7e2ba1c4353e9ae773d18e9665e2908d"),
    "group-time": ("e342bcc9f26e21a633c8ca3ed260a905bb44588b9df4e84705dffec50cc571f7",
             "a76d095a8a5ae99ccee39a96c721bacac97cfb1d3ee393773d7acea71002b928"),
    "invitation": ("0743a7cc097f17c202bd12e337faa9334df11c94ef33fa7474cbd10006fb4f17",
             "d82349f42e8543896a47dfcc51a28a1531a57f676cbbde4ba5abd0f6c7a5a0fe"),
    "love": ("85f064c2f1bfad6b85220d72986bfe7ffdc35043b090f39642eb177319d58b21",
             "c24a4ee95b46e370840d9b9670517a3a19566e384bbb5c61169e54b58a64fe37"),
    "modal-time": ("eb1cb9443e01377c6ae2d31b9808391bbabbd81d941c557cc4236465143f38fa",
             "a8e5afc99dbd350042206f56f57bb9e950d56733a1d11bf9fbaae0b79ecb5444"),
    None: ("97ec3d5643fa6a9f265ac455e81b46b3fd7fdae98f049b10a60fa421e95f0c44",
             "28931345f507991e58c6288ab0f1eda99512eee90b95b3832c2d1ddb5da3ed67"),
    "time": ("758b0f603caf080215145dc9389ca3b9e0621829688052f50630b5c22b146fe8",
             "827d76a4252552c362c265de41479cbd776d32b196a4c832770308df749c8095"),
}


def demo_ids(trial, digest):
    if "audioSet" not in trial:
        return set()
    ids = {trial["audioSet"]}
    prior = PRIOR_DEMOS.get(trial.get("study"))
    if prior and digest == prior[0]:
        material = {k: v for k, v in trial.items() if k != "audio"}
        payload = json.dumps(material, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        phrases = listening_phrases(trial)
        if (hashlib.sha256(payload.encode()).hexdigest() != prior[1]
                or list(trial.get("audio", {})) != phrases
                or listening_fingerprint(trial["audio"], phrases) != trial["audioSet"]):
            raise ValueError("Изменены материалы прежней демонстрационной пробы")
        ids.add(prior[0])
    return ids


def load_voice(path, trial):
    phrases = listening_phrases(trial)
    if path.suffix == ".js":
        _, target, _ = LISTENING_STUDIES[trial.get("study")]
        bundle = read_trial_script(path, target)
        metadata = ("primaryRating", "studyNote", "controlForms", "training")
        if (bundle["source"] != "human" or bundle["pairs"] != trial["pairs"]
                or bundle["preference"] != trial["preference"] or bundle.get("study") != trial.get("study")
                or any(bundle.get(key) != trial.get(key) for key in metadata)):
            raise ValueError("нужен набор WAV из той же пробы")
    else:
        bundle = json.loads(path.read_text(encoding="utf-8-sig"))
        if type(bundle["version"]) is not int or bundle["version"] != 1 or bundle["phrases"] != phrases:
            raise ValueError("нужен набор с фразами из той же пробы")
    pace = bundle.get("pace")
    if pace is not None and (trial.get("study") not in PACED or pace not in ("natural", "fast")):
        raise ValueError("темп можно указать только для пробы с двумя темпами")
    digest = listening_fingerprint(bundle["audio"], phrases, pace)
    if digest != bundle["audioSet"] or digest in demo_ids(trial, digest):
        raise ValueError("записи не совпадают с идентификатором или дублируют демонстрационный набор")
    return (digest, pace), bundle["audio"]


def check_voice(path, trial):
    return load_voice(path, trial)[0]


def index_entries(entries, pairs, phrase_key):
    expected = {(pair["id"], phrase) for pair in pairs for phrase in pair["phrases"]}
    indexed = {}
    for entry in entries:
        key = (entry["pair"], entry[phrase_key])
        if key not in expected or key in indexed:
            raise ValueError(f"неизвестный или повторный вариант «{key[1]}» в паре {key[0]}")
        indexed[key] = entry
    if indexed.keys() != expected:
        raise ValueError("в файле есть пропущенные фразы")
    return indexed


def in_range(value, low, high=None):
    return type(value) is int and value >= low and (high is None or value <= high)


INTERFACE = {
    None: "Язык интерфейса не указан",
    "ru": "Русский интерфейс",
    "en": "Английский интерфейс",
    "mixed": "Смена языка во время пробы",
}


def check_interface(result):
    if "interfaceLanguage" in result and result["interfaceLanguage"] not in ("ru", "en", "mixed"):
        raise ValueError("Неверная метка языка интерфейса")


def check_result(result, trial):
    check_interface(result)
    version, source, digest = (result[key] for key in ("version", "source", "audioSet"))
    if type(version) is not int or version not in (3, 4, 5):
        raise ValueError("неподдерживаемый формат ответов")
    if result.get("study") != trial.get("study"):
        raise ValueError("ответы относятся к другой пробе. Проверьте выбранный режим")
    if source not in ("human", "synthetic") or not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("неизвестный источник записи или неверный идентификатор набора")
    pace = result.get("pace")
    if pace is not None and (trial.get("study") not in PACED or source != "human"
                             or pace not in ("natural", "fast")):
        raise ValueError("темп можно указать только для живой записи в пробе с двумя темпами")
    if source == "synthetic" and "audioSet" not in trial:
        raise ValueError("Для этой пробы нужны ответы на живую запись")
    if (source == "synthetic") != (digest in demo_ids(trial, digest)):
        raise ValueError("источник не совпадает с набором текущей демонстрационной пробы")
    if version >= 4 and not re.fullmatch("[0-9a-f]{32}", result["attempt"]):
        raise ValueError("неверный идентификатор прохождения")

    primary_label = trial.get("primaryRating", "Мягкость")
    if "training" in trial and version != 5:
        raise ValueError("для отдельного знакомства нужен формат с порядком примеров")
    if version == 5:
        if result.get("primaryLabel") != primary_label:
            raise ValueError("ответы относятся к другой шкале оценки")
        expected_familiarization = {
            (phrase, meaning)
            for pair in trial["pairs"]
            if pair.get("meanings") is not None
            for phrase, meaning in zip(pair["phrases"], pair["meanings"], strict=True)
        }
        if "training" in trial:
            expected_familiarization = {(item["phrase"], item["meaning"]) for item in trial["training"]}
        order = result.get("familiarizationOrder")
        if not isinstance(order, list):
            raise ValueError("нет записи о знакомстве со звучанием")
        actual_familiarization = []
        for item in order:
            if not isinstance(item, dict) or set(item) != {"phrase", "meaning"}:
                raise ValueError("неверный элемент знакомства со звучанием")
            actual_familiarization.append((item["phrase"], item["meaning"]))
        if len(actual_familiarization) != len(expected_familiarization) or \
                set(actual_familiarization) != expected_familiarization:
            raise ValueError("порядок знакомства должен включать каждую фразу ровно один раз")
    else:
        primary_label = "Мягкость"
        order = []

    answers = index_entries(result["answers"], trial["pairs"], "played")
    for pair in trial["pairs"]:
        for phrase in pair["phrases"]:
            answer = answers[pair["id"], phrase]
            if answer["answer"] not in pair["phrases"] or not in_range(answer["plays"], 1):
                raise ValueError(f"неверный ответ в паре {pair['id']}")
    ratings = index_entries(result["preference"], trial["preference"], "phrase")
    normalized_ratings = {}
    primary_key = "primary" if version == 5 else "softness"
    for key, rating in ratings.items():
        if not all(in_range(rating[metric], 1, 5) for metric in (primary_key, "rating")):
            raise ValueError(f"оценка вне шкалы от 1 до 5 в паре {rating['pair']}")
        normalized_ratings[key] = {**rating, "primary": rating[primary_key]}
    ratings = normalized_ratings
    for pair in trial["preference"]:
        variants = [ratings[pair["id"], phrase] for phrase in pair["phrases"]]
        if any("heardFirst" in variant for variant in variants):
            heard_first = [variant.get("heardFirst") for variant in variants]
            if not all(type(first) is bool for first in heard_first) or heard_first[0] == heard_first[1]:
                raise ValueError(f"неверный порядок прослушивания в паре {pair['id']}")
    return answers, ratings


def collect_results(paths, trial):
    groups = defaultdict(list)
    attempts = {}
    copies = 0
    for path in paths:
        try:
            result = json.loads(path.read_text(encoding="utf-8-sig"))
            answers, ratings = check_result(result, trial)
            payload = json.dumps(result, sort_keys=True, ensure_ascii=False).encode("utf-8")
            fingerprint = hashlib.sha256(payload).hexdigest()
            version = result["version"]
            primary_label = result.get("primaryLabel", "Мягкость") if version == 5 else "Мягкость"
            familiarized = version == 5 and bool(result["familiarizationOrder"])
            identity = ("attempt", result["attempt"]) if version >= 4 else ("legacy", fingerprint)
            previous = attempts.get(identity)
            if previous is not None:
                if previous != fingerprint:
                    raise ValueError("один идентификатор прохождения содержит разные ответы")
                copies += 1
                continue
            attempts[identity] = fingerprint
            key = (result["source"], result["audioSet"], primary_label, familiarized, result.get("pace"))
            # Preserve the five-part key for older exports. An absent language
            # never implies Russian and a filename cannot identify a session.
            if "interfaceLanguage" in result:
                key += (result["interfaceLanguage"],)
            groups[key].append((answers, ratings))
        except (OSError, ValueError, TypeError, KeyError) as error:
            raise ValueError(f"{path.name}: {error}") from error
    return groups, copies


def echo_comparison(trial, runs):
    """Compare the same listener's targets, excluding repeated distractor clips."""
    locations = trial.get("study") == "locations"
    desire = trial.get("study") == "desire"
    yield {"locations": "### Место по первому прослушиванию",
           "desire": "### Глагол по первому прослушиванию"}.get(trial.get("study"), "### Полный и короткий ответы")
    yield ""
    yield ("Засчитан верный выбор без повтора в самом задании, после знакомства со звучанием. "
           "Сравниваем две реплики в одном прохождении. Повторяющиеся контрольные записи исключены.")
    yield ""
    if desire:
        yield ("А — вопрос без подсказки, Б — вариант из названия строки. "
               "В первых шести строках каждая исходная запись участвует трижды. Складывать их нельзя.")
        yield ""
        yield "| Смысл и способ | Оба | Только А | Только Б | Ни один |"
    elif locations:
        yield ("А — полная фраза, Б — способ из названия строки. У каждого ответа о воде "
               "одна и та же базовая запись А участвует в трёх строках. Складывать их нельзя.")
        yield ""
        yield "| Смысл и способ | Оба | Только А | Только Б | Ни один |"
    else:
        yield "| Смысл | Оба | Только полный | Только короткий | Ни один |"
    yield "| --- | ---: | ---: | ---: | ---: |"
    first_pass = [{phrase for (_, phrase), entry in answers.items()
                   if entry["plays"] == 1 and entry["answer"] == phrase} for answers, _ in runs]
    for pair in trial["preference"]:
        full, short = pair["phrases"]
        counts = [sum((full in heard, short in heard) == outcome for heard in first_pass)
                  for outcome in [(True, True), (True, False), (False, True), (False, False)]]
        yield f"| {pair['title']} | " + " | ".join(map(str, counts)) + " |"
    yield ""


def water_context(trial, runs):
    """Compare interpretations of the same words after opposite questions."""
    yield "### Одинаковые слова после разных вопросов"
    yield ""
    yield ("Один и тот же краткий ответ меняет смысл при смене вопроса. В каждой строке "
           "учтена пара ответов одного прохождения. Если хотя бы одну сценку переслушали, "
           "пара попадает только в последнюю колонку. По ошибке нельзя установить её причину.")
    yield ""
    yield "| Ответ | Оба верно | Оба раза хочет | Оба раза не хочет | Оба наоборот | С повтором |"
    yield "| --- | ---: | ---: | ---: | ---: | ---: |"
    by_reply = defaultdict(list)
    brief = {pair["phrases"][1] for pair in trial["preference"]}
    for pair in trial["pairs"]:
        for side, phrase in enumerate(pair["phrases"]):
            if phrase in brief:
                by_reply[phrase.split("? ")[1]].append((side, pair["id"], phrase))
    for reply, items in by_reply.items():
        (_, yes_id, yes), (_, no_id, no) = sorted(items)
        counts = [0] * 5
        for answers, _ in runs:
            a, b = answers[yes_id, yes], answers[no_id, no]
            if a["plays"] > 1 or b["plays"] > 1:
                counts[4] += 1
                continue
            # A wrong choice on the refusal alone means two offers accepted.
            counts[2 * (a["answer"] != yes) + (b["answer"] != no)] += 1
        yield f"| `{reply}` | " + " | ".join(map(str, counts)) + " |"
    yield ""


def recognition_rows(trial, predictions, runs):
    for pair in trial["pairs"]:
        code = pair["id"]
        first, second = pair["phrases"]
        left = [answers[code, first] for answers, _ in runs]
        right = [answers[code, second] for answers, _ in runs]
        first_errors = sum(answer["answer"] == second for answer in left)
        second_errors = sum(answer["answer"] == first for answer in right)
        entries = left + right
        first_pass = sum(answer["plays"] == 1 and answer["answer"] == answer["played"] for answer in entries)
        repeated = sum(answer["plays"] > 1 for answer in entries)
        left_label, right_label = [f"`{phrase}`" for phrase in (first, second)]
        if meanings := pair.get("meanings"):
            left_label += f" ({meanings[0]})"
            right_label += f" ({meanings[1]})"
        yield (f"| {left_label} | {right_label} | {predictions[code]} | {first_errors}/{len(runs)} | "
               f"{second_errors}/{len(runs)} | {first_pass}/{len(entries)} | {repeated}/{len(entries)} |")


def rating_rows(trial, runs):
    for pair in trial["preference"]:
        code = pair["id"]
        first, second = pair["phrases"]
        summaries = []
        for metric in ("primary", "rating"):
            left = [ratings[code, first][metric] for _, ratings in runs]
            right = [ratings[code, second][metric] for _, ratings in runs]
            deltas = [a - b for a, b in zip(left, right, strict=True)]
            higher = sum(delta > 0 for delta in deltas)
            lower = sum(delta < 0 for delta in deltas)
            tied = len(deltas) - higher - lower
            summaries.append(f"{middle_score(left)} / {middle_score(right)} · {higher} / {tied} / {lower}")
        heard_first = [sum(ratings[code, phrase].get("heardFirst") is True for _, ratings in runs)
                       for phrase in (first, second)]
        order = f"{heard_first[0]} / {heard_first[1]}" if sum(heard_first) else "—"
        yield f"| {pair['title']} | `{first}` | `{second}` | {' | '.join(summaries)} | {order} |"


def middle_score(scores):
    low, high = median_low(scores), median_high(scores)
    return str(low) if low == high else f"{low}–{high}"


def render_report(trial, predictions, groups, voices, copies):
    study = trial.get("study")
    title = {"time": "Скоро и недавно", "love": "Люблю и любил",
             "dialogue": "Реплики в разговоре", "invitation": "Скоро погуляем?",
             "conditions": "Два действия в условии",
             "modal-time": "Что сделать сейчас?", "group-time": "Общее время действий",
             "quantifiers": "Все или кто-то?", **PACED}.get(study, "Звучание Laiu")
    yield f"# {title} · результаты"
    yield ""
    yield "В отчёте посчитаны прохождения. Один слушатель может пройти пробу несколько раз."
    if study in PACED:
        yield "Подпись темпа берётся из режима записи; фактическая скорость речи отдельно не измерялась."
    if copies:
        yield f"Повторных копий экспортов пропущено — {copies}."
    sort_key = lambda item: tuple("" if value is None else value for value in item[0])
    for index, (key, runs) in enumerate(sorted(groups.items(), key=sort_key), 1):
        source, digest, primary_label, familiarized, pace = key[:5]
        language = key[5] if len(key) == 6 else None
        label = "Демонстрация" if source == "synthetic" else "Запись голоса"
        if source == "synthetic" and digest != trial.get("audioSet"):
            label += " · прежний синтез"
        if study in PACED and source == "human":
            label += {
                "natural": " · обычный темп",
                "fast": " · быстрый темп",
                None: " · темп не указан",
            }[pace]
        yield ""
        yield f"## {label} · набор {index} · {INTERFACE[language]}"
        yield ""
        yield f"Идентификатор `{digest}`. Прохождений — {len(runs)}."
        if familiarized and study == "desire":
            yield "Шесть примеров для знакомства с голосом не входят в задания на распознавание."
        elif familiarized and study == "water":
            yield "До проверки звучали шесть примеров про прогулку. Сценок про воду среди них нет."
        elif familiarized and "training" in trial:
            yield "До проверки звучали только примеры с домом. Записи заданий при знакомстве не использовались."
        elif familiarized:
            yield "Перед проверкой участник мог услышать каждую фразу со смысловой подсказкой; написание не показывалось."
        if (digest, pace) in voices:
            yield "Идентификатор сверён с приложенным файлом записей."
        elif source == "human":
            yield "Источник указан в ответах. Файл с записями к отчёту не приложен."
        yield ""
        yield "### Распознавание после знакомства со звучанием" if familiarized else "### Разборчивость"
        yield ""
        if study in ("locations", "desire"):
            yield "Модель сливает одинаковые звуки внутри группы. Знак · обозначает сохранённую паузу."
            yield ""
        elif study in ("love", "conditions", "modal-time", "group-time", "quantifiers", *PACED):
            yield "Модель предполагает слияние одинаковых гласных и согласных."
            yield ""
        yield "| А | Б | Различие в модели | А принято за Б | Б принято за А | Верно с первого раза | С повтором |"
        yield "| --- | --- | --- | ---: | ---: | ---: | ---: |"
        yield from recognition_rows(trial, predictions, runs)
        yield ""
        if study == "water":
            yield from water_context(trial, runs)
        if study in ("echo", "comfort", "locations", "desire", "water"):
            yield from echo_comparison(trial, runs)
        yield f"### {primary_label} и приятность"
        yield ""
        yield (f"Слева от `·` стоят срединные оценки А и Б по шкале от 1 до 5. "
               "Справа посчитаны случаи, когда А оценили выше, оценки совпали или Б оценили выше.")
        yield "Последний столбец показывает, сколько раз первым дослушали вариант А или Б."
        yield ""
        yield f"| Пара | А | Б | {primary_label} | Приятность | Услышали первым (А / Б) |"
        yield "| --- | --- | --- | --- | --- | --- |"
        yield from rating_rows(trial, runs)


def main():
    parser = argparse.ArgumentParser(description="Сводка ответов из пробы Laiu")
    parser.add_argument("results", type=Path, nargs="*", help="экспорты ответов JSON")
    study = parser.add_mutually_exclusive_group()
    study.add_argument("--time", dest="study", action="store_const", const="time", help="проба «Скоро и недавно»")
    study.add_argument("--love", dest="study", action="store_const", const="love", help="проба «Люблю и любил»")
    study.add_argument("--dialogue", dest="study", action="store_const", const="dialogue",
                       help="проба «Реплики в разговоре»")
    study.add_argument("--invitation", dest="study", action="store_const", const="invitation",
                       help="проба «Скоро погуляем?»")
    study.add_argument("--conditions", dest="study", action="store_const", const="conditions",
                       help="проба «Два действия в условии»")
    study.add_argument("--modal-time", dest="study", action="store_const", const="modal-time",
                       help="проба «Что сделать сейчас?»")
    study.add_argument("--group-time", dest="study", action="store_const", const="group-time",
                       help="проба «Общее время действий»")
    study.add_argument("--quantifiers", dest="study", action="store_const", const="quantifiers",
                       help="проба «Все или кто-то?»")
    study.add_argument("--water", dest="study", action="store_const", const="water",
                       help="сравнить ответы с благодарностью после разных вопросов о воде")
    study.add_argument("--desire", dest="study", action="store_const", const="desire",
                       help="проба «Услышать или послушать?»")
    study.add_argument("--locations", dest="study", action="store_const", const="locations",
                       help="проба «Где камень?»")
    study.add_argument("--comfort", dest="study", action="store_const", const="comfort",
                       help="сравнить полные и краткие ответы на просьбу")
    study.add_argument("--echo", dest="study", action="store_const", const="echo",
                       help="проба «Ответ на признание»")
    study.add_argument("--warm", dest="study", action="store_const", const="warm",
                       help="проба «Мне тоже»")
    study.add_argument("--affection", dest="study", action="store_const", const="affection",
                       help="проба «Луночка, спи»")
    parser.add_argument("--voice", type=Path, action="append", default=[], help="готовый набор голоса JSON или JS, собранный из WAV")
    parser.add_argument("-o", "--output", type=Path, help="куда сохранить заметку Markdown")
    options = parser.parse_args()
    try:
        trial, predictions = load_listening_material(study=options.study)
        voices = dict(load_voice(path, trial) for path in options.voice)
        timings = measure_sets(voices) if options.study in PACED else {}
        if not options.results and not timings:
            raise ValueError("нужны ответы или набор --voice для пробы с замером длительности")
        groups, copies = collect_results(options.results, trial)
        if groups and voices.keys() - {(digest, pace) for _, digest, _, _, pace, *_ in groups}:
            raise ValueError("для одного из приложенных наборов нет ответов")
        report = ("\n".join(render_report(trial, predictions, groups, voices, copies))
                  if groups else f"# {PACED[options.study]} · замер без ответов слушателей")
        if timings:
            report += "\n\n" + "\n".join(timing_rows(trial, timings))
        if options.output:
            with options.output.open("x", encoding="utf-8") as output:
                output.write(report + "\n")
        else:
            print(report)
    except (OSError, ValueError, TypeError, KeyError, EOFError, wave.Error) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
