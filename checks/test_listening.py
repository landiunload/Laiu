from copy import deepcopy
import base64
import io
import struct
import subprocess
import sys
import wave
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from check_docs import listening_fingerprint, listening_phrases, load_listening_material
from recording_timing import measure, measure_sets
from report_listening import PRIOR_DEMOS, check_result, check_voice, collect_results, render_report


class ListeningReportTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trial, cls.predictions = load_listening_material()

    def make_result(self, trial=None):
        trial = self.trial if trial is None else trial
        answers = [
            dict(pair=row["id"], played=phrase, answer=phrase, plays=1)
            for row in trial["pairs"] for phrase in row["phrases"]
        ]
        ratings = [
            dict(pair=row["id"], phrase=phrase, primary=5 - side, rating=3 + side)
            for row in trial["preference"] for side, phrase in enumerate(row["phrases"])
        ]
        familiarization = []
        seen = set()
        for pair in trial["pairs"]:
            for phrase, meaning in zip(pair.get("phrases", []), pair.get("meanings", [])):
                if (phrase, meaning) not in seen:
                    familiarization.append(dict(phrase=phrase, meaning=meaning))
                    seen.add((phrase, meaning))
        result = dict(version=5, attempt="1" * 32, source="synthetic", audioSet=trial["audioSet"],
                      primaryLabel=trial.get("primaryRating", "Мягкость"),
                      familiarizationOrder=familiarization, answers=answers, preference=ratings)
        if "study" in trial:
            result["study"] = trial["study"]
        return result

    def test_prior_demos_have_their_own_audio_and_unchanged_material(self):
        self.assertEqual(len(PRIOR_DEMOS), 8)
        for study, (digest, _) in PRIOR_DEMOS.items():
            trial, predictions = load_listening_material(study=study)
            self.assertNotEqual(digest, trial["audioSet"])
            current = self.make_result(trial)
            earlier = dict(current, attempt="2" * 32, audioSet=digest)
            check_result(earlier, trial)
            with self.assertRaises(ValueError):
                check_result(dict(earlier, source="human"), trial)
            audio = dict(trial["audio"])
            a, b = list(audio)[:2]
            audio[a], audio[b] = audio[b], audio[a]
            modified = [{"pairs": trial["pairs"][::-1]}, {"source": "human"}, {"audioSet": digest},
                        {"audio": audio}, {"audio": audio,
                         "audioSet": listening_fingerprint(audio, listening_phrases(trial))}]
            for change in modified:
                with self.assertRaises(ValueError):
                    check_result(earlier, dict(trial, **change))
            with self.assertRaises(ValueError):
                check_result(dict(earlier, audioSet="b" * 64), trial)
            with TemporaryDirectory() as folder:
                paths = [Path(folder) / name for name in ("before.json", "after.json")]
                for path, entry in zip(paths, (earlier, current)):
                    path.write_text(json.dumps(entry), encoding="utf-8")
                groups, copies = collect_results(paths, trial)
            self.assertEqual((len(groups), copies), (2, 0))
            report = "\n".join(render_report(trial, predictions, groups, {}, 0))
            self.assertEqual(report.count("прежний синтез"), 1)

    def test_exports_separate_interface_changes_even_after_renaming(self):
        trial = self.trial
        with TemporaryDirectory() as folder:
            paths = []
            for i, lang in enumerate((None, "en", "ru", "mixed")):
                row = dict(self.make_result(), attempt=str(i) * 32)
                if lang:
                    row["interfaceLanguage"] = lang
                path = Path(folder) / f"response-{i}.json"
                path.write_text(json.dumps(row), encoding="utf-8")
                paths.append(path)
            groups, copies = collect_results(paths + paths, trial)
            self.assertEqual((len(groups), copies), (4, 4))
            report = "\n".join(render_report(trial, self.predictions, groups, {}, copies))
            for label in ("Язык интерфейса не указан", "Русский интерфейс",
                          "Английский интерфейс", "Смена языка во время пробы"):
                self.assertEqual(report.count(label), 1)
            other = Path(folder) / "copy.json"
            other.write_text(json.dumps(dict(row, interfaceLanguage="ru")), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "идентификатор прохождения"):
                collect_results(paths + [other], trial)
            for tag in ("", "RU", None, True, [], "en-ru"):
                with self.assertRaisesRegex(ValueError, "метка языка"):
                    check_result(dict(row, interfaceLanguage=tag), trial)

    def test_short_trial_reuses_clips_and_keeps_results_separate(self):
        trial, predictions = load_listening_material(study="time")
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 4)
        self.assertEqual(len(trial["audio"]), 6)
        result = self.make_result(trial)
        answers, ratings = check_result(result, trial)
        self.assertEqual(len(answers), 8)
        self.assertEqual(len(ratings), 4)
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(result, self.trial)
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(self.make_result(), trial)

    def test_report_counts_errors_by_direction_and_votes_by_metric(self):
        result = self.make_result()
        result["answers"][0]["answer"] = result["answers"][1]["played"]
        result["answers"][1]["plays"] = 2
        checked = check_result(result, self.trial)
        groups = {("synthetic", self.trial["audioSet"], "Мягкость", False, None): [checked]}
        report = "\n".join(render_report(self.trial, self.predictions, groups, set(), 0))
        self.assertIn("| `и тиа ки` | `ии ки` | сохраняется | 1/1 | 0/1 | 0/2 | 1/2 |", report)
        self.assertIn("| `а ки лам` | `а ки лим` | сохраняется | 0/1 | 0/1 | 2/2 | 0/2 |", report)
        self.assertIn("| 5 / 4 · 1 / 0 / 0 | 3 / 4 · 0 / 0 / 1 |", report)

    def test_rejects_incomplete_repeated_and_invalid_answers(self):
        result = self.make_result()
        for entry, field, value in (
            ("answers", "plays", 0),
            ("answers", "answer", "неизвестная фраза"),
            ("preference", "primary", True),
            ("preference", "rating", 6),
        ):
            with self.subTest(field=field):
                invalid = deepcopy(result)
                invalid[entry][0][field] = value
                with self.assertRaises(ValueError):
                    check_result(invalid, self.trial)
        missing = deepcopy(result)
        missing["answers"].pop()
        with self.assertRaisesRegex(ValueError, "пропущенные"):
            check_result(missing, self.trial)
        result["preference"][0] = result["preference"][1]
        with self.assertRaisesRegex(ValueError, "повторный"):
            check_result(result, self.trial)

    def test_love_trial_compares_tenses_and_rates_equal_meanings(self):
        trial, predictions = load_listening_material(study="love")
        self.assertEqual(list(predictions.values()), ["теряется", "сохраняется"])
        self.assertEqual(len(trial["audio"]), 4)
        self.assertEqual([pair["phrases"] for pair in trial["pairs"]],
                         [["и мил о", "и мил ло о"], ["и мил ас о", "и мил ло ас о"]])
        self.assertEqual([pair["phrases"] for pair in trial["preference"]],
                         [["и мил о", "и мил ас о"], ["и мил ло о", "и мил ло ас о"]])
        result = self.make_result(trial)
        answers, ratings = check_result(result, trial)
        self.assertEqual((len(answers), len(ratings)), (4, 4))
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(result, load_listening_material(study="time")[0])

    def test_dialogue_trial_records_meaning_choices_as_phrase_ids(self):
        trial, predictions = load_listening_material(study="dialogue")
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 7)
        self.assertEqual(len(trial["audio"]), 17)
        meanings = trial["pairs"][0]["meanings"]
        self.assertEqual(meanings, ["Только ты дашь мне воду.", "Ты дашь мне только воду."])
        result = self.make_result(trial)
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (14, 8))
        groups = {("synthetic", trial["audioSet"], "Мягкость", True, None): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn(f"({meanings[0]})", report)
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(result, self.trial)

    def test_invitation_trial_tracks_which_variant_was_heard_first(self):
        trial, predictions = load_listening_material(study="invitation")
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 2)
        self.assertEqual(len(trial["audio"]), 5)
        self.assertEqual([pair["id"] for pair in trial["preference"]], ["length", "order"])
        result = self.make_result(trial)
        legacy = check_result(deepcopy(result), trial)
        for index, rating in enumerate(result["preference"]):
            rating["heardFirst"] = index % 2 == 1
        result["preference"].reverse()
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (4, 4))
        groups = {("synthetic", trial["audioSet"], "Мягкость", True, None): [checked, legacy]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        length_row = next(line for line in report.splitlines() if line.startswith("| Частица времени |"))
        self.assertTrue(length_row.endswith(" | 0 / 1 |"))
        result["preference"][0]["heardFirst"] = result["preference"][1]["heardFirst"]
        with self.assertRaisesRegex(ValueError, "порядок прослушивания"):
            check_result(result, trial)
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(result, load_listening_material(study="dialogue")[0])

    def test_condition_trial_reports_the_same_contrasts_with_and_without_marking(self):
        trial, predictions = load_listening_material(study="conditions")
        self.assertEqual(list(predictions.values()), ["теряется", "сохраняется"] * 2)
        self.assertEqual(len(trial["audio"]), 6)
        for baseline, marked in zip(trial["pairs"][::2], trial["pairs"][1::2], strict=True):
            self.assertEqual(baseline["meanings"], marked["meanings"])
            self.assertTrue(set(baseline["phrases"]).isdisjoint(marked["phrases"]))
        result = self.make_result(trial)
        result["answers"][0]["answer"] = result["answers"][1]["played"]
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (8, 4))
        groups = {("synthetic", trial["audioSet"], "Мягкость", True, None): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("Два действия в условии", report)
        self.assertIn("| теряется | 1/1 | 0/1 |", report)
        self.assertIn("| сохраняется | 0/1 | 0/1 |", report)

    def test_modal_time_compares_the_same_choices_with_and_without_repeated_time(self):
        trial, predictions = load_listening_material(study="modal-time")
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 2)
        self.assertEqual(len(trial["audio"]), 6)
        explicit, shorter = trial["pairs"]
        self.assertEqual(explicit["meanings"], shorter["meanings"])
        self.assertTrue(set(explicit["phrases"]).isdisjoint(shorter["phrases"]))
        self.assertEqual([pair["id"] for pair in trial["preference"]], ["first", "second", "nested"])
        result = self.make_result(trial)
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (4, 6))
        groups = {("synthetic", trial["audioSet"], "Мягкость", True, None): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("Что сделать сейчас?", report)
        self.assertIn("(Есть позже и пить сейчас.)", report)
        self.assertIn("| Конец вложенного условия |", report)
        with self.assertRaisesRegex(ValueError, "другой пробе"):
            check_result(result, load_listening_material(study="conditions")[0])

    def test_group_time_reuses_short_clips_for_blind_ratings(self):
        trial, predictions = load_listening_material(study="group-time")
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 2)
        self.assertEqual(len(trial["audio"]), 8)
        choice, series, continuing = trial["preference"]
        self.assertEqual([pair["id"] for pair in (choice, series, continuing)], ["choice", "series", "continuing"])
        self.assertEqual([pair["phrases"][1] for pair in (choice, series)],
                         [pair["phrases"][0] for pair in trial["pairs"]])
        checked = check_result(self.make_result(trial), trial)
        self.assertEqual(tuple(map(len, checked)), (4, 6))
        groups = {("synthetic", trial["audioSet"], "Мягкость", True, None): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("Общее время действий", report)
        self.assertIn("Четыре действия позже", report)
        self.assertIn("(Прогуляться и вернуться сейчас, остальные три действия позже.)", report)

    def test_quantifier_trial_requires_live_recordings_and_keeps_pairs_blind(self):
        trial, predictions = load_listening_material(study="quantifiers")
        self.assertNotIn("audio", trial)
        phrases = listening_phrases(trial)
        self.assertEqual(len(phrases), 12)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 3)
        audio = dict(zip(phrases, list(self.trial["audio"].values())[:len(phrases)], strict=True))
        digest = listening_fingerprint(audio, phrases)
        result = self.make_result({**trial, "audioSet": digest})
        with self.assertRaisesRegex(ValueError, "живую запись"):
            check_result(result, trial)
        result["source"] = "human"
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (6, 6))
        groups = {("human", digest, "Мягкость", True, None): [checked]}
        with TemporaryDirectory() as folder:
            path = Path(folder) / "voice.json"
            path.write_text(json.dumps(dict(version=1, phrases=phrases, audioSet=digest, audio=audio)), encoding="utf-8")
            voices = {check_voice(path, trial)}
        report = "\n".join(render_report(trial, predictions, groups, voices, 0))
        self.assertIn("Все или кто-то?", report)
        self.assertIn("(Дерево видят не все.)", report)
        self.assertIn("| Отказ в ответ на вопрос о дереве |", report)
        self.assertIn("Идентификатор сверён", report)

    def test_affection_rates_canon_and_experiments_without_a_demo_voice(self):
        trial, predictions = load_listening_material(study="affection")
        self.assertNotIn("audio", trial)
        self.assertEqual(len(listening_phrases(trial)), 13)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 4)
        self.assertEqual((len(trial["pairs"]), len(trial["preference"])), (4, 6))
        eye = next(pair for pair in trial["pairs"] if pair["id"] == "04")
        self.assertEqual(eye["phrases"], ["пэлун, мо но.", "нулун, мо но."])
        self.assertEqual(eye["meanings"], ["Глазик, спи.", "Луночка, спи."])
        self.assertEqual(trial["preference"][3]["phrases"], ["мэли пэ, мо но.", "пэлун, мо но."])
        vowel, link = trial["preference"][-2:]
        self.assertEqual(vowel["phrases"], ["нулун, мо но.", "нулан, мо но."])
        self.assertEqual(link["phrases"], ["нулун, мо но.", "нумун, мо но."])
        result = self.make_result({**trial, "audioSet": "a" * 64})
        with self.assertRaisesRegex(ValueError, "живую запись"):
            check_result(result, trial)
        result["source"] = "human"
        result["pace"] = "natural"
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (8, 12))
        groups = {("human", result["audioSet"], "Милота", True, "natural"): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("# Луночка, спи", report)
        self.assertIn("обычный темп", report)
        self.assertIn("скорость речи отдельно не измерялась", report)
        self.assertIn("| `нулун, мо но.` | `нулан, мо но.` |", report)
        self.assertIn("| `нулун, мо но.` | `нумун, мо но.` |", report)

    def test_groups_legacy_and_current_exports_without_counting_copies(self):
        demo = self.make_result()
        old_v4 = self.make_result()
        old_v4.update(version=4, attempt="2" * 32)
        old_v4.pop("primaryLabel")
        old_v4.pop("familiarizationOrder")
        for rating in old_v4["preference"]:
            rating["softness"] = rating.pop("primary")
        legacy = deepcopy(old_v4)
        legacy.update(version=3)
        del legacy["attempt"]
        human = self.make_result()
        human.update(attempt="3" * 32, source="human", audioSet="a" * 64)
        with TemporaryDirectory() as folder:
            paths = [Path(folder) / f"{index}.json" for index in range(5)]
            for path, result in zip(paths, (demo, demo, old_v4, legacy, human), strict=True):
                path.write_text(json.dumps(result), encoding="utf-8")
            groups, copies = collect_results(paths, self.trial)
            self.assertEqual(copies, 1)
            self.assertEqual(len(groups["synthetic", demo["audioSet"], "Мягкость", False, None]), 3)
            self.assertEqual(len(groups["human", human["audioSet"], "Мягкость", False, None]), 1)
            human["attempt"] = demo["attempt"]
            paths[-1].write_text(json.dumps(human), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "разные ответы"):
                collect_results(paths, self.trial)

    def test_v5_rejects_bad_familiarization_and_wrong_rating_scale(self):
        trial, _ = load_listening_material(study="affection")
        result = self.make_result({**trial, "audioSet": "a" * 64})
        result["source"] = "human"
        check_result(result, trial)

        mutations = (
            (lambda item: item["familiarizationOrder"].pop(), "знакомства"),
            (lambda item: item["familiarizationOrder"].append(item["familiarizationOrder"][0]), "знакомства"),
            (lambda item: item.update(primaryLabel="Мягкость"), "шкале"),
        )
        for mutate, message in mutations:
            with self.subTest(message=message):
                invalid = deepcopy(result)
                mutate(invalid)
                with self.assertRaisesRegex(ValueError, message):
                    check_result(invalid, trial)

    def test_checks_voice_fingerprint_against_recording_bytes(self):
        audio = self.trial["audio"].copy()
        phrases = list(audio)
        first = phrases[0]
        prefix, encoded = audio[first].split(",", 1)
        clip = bytearray(base64.b64decode(encoded))
        clip[-1] ^= 1
        audio[first] = prefix + "," + base64.b64encode(clip).decode("ascii")
        digest = listening_fingerprint(audio, phrases)
        bundle = dict(version=1, phrases=phrases, audioSet=digest, audio=audio)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "voice.json"
            path.write_text(json.dumps(bundle), encoding="utf-8")
            self.assertEqual(check_voice(path, self.trial), (digest, None))
            bundle["audioSet"] = "b" * 64
            path.write_text(json.dumps(bundle), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "идентификатор"):
                check_voice(path, self.trial)

    def test_desire_keeps_the_verb_contrast_and_separate_training(self):
        trial, predictions = load_listening_material(study="desire")
        phrases = listening_phrases(trial)
        self.assertEqual(len(phrases), 18)
        self.assertEqual(len(trial["training"]), 6)
        self.assertNotIn("audio", trial)
        self.assertEqual(list(predictions.values()), ["теряется", "сохраняется", "сохраняется"] * 2)
        result = self.make_result({**trial, "audioSet": "e" * 64})
        result.update(source="human", pace="fast", familiarizationOrder=trial["training"])
        checked = check_result(result, trial)
        groups = {("human", result["audioSet"], "Милота", True, "fast"): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("Глагол по первому прослушиванию", report)
        self.assertIn("Услышать · пауза", report)
        self.assertNotIn("домом", report)
        with self.assertRaisesRegex(ValueError, "знакомства"):
            check_result(dict(result, familiarizationOrder=trial["training"][:-1]), trial)

    def test_locations_training_must_exclude_the_test_clips(self):
        trial, predictions = load_listening_material(study="locations")
        self.assertNotIn("audio", trial)
        phrases = listening_phrases(trial)
        self.assertEqual(len(phrases), 18)
        self.assertEqual(phrases[:6], [item["phrase"] for item in trial["training"]])
        self.assertTrue(set(phrases[:6]).isdisjoint(phrases[6:]))
        self.assertEqual(list(predictions.values()), ["теряется"] + ["сохраняется"] * 5)
        result = self.make_result({**trial, "audioSet": "e" * 64})
        result.update(source="human", pace="natural")
        # Older studies preview every tested clip. That would leak answers here.
        with self.assertRaisesRegex(ValueError, "знакомства"):
            check_result(result, trial)
        result["familiarizationOrder"] = list(reversed(trial["training"]))
        for invalid in [dict(version=4), dict(familiarizationOrder=trial["training"][:-1]),
                        dict(source="synthetic", pace=None)]:
            with self.assertRaises(ValueError):
                check_result({**result, **invalid}, trial)
        result["answers"][0]["plays"] = 2
        result["answers"][3]["answer"] = "ил."
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (12, 16))
        groups = {("human", result["audioSet"], "Милота", True, "natural"): [checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("только примеры с домом", report)
        self.assertNotIn("услышать каждую фразу", report)
        self.assertIn("| В воде · кратко | 0 | 0 | 1 | 0 |", report)
        self.assertIn("| Ниже воды · кратко | 0 | 1 | 0 | 0 |", report)
        self.assertIn("| В воде · пауза | 0 | 0 | 1 | 0 |", report)

    def test_timing_uses_all_eight_same_meaning_comparisons(self):
        for study, title, first, second in (
            ("locations", "Где камень?", "со ри ин ил.", "со ри ни ил."),
            ("desire", "Услышать или послушать?", "ми би сим мон эм?", "ми бис сим мон эм?"),
            ("water", "Хочешь воды?", "ми ил эм? малу, и ми ил.", "ми ил эм? малу, ла."),
        ):
            with self.subTest(study=study):
                self.check_pause_timing(study, title, first, second)

    def check_pause_timing(self, study, title, first, second):
        trial, _ = load_listening_material(study=study)
        phrases = listening_phrases(trial)
        audio = {phrase: pcm_fixture([0] + [900 + i] * 4 + [0]) for i, phrase in enumerate(phrases)}
        digest = listening_fingerprint(audio, phrases, "fast")
        with TemporaryDirectory() as folder:
            path = Path(folder) / "fixture.json"
            path.write_text(json.dumps(dict(version=1, phrases=phrases, pace="fast",
                                            audioSet=digest, audio=audio)), encoding="utf-8")
            timing = subprocess.check_output(
                [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                 f"--{study}", "--voice", str(path)], encoding="utf-8")
            self.assertIn(f"{title} · замер без ответов слушателей", timing)
            if study == "water":
                self.assertIn(f"| `{first}` | `{second}` | 60 / 40 | 60 / 40 |", timing)
                self.assertNotIn("Одинаковые слова", timing)
            else:
                for phrase in (first, second):
                    self.assertIn(f"| `{phrase}` | 0 / 0 / 0 | 0 / 0 / 0 |", timing)
            self.assertIn("Быстрый темп", timing)
            self.assertEqual(timing.count("| 60 / 40 | 60 / 40 | +0 / +0 / +0 |"), 8)
            self.assertNotIn("прозвищ", timing)

    def test_water_distinguishes_question_scope_and_replays(self):
        trial, predictions = load_listening_material(study="water")
        self.assertNotIn("audio", trial)
        self.assertEqual(len(listening_phrases(trial)), 22)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 8)
        self.assertEqual(trial["pairs"][1]["phrases"][0], "ми ил эм? малу, ла.")
        self.assertEqual(trial["pairs"][3]["phrases"][1], "ли ми ил эм? малу, ла.")
        result = self.make_result({**trial, "audioSet": "e" * 64})
        with self.assertRaisesRegex(ValueError, "живую запись"):
            check_result(result, trial)
        result.update(source="human", pace="fast")
        with self.assertRaisesRegex(ValueError, "знакомства"):
            check_result(result, trial)
        result["familiarizationOrder"] = trial["training"]
        perfect = check_result(deepcopy(result), trial)
        # A listener accepts both offers on hearing ла. A replay of ли
        # must not be counted as either a first-pass success or an error.
        result["answers"][7]["answer"] = result["answers"][6]["played"]
        result["answers"][3]["plays"] = 2
        result["answers"][11]["answer"] = result["answers"][10]["played"]
        result["answers"][14]["answer"] = result["answers"][15]["played"]
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (16, 16))
        groups = {("human", result["audioSet"], "Милота", True, "fast"): [perfect, checked]}
        report = "\n".join(render_report(trial, predictions, groups, set(), 0))
        self.assertIn("| `малу, ла.` | 1 | 1 | 0 | 0 | 0 |", report)
        self.assertIn("| `малу, ли.` | 1 | 0 | 0 | 0 | 1 |", report)
        self.assertIn("| `ла, малу.` | 2 | 0 | 0 | 0 | 0 |", report)
        self.assertIn("| `ли, малу.` | 1 | 0 | 0 | 1 | 0 |", report)
        self.assertNotIn("примеры с домом", report)

    def test_comfort_contrasts_scope_and_keeps_courtesy_in_both_lengths(self):
        trial, predictions = load_listening_material(study="comfort")
        phrases = listening_phrases(trial)
        self.assertNotIn("audio", trial)
        self.assertEqual(len(phrases), 12)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 6)
        self.assertEqual(trial["pairs"][-1]["phrases"], ["и ли тал вэл а эм? ла.", "и тал ли вэл а эм? ла."])
        audio = {phrase: pcm_fixture([0] + [900 + i] * 4 + [0]) for i, phrase in enumerate(phrases)}
        for pace in ("natural", "fast"):
            digest = listening_fingerprint(audio, phrases, pace)
            result = self.make_result({**trial, "audioSet": digest})
            with self.assertRaisesRegex(ValueError, "живую запись"):
                check_result(result, trial)
            result.update(source="human", pace=pace)
            checked = check_result(result, trial)
            self.assertEqual(tuple(map(len, checked)), (12, 8))
            groups = {("human", digest, "Милота", True, pace): [checked]}
            report = "\n".join(render_report(trial, predictions, groups, set(), 0))
            for pair in trial["preference"]:
                self.assertIn(f"| {pair['title']} | 1 | 0 | 0 | 0 |", report)
            with TemporaryDirectory() as folder:
                voice = Path(folder) / "voice.json"
                voice.write_text(json.dumps(dict(version=1, phrases=phrases, pace=pace,
                                                 audioSet=digest, audio=audio)), encoding="utf-8")
                command = [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                           "--comfort", "--voice", str(voice)]
                timing = subprocess.check_output(command, encoding="utf-8")
                self.assertIn("Можно тебя обнять? · замер без ответов слушателей", timing)
                self.assertEqual(timing.count("| 60 / 40 | 60 / 40 | +0 / +0 / +0 |"), 4)

    def test_echo_matches_one_listener_and_excludes_repeated_controls(self):
        trial, predictions = load_listening_material(study="echo")
        phrases = listening_phrases(trial)
        self.assertNotIn("audio", trial)
        self.assertEqual(len(phrases), 13)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 8)
        self.assertEqual(trial["primaryRating"], "Милота")
        audio = {phrase: pcm_fixture([0] + [900 + i] * 4 + [0]) for i, phrase in enumerate(phrases)}
        for pace in ("natural", "fast"):
            digest = listening_fingerprint(audio, phrases, pace)
            result = self.make_result({**trial, "audioSet": digest})
            with self.assertRaisesRegex(ValueError, "живую запись"):
                check_result(result, trial)
            result.update(source="human", pace=pace)
            self.assertEqual(len(result["familiarizationOrder"]), 13)
            result["answers"][1]["plays"] = 2  # control, outside the paired comparison
            result["answers"][2]["plays"] = 2  # short love, correct only after replay
            result["answers"][4]["answer"] = result["answers"][5]["played"]
            result["answers"][8]["plays"] = result["answers"][10]["plays"] = 2
            checked = check_result(result, trial)
            self.assertEqual(tuple(map(len, checked)), (16, 10))
            groups = {("human", digest, "Милота", True, pace): [checked]}
            report = "\n".join(render_report(trial, predictions, groups, set(), 0))
            for pair, cells in zip(trial["preference"], ["0100","0010","0001","1000","1000"], strict=True):
                self.assertIn(f"| {pair['title']} | " + " | ".join(cells) + " |", report)
            with TemporaryDirectory() as folder:
                voice = Path(folder) / "voice.json"
                bundle = dict(version=1, phrases=phrases, pace=pace, audioSet=digest, audio=audio)
                voice.write_text(json.dumps(bundle), encoding="utf-8")
                command = [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                           "--echo", "--voice", str(voice)]
                timing = subprocess.check_output(command, encoding="utf-8")
                self.assertIn("Ответ на признание · замер без ответов слушателей", timing)
                self.assertEqual(timing.count("| 60 / 40 | 60 / 40 | +0 / +0 / +0 |"), 5)
                self.assertNotIn("Только короткий", timing)

    def test_warm_turns_separate_voice_timing_from_listener_judgments(self):
        trial, predictions = load_listening_material(study="warm")
        phrases = listening_phrases(trial)
        self.assertNotIn("audio", trial)
        self.assertEqual(len(phrases), 16)
        self.assertEqual(list(predictions.values()), ["сохраняется"] * 5)
        self.assertEqual(trial["pairs"][0]["phrases"], ["и нэм. на и.", "и нэм. на имэ."])
        self.assertEqual(trial["pairs"][1]["phrases"], ["и ро тив. на имэ.", "и ро тив. на инэ."])
        self.assertEqual([p["id"] for p in trial["preference"]], ["fear", "garden", "home", "return", "hug"])
        audio = {phrase: pcm_fixture([0] + [900 + i] * 4 + [0]) for i, phrase in enumerate(phrases)}
        digest = listening_fingerprint(audio, phrases, "fast")
        result = self.make_result({**trial, "audioSet": digest})
        with self.assertRaisesRegex(ValueError, "живую запись"):
            check_result(result, trial)
        result.update(source="human", pace="fast")
        checked = check_result(result, trial)
        self.assertEqual(tuple(map(len, checked)), (10, 10))
        with TemporaryDirectory() as folder:
            voice = Path(folder) / "voice.json"
            bundle = dict(version=1, phrases=phrases, pace="fast", audioSet=digest, audio=audio)
            voice.write_text(json.dumps(bundle), encoding="utf-8")
            command = [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                       "--warm", "--voice", str(voice)]
            timing = subprocess.check_output(command, encoding="utf-8")
            self.assertIn("Мне тоже · замер без ответов слушателей", timing)
            self.assertNotIn("мэли", timing)
            self.assertEqual(timing.count("| 60 / 40 | 60 / 40 | +0 / +0 / +0 |"), 5)
            answers = Path(folder) / "results.json"
            answers.write_text(json.dumps(result), encoding="utf-8")
            report = subprocess.check_output([*command, str(answers)], encoding="utf-8")
            for label in ("быстрый темп", "Милота и приятность", "мо вэл и.", "Идентификатор сверён"):
                self.assertIn(label, report)

    def test_recording_pace_is_bound_to_fingerprint_and_study(self):
        trial, predictions = load_listening_material(study="affection")
        phrases = listening_phrases(trial)
        sample = next(iter(self.trial["audio"].values()))
        audio = {phrase: sample for phrase in phrases}
        natural = listening_fingerprint(audio, phrases, "natural")
        fast = listening_fingerprint(audio, phrases, "fast")
        self.assertNotEqual(natural, fast)
        self.assertNotEqual(natural, listening_fingerprint(audio, phrases))
        result = self.make_result({**trial, "audioSet": natural})
        with self.assertRaisesRegex(ValueError, "темп"):
            check_result({**result, "pace": "fast"}, trial)
        result["source"] = "human"
        result["pace"] = "natural"
        fast_result = deepcopy(result)
        fast_result.update(attempt="2" * 32, audioSet=fast, pace="fast")
        with TemporaryDirectory() as folder:
            folder = Path(folder)
            bundles = []
            for pace, digest in (("natural", natural), ("fast", fast)):
                path = folder / f"voice-{pace}.json"
                bundle = dict(version=1, phrases=phrases, pace=pace, audioSet=digest, audio=audio)
                path.write_text(json.dumps(bundle), encoding="utf-8")
                self.assertEqual(check_voice(path, trial), (digest, pace))
                bundles.append(path)
            paths = [folder / "natural.json", folder / "fast.json"]
            for path, data in zip(paths, (result, fast_result), strict=True):
                path.write_text(json.dumps(data), encoding="utf-8")
            groups, copies = collect_results(paths, trial)
            voices = {check_voice(path, trial) for path in bundles}
            # Metadata identifies separate modes but the underlying PCM is identical.
            rejected = subprocess.run(
                [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                 "--affection", "--voice", str(bundles[0]), "--voice", str(bundles[1]),
                 *map(str, paths)], capture_output=True, encoding="utf-8")
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("одна и та же запись", rejected.stderr)
        self.assertEqual(copies, 0)
        self.assertEqual(len(groups), 2)
        report = "\n".join(render_report(trial, predictions, groups, voices, copies))
        self.assertIn("обычный темп", report)
        self.assertIn("быстрый темп", report)
        self.assertIn("Идентификатор сверён с приложенным файлом записей.", report)


def pcm_fixture(levels, rate=1000):
    buffer = io.BytesIO()
    with wave.open(buffer, "wb") as wav:
        wav.setparams((1, 2, rate, 0, "NONE", "NONE"))
        # A 10 ms window at 44.1 kHz has 441 samples, including the odd one.
        frames = round(rate / 100)
        wav.writeframes(b"".join((struct.pack("<hh", n, -n) * ((frames + 1) // 2))[:frames * 2]
                                 for n in levels))
    return "data:audio/wav;base64," + base64.b64encode(buffer.getvalue()).decode("ascii")


class RecordingTimingTests(TestCase):
    def test_internal_quiet_run_excludes_padding_and_varies_by_threshold(self):
        for rate in (1000, 44100, 48000):
            clip = measure(pcm_fixture([0]*6 + [1000, 0, 12, 45, 1000, 0, 1000] + [0]*7, rate))
            self.assertEqual(clip.quiet_ms, (10, 20, 30))
            self.assertEqual(measure(pcm_fixture([0, 1000, 0], rate)).quiet_ms, (0, 0, 0))

    def test_padding_is_trimmed_but_internal_pause_is_preserved(self):
        for rate in (1000, 48000):
            clip = measure(pcm_fixture([0, 0, 900, 0, 0, 700, 0], rate))
            self.assertEqual(clip.file_ms, 70)
            self.assertEqual(clip.spans, (40, 40, 40))

    def test_soft_edges_are_sensitive_to_threshold(self):
        self.assertEqual(measure(pcm_fixture([0, 11, 40, 1000, 0])).spans, (30, 20, 10))
        with self.assertRaisesRegex(ValueError, "тишина"):
            measure(pcm_fixture([0, 0, 0]))

    def test_identical_audio_cannot_pass_as_two_phrases_or_two_paces(self):
        clip = pcm_fixture([0, 1000, 0])
        for voices in ({"a": {"A": clip, "B": clip}},
                       {"natural": {"A": clip}, "fast": {"A": clip}}):
            with self.assertRaisesRegex(ValueError, "одна и та же запись"):
                measure_sets(voices)

    def test_timing_without_ratings_excludes_both_sound_controls(self):
        trial, _ = load_listening_material(study="affection")
        phrases = listening_phrases(trial)
        audio = {phrase: pcm_fixture([0] + [900 + i] * (5 if phrase.startswith("мэли ") else 3) + [0])
                 for i, phrase in enumerate(phrases)}
        digest = listening_fingerprint(audio, phrases, "natural")
        bundle = dict(version=1, phrases=phrases, pace="natural", audioSet=digest, audio=audio)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "voice.json"
            path.write_text(json.dumps(bundle), encoding="utf-8")
            command = [sys.executable, "-X", "utf8", str(Path(__file__).with_name("report_listening.py")),
                       "--affection", "--voice", str(path)]
            report = subprocess.check_output(command, encoding="utf-8")
            fast = Path(folder) / "fast.json"
            bundle.update(pace="fast", audioSet=listening_fingerprint(audio, phrases, "fast"))
            fast.write_text(json.dumps(bundle), encoding="utf-8")
            duplicate = subprocess.run([*command, "--voice", str(fast)],
                                       capture_output=True, encoding="utf-8")
            self.assertNotEqual(duplicate.returncode, 0)
            self.assertIn("одна и та же запись", duplicate.stderr)
        self.assertIn("без ответов слушателей", report)
        self.assertEqual(report.count("| 70 / 50 | 50 / 30 | +20 / +20 / +20 |"), 4)
        self.assertNotIn("нулан", report)
        self.assertNotIn("нумун", report)
