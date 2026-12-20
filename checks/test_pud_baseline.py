import json
from pathlib import Path
from unittest import TestCase

from report_pud_baseline import (
    DEFAULT_SNAPSHOT, marker_counts, parse_conllu, percentile, render_markdown,
    LANGUAGE_ORDER, render_markers, review_digest, review_rows, sentence_markers, verify_pilot,
    verify_draft,
)


ROOT = Path(__file__).resolve().parents[1]


def row(token_id, form, upos):
    columns = [token_id, form, "_", upos, "_", "_", "0", "root", "0:root", "_"]
    return "\t".join(columns)


class PUDBaselineTests(TestCase):
    def test_pilot_rejects_reordering_missing_data_and_cross_language_drift(self):
        data = {k: [dict(sent_id=f"s{i}", ud_tokens_excluding_punctuation=j)
                    for i in range(1000)] for j, k in enumerate(LANGUAGE_ORDER)}
        lines = [f"| {i+1} | `s{i}` | 0 · 1 · 2 · 3 · 4 · 5 | Проверить |" for i in range(0, 1000, 50)]
        doc = "\n### Что сохранить при переводе\n| заголовок |\n| --- |\n" + "\n".join(lines)
        verify_pilot(data, doc)
        for bad in (doc.replace(lines[0], lines[1]), doc.replace("0 · 1", "1 · 0"),
                    doc.replace(lines[-1], ""), doc.replace("Проверить", "")):
            with self.assertRaises(ValueError):
                verify_pilot(data, bad)
        data["ja"][950]["sent_id"] = "s951"
        with self.assertRaisesRegex(ValueError, "951"):
            verify_pilot(data, doc)

    def test_draft_keeps_name_punctuation_and_alignment(self):
        notes = (ROOT / "Корпус" / "Бенчмарк PUD.md").read_text(encoding="utf-8")
        rows = {k: [{}] * 100 + [dict(sent_id="n01041018", letters_numbers_marks=letters,
                                      orthographic_codepoints_nonspace=visible)]
                for k, letters, visible in zip(LANGUAGE_ORDER, (80, 74, 23, 84, 94, 42),
                                               (86, 80, 26, 88, 99, 46), strict=True)}
        verify_draft(rows, notes, 101, "n01041018")
        for pos in (0, 100, 151):
            with self.subTest(position=pos), self.assertRaisesRegex(ValueError, "pilot position"):
                verify_draft(rows, notes.replace("### Позиция 101", f"### Позиция {pos}"),
                             pos, "n01041018")
        for bad in (notes.replace("‹Mailis›", "Mailis"), notes.replace("Mailis", "M"),
                    notes.replace("74 | 23", "23 | 74"), notes + notes):
            with self.assertRaises(ValueError):
                verify_draft(rows, bad, 101, "n01041018")
        rows["ja"][-1]["sent_id"] = "other"
        with self.assertRaises(ValueError):
            verify_draft(rows, notes, 101, "n01041018")

    def test_surface_is_nfc_and_ud_multiword_rows_are_not_counted(self):
        source = "\n".join(
            [
                "# sent_id = sample-1",
                "# text = e\u0301, $ 你",
                row("1-2", "unused", "_"),
                row("1", "e\u0301", "NOUN"),
                row("2", ",", "PUNCT"),
                row("3.1", "empty", "X"),
                row("3", "$", "SYM"),
                row("4", "你", "PROPN"),
                "",
            ]
        ).encode("utf-8")

        [sentence] = parse_conllu(source, "xx")
        self.assertEqual(sentence["syntactic_words"], 4)
        self.assertEqual(sentence["ud_tokens_excluding_punctuation"], 3)
        self.assertEqual(sentence["orthographic_codepoints_nonspace"], 4)
        self.assertEqual(sentence["letters_numbers_marks"], 2)

    def test_missing_surface_text_is_rejected(self):
        source = ("# sent_id = sample-1\n" + row("1", "word", "NOUN") + "\n\n").encode()
        with self.assertRaisesRegex(ValueError, "missing # text"):
            parse_conllu(source, "xx")

    def test_percentile_interpolates_deterministically(self):
        self.assertEqual(percentile([0, 10, 20, 30], 0.25), 7.5)

    def test_published_table_matches_aggregate_snapshot(self):
        report = json.loads(DEFAULT_SNAPSHOT.read_text(encoding="utf-8"))
        table = render_markdown(report)
        documentation = (ROOT / "Корпус" / "Бенчмарк PUD.md").read_text(encoding="utf-8")
        header = "| Язык | Токены UD без пунктуации, среднее / медиана |"
        start = documentation.index(header)
        end = documentation.index("\n\n", start)
        self.assertEqual(documentation[start:end], table)

    def test_only_word_rows_mark_each_sentence_once(self):
        data = "\n".join([
            "# sent_id = a", "# text = sample",
            row("1-2", "range", "PROPN"), row("2.1", "empty", "NUM"),
            "1\tx\t_\tVERB\t_\tPolarity=Neg|Tense=Past\t0\troot\t_\t_",
            "2\ty\t_\tNOUN\t_\t_\t1\tnsubj:pass\t_\t_",
            "3\tz\t_\tVERB\t_\tVoice=Pass\t1\tacl:relcl\t_\t_",
        ]).encode()
        [sentence] = parse_conllu(data, "xx")
        self.assertEqual(sentence["markers"], {
            "negation", "passive", "time_aspect", "acl", "negation+passive",
        })
        self.assertEqual(marker_counts({"xx": [sentence]})["passive"], [0, 1])

    def test_interaction_requires_one_translation_with_both_markers(self):
        def sample(*features):
            return [{"sent_id": "a", "markers": sentence_markers(set(features))}]
        rows = {"first": sample("negation"), "second": sample("passive")}
        self.assertEqual(marker_counts(rows)["negation+passive"], [1, 0, 0])
        rows["third"] = sample("passive", "negation")
        self.assertEqual(marker_counts(rows)["negation+passive"], [0, 1, 0, 0])
        rows["third"][0]["sent_id"] = "different"
        with self.assertRaisesRegex(ValueError, "different sentence IDs"):
            marker_counts(rows)

    def test_review_index_keeps_unmarked_ids_and_omits_text(self):
        rows = {"en": [{"sent_id": sid, "markers": set(), "text": "private"}
                       for sid in ("b", "a")]}
        self.assertEqual(list(review_rows(rows)), [
            {"sent_id": "b", "markers": {"en": []}},
            {"sent_id": "a", "markers": {"en": []}},
        ])

    def test_published_markers_cover_each_id_including_zero_support(self):
        report = json.loads(DEFAULT_SNAPSHOT.read_text(encoding="utf-8"))
        for counts in report["annotation_support"].values():
            self.assertEqual(len(counts), 7)
            self.assertEqual(sum(counts), report["sentence_count_per_language"])
        documentation = (ROOT / "Корпус" / "Бенчмарк PUD.md").read_text(encoding="utf-8")
        self.assertIn(render_markers(report), documentation)

    def test_same_histogram_does_not_hide_marker_moving_to_another_id(self):
        def sample(tagged):
            return {"en": [
                {"sent_id": sid, "markers": {"passive"} if tagged == sid else set()}
                for sid in ("a", "b")
            ]}
        self.assertEqual(marker_counts(sample("a")), marker_counts(sample("b")))
        self.assertNotEqual(review_digest(sample("a")), review_digest(sample("b")))
