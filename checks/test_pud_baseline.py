import json
from pathlib import Path
from unittest import TestCase

from report_pud_baseline import DEFAULT_SNAPSHOT, parse_conllu, percentile, render_markdown


ROOT = Path(__file__).resolve().parents[1]


def row(token_id, form, upos):
    columns = [token_id, form, "_", upos, "_", "_", "0", "root", "0:root", "_"]
    return "\t".join(columns)


class PUDBaselineTests(TestCase):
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
