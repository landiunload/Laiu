from unittest import TestCase

from report_pud_baseline import parse_conllu, percentile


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
