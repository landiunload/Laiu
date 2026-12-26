"""Квантор в позиции объекта. Ограничиваем подсказку, не добавляем разбор."""
import json
import subprocess
import unittest

from preference_grammar import ROOT, inspect


class InputQuantifier(unittest.TestCase):
    def assert_status(self, phrases, status):
        for phrase, parsed in zip(phrases, inspect(phrases), strict=True):
            with self.subTest(phrase=phrase):
                self.assertEqual(parsed["status"], status)

    def test_reference_example_reports_scope_without_a_parse(self):
        # The shared projection omits messages and positions. Exercise the same
        # input_check → input_syntax path with the original user offsets here.
        script = """
          globalThis.window = {};
          await import('./Атлас/data.js');
          await import('./Письмо/input_trials.js');
          await import('./Письмо/input_check.js');
          await import('./Письмо/input_syntax.js');
          const stock = window.LAIU.words;
          const check = window.inputCheck.prepare(stock, window.inputTrials);
          const inspect = window.inputSyntax.prepare(stock);
          console.log(JSON.stringify(inspect(check('и пи ли ам ир'))));
        """
        run = subprocess.run(["node", "--input-type=module", "-e", script], cwd=ROOT,
                             encoding="utf-8", capture_output=True, check=True, timeout=30)
        result = json.loads(run.stdout)
        self.assertEqual(result["status"], "outside")
        self.assertIn("квантор", result["text"])
        self.assertIn("ли", result["text"])
        self.assertNotIn("перед глаголом", result["text"])
        self.assertNotIn("main", result)
        token = result["token"]
        self.assertEqual((token["word"], token["start"], token["end"]), ("ли", 5, 7))

    def test_free_object_slot_including_marked_and_embedded_forms(self):
        phrases = [f"и {verb} {mark}{neg}{quantity} ир."
                   for verb in ("пи", "би", "бис", "мил", "та", "ко")
                   for mark in ("", "ас ") for neg in ("ли ", "ли ли ")
                   for quantity in ("ам", "иам", "нэ")]
        self.assert_status(phrases + [
            "и ли пи ли ам ир", "а пи ло ка ли ам пиур эм?", "и пи ли ам ир ин тив",
            "и ми пи ли ам ир", "и та тэ а пи ли ам ир эт.", "и ли пи иам ир",
        ], "outside")

    def test_bad_positions_still_warn(self):
        self.assert_status([
            "и пи ли", "и пи ли ир", "и пи ли ам", "и пи ли ам ки", "и пи ли ам ирам",
            "и пи ли ам пиурам", "и пи ли мэви ир", "и пи ли ам иам ир", "и пи ли ам а",
            "и пи ли ам ир ло", "и пи ли ам ир ин", "и пи ли ам ир ин тив ир",
            "и пи ир ли ам ир", "и пи ас ли ам", "и пи ас ли нэ наа",
            "и ки ли ам ир", "и но ли ам ир", "и пи ли ки",
        ], "check")

    def test_known_negation_keeps_its_level(self):
        phrases = ["и ли пи ир", "и пи ас ир", "и ли лип ки", "и лип ли ки"]
        simple, marked, outer, inner = [r["signature"] for r in inspect(phrases)]
        self.assertEqual(simple["main"]["negative"], "ли")
        self.assertEqual(marked["main"]["mark"], "ас")
        self.assertEqual((outer["main"]["negative"], outer["child"]["negative"]), ("ли", None))
        self.assertEqual((inner["main"]["negative"], inner["child"]["negative"]), (None, "ли"))


if __name__ == "__main__":
    unittest.main()
