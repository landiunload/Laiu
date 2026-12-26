"""Independent examples for the closed-phrase short-form reader."""
from itertools import product
from pathlib import Path
import subprocess
import unittest

LEAN = Path(__file__).resolve().parents[1] / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"


def trials():
    expected = {}

    def add(text, output):
        if text in expected and expected[text] != output:
            raise AssertionError(f"Conflicting expectations for {text}")
        expected[text] = output

    def pair(family, short, full):
        question = full.endswith((" эм", " лам", " лим"))
        for form in (short, full):
            add(form, f"{family}|{full}")
            add(form + ("?" if question else "."), f"{family}|{full}")
            add(form + ("." if question else "?"), "reject")

    pair("phase", "у нонки ло", "у нэо ки ло")
    pair("phase", "имэ нонки ло", "имэ нэо ки ло")
    pair("phase", "у нонки ло ка", "у нэо ки ло ка")
    pair("phase", "у нонпи ло ар", "у нэо пи ло ар")
    pair("phase", "и ли рунки лу эм", "и ли ролу ки лу эм")
    pair("inside", "ирман там", "ирам ин там")
    pair("inside", "ирман тивам", "ирам ин тивам")
    pair("degree", "и ал мав", "и ри ааму ал")
    pair("degree", "имэ ал мав", "имэ ри ааму ал")
    pair("degree", "ва мав ну", "ааму ва ну")
    pair("degree", "ва мав мон", "ааму ва мон")
    pair("goal", "и ки тив", "и ки куа тив")
    pair("goal", "и роки лу тив", "и роки лу куа тив")
    pair("goal", "ила мо ки сок", "ила мо ки куа сок")
    pair("goal", "а мо ру или", "а мо ру куа или")

    # A full form is still valid when its seam would forbid shortening.
    for family, full in [
        ("phase", "и ролу ки"), ("phase", "а нэо но"),
        ("inside", "ирам ин ил"), ("inside", "ирам ин ну"),
        ("degree", "и ри ааму сим"), ("degree", "а ри ааму ал"),
        ("goal", "а мо ки куа или"),
    ]:
        add(full, f"{family}|{full}")

    # The tree can follow a time marker, but ки ти and ка ти fuse.
    for stem, place, marker in product(
        ("ки", "ру", "роки", "ки ло", "ки ло ка"), ("ти", "тив", "там"), ("", " эм", " лам", " лим")
    ):
        short, full = f"а {stem} {place}{marker}", f"а {stem} куа {place}{marker}"
        if place == "ти" and stem in ("ки", "ки ло ка"):
            add(short, "reject")
            add(full, "goal|" + full)
        else:
            pair("goal", short, full)

    for text in (
        "нонки", "рунки", "и рунки", "ирун ки", "у рунки", "и нонки", "ии нонки ло",
        "у нон ки", "у нонно", "у нонки ки", "у нонки ли", "у нонки ло лам?",
        "и ли рунмил ну", "а ролу нэо ки", "и ли рунки лу эм? ли.",
        "ирман", "ирман ну", "ирман ил", "тамман тив", "ирман там ин", "ирман там эм?",
        "ир ин там", "ирам эн там", "и ки ирман там", "и сим мав", "а ал мав", "ии ал мав",
        "и ли ал мав", "и ваа мав", "и ув лик мав", "и ал мав эм?", "и ал мав ну",
        "и лик", "и ки лик", "и ки тив там", "и ки ин тив там", "и ки ин тив", "и ки эн тив",
        "и му ил там", "и ки а", "и ки сок", "ки ло ка тив эм?", "мо ки сок", "а мо ки или",
        "а мо ки куа и", "а ки тив эм??", "и ки тив..", "И ки тив", "и  ки тив", "",
    ):
        add(text, "reject")

    # The same full statement admits two different shortening operations.
    # A one-family protocol refuses to pick one. Each single edit is reversible.
    for suffix in ("", " эм"):
        full = "у нэо ки куа тив" + suffix
        add(full, "reject")
        add("у нонки куа тив" + suffix, "phase|" + full)
        add("у нэо ки тив" + suffix, "goal|" + full)
        add("у нонки тив" + suffix, "reject")
    return expected


class InputShort(unittest.TestCase):
    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file() for m in ("ShortReading", "FinalManner")),
                         "Build Lean first (lake build)")
    def test_expansions_and_collisions(self):
        rows = trials()
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_short.lean"],
            cwd=LEAN, input="\n".join(rows) + "\n", encoding="utf-8", capture_output=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for text, line in zip(rows, result.stdout.splitlines(), strict=True):
            with self.subTest(text=text):
                self.assertEqual(line, rows[text])


if __name__ == "__main__":
    unittest.main()
