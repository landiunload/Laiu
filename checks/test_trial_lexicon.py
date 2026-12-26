"""Independent checks of the review index against the growing public sources."""
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import pud_laiu as pud
import pud_sounds as sound
import trial_lexicon as lex


class LexiconTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = lex.build(historical=True)
        cls.entries = cls.data["entries"]
        cls.rows = cls.data["rows"]
        cls.stock = pud.inventory()
        cls.terms = pud.glossary()
        cls.deck = pud.build(terms=cls.terms)
        cls.changes = pud.revisions(cls.deck)

    def test_inventory_and_senses(self):
        pools = sound.vocabularies()
        atlas = pools.pop("Атлас")
        pools["PUD"] = set(self.terms)
        self.assertEqual(set(self.entries), set().union(*pools.values()))
        pools["Атлас"] = atlas & self.entries.keys()
        self.assertEqual(pools["Атлас"], pud.EXTENSIONS)
        source = pud.TERMS.read_text(encoding="utf-8-sig").splitlines()
        for w, entry in self.entries.items():
            senses = entry["senses"]
            self.assertCountEqual([s["source"] for s in senses], [k for k in pools if w in pools[k]])
            for s in senses:
                self.assertTrue(s["gloss"] and s["ref"])
                self.assertEqual(s["status"] == "канон", s["source"] == "Атлас")
                if s["source"] == "PUD":
                    self.assertEqual(source[int(s["ref"].split(":")[-1])-1], w + "\t" + s["gloss"])
                if s["source"] == "Атлас":
                    self.assertEqual(self.stock[w]["d"], s["gloss"])
            if "root" in entry:
                self.assertIn(entry["root"], atlas | self.entries.keys())
                self.assertLess(len(entry["root"]), len(w))

    def test_no_guessing_from_an_ending(self):
        self.assertNotIn("root", self.entries["лэмун"])
        self.assertNotIn("root", self.entries["туну"])
        self.assertEqual(self.entries["вэмаивам"]["root"], "вэма")
        self.assertEqual(self.entries["вэну"]["root"], "вэн")
        self.assertEqual(self.entries["мээлэ"]["root"], "мэлэ")
        self.assertEqual(self.entries["мэмилун"]["ops"], ["ласковое обращение со связкой л"])
        self.assertEqual(self.entries["тунумам"]["ops"], ["результат", "множественное число"])
        with self.assertRaises(ValueError):
            lex.pud_base("тум", "подмена (тун + ам)", set(self.entries))

    def test_revisions_and_references(self):
        self.assertEqual(len(self.rows), len(self.deck) + len(self.changes))
        # Compare *sets of exact tokens* in each version, including deletions.
        seen = [set() for _ in self.rows]
        for w, entry in self.entries.items():
            for n in entry["refs"]:
                seen[n].add(w)
            live = [self.rows[n] for n in entry["refs"] if self.rows[n]["version"] != "архив"]
            self.assertEqual("example" in entry["flags"], bool(live or "example" in entry))
            self.assertEqual("pending" in entry["flags"], any(r["result"] == "ждёт" for r in live))
            self.assertEqual("risk" in entry["flags"], any(r["result"] in {"риск", "потеря"} for r in live))
        files = {path.name: path.read_text(encoding="utf-8-sig").splitlines()
                 for path in (pud.FORMS, pud.EDITS, pud.REVIEWS, pud.RETEST)}
        for row, tokens in zip(self.rows, seen, strict=True):
            sid = row["sid"]
            revised = row["version"] == "редакция"
            card = (self.changes if revised else self.deck)[sid]
            self.assertEqual(row["version"] == "архив", sid in self.changes and not revised)
            self.assertEqual(set(card.words) & self.entries.keys(), tokens)
            self.assertEqual(card.position, row["position"])
            if row["version"] == "архив":
                updated = self.rows[row["next"]]
                self.assertEqual((updated["sid"], updated["version"]), (sid, "редакция"))
            path, n = row["ref"].split(":")
            self.assertEqual(files[Path(path).name][int(n)-1].split("\t")[-1], card.form)
            if row["back"]:
                path, n = row["back"].split(":")
                fields = files[Path(path).name][int(n)-1].split("\t")
                self.assertEqual((fields[0], fields[2], fields[4]), (sid, card.digest, row["result"]))
            else:
                self.assertEqual(row["result"], "ждёт")

    def test_every_revision_links_to_the_latest(self):
        data = lex.build()
        rows = data["rows"]
        entries = data["entries"]
        self.assertEqual(len(rows), 1136)
        self.assertEqual(sum(row["version"] == "архив" for row in rows), 136)
        current = {c.sid: (c, status) for c, _, status, _ in pud.latest_reviews(self.deck)}
        live = [i for i, row in enumerate(rows) if row["version"] != "архив"]
        self.assertCountEqual([rows[i]["sid"] for i in live], current)
        seen = [set() for _ in rows]
        for word, entry in entries.items():
            available = [rows[n] for n in entry["refs"] if rows[n]["version"] != "архив"]
            self.assertEqual("example" in entry["flags"], bool(available or "example" in entry))
            self.assertEqual("risk" in entry["flags"], any(r["result"] in {"риск", "потеря"} for r in available))
            self.assertEqual("revised" in entry["flags"], any(r["version"] == "редакция" for r in available))
            for n in entry["refs"]:
                seen[n].add(word)
        files = {}

        def fields(ref):
            name, number = ref.rsplit(":", 1)
            if name not in files:
                files[name] = (pud.ROOT / name).read_text(encoding="utf-8-sig").splitlines()
            return files[name][int(number) - 1].split("\t")

        self.assertEqual(len({r["ref"] for r in rows}), len(rows))
        self.assertEqual(len({r["back"] for r in rows}), len(rows))
        for i, row in enumerate(rows):
            sid = row["sid"]
            source = fields(row["ref"])
            self.assertEqual(source[1 if i < 1000 else 0], sid)
            c = pud.card(row["position"], sid, source[-1], self.terms, self.stock)
            back = fields(row["back"])
            self.assertEqual((back[0], back[2], back[4]), (sid, c.digest, row["result"]))
            self.assertEqual(seen[i], set(c.words) & entries.keys())
            if row["version"] == "архив":
                self.assertGreater(row["next"], i)
                latest = rows[row["next"]]
                self.assertEqual((latest["sid"], latest["version"]), (sid, "редакция"))
            else:
                self.assertEqual((c, row["result"]), current[sid])
        self.assertEqual([r["result"] for r in rows if r["position"] == 738],
                         ["потеря", "потеря", "потеря", "ядро"])

    def test_pending_retest_does_not_inherit_a_past_reading(self):
        sid = "n12345678"
        a = pud.Card(1, sid, "а.", "first", ("а",), 0)
        b = pud.Card(1, sid, "а а.", "later", ("а", "а"), 0)
        entries = {"а": {"refs": [], "senses": []}}
        rows = lex.references(entries, {sid: a}, {sid: b}, {sid: ("потеря", "back")}, {})
        self.assertEqual(entries["а"]["refs"], [0, 1])
        self.assertEqual([r["result"] for r in rows], ["потеря", "ждёт"])
        tags = lex.classify("а", entries["а"], rows)
        self.assertIn("pending", tags)
        self.assertNotIn("risk", tags)

    def test_examples_retain_the_original_context(self):
        cache = {}

        def line(ref):
            path, i = ref.split(":")
            if path not in cache:
                cache[path] = (pud.ROOT / path).read_text(encoding="utf-8-sig").splitlines()
            return cache[path][int(i)-1]

        for w, e in self.entries.items():
            if "example" in e:
                phrase, ref = e["example"]
                self.assertIn(phrase, line(ref))
                self.assertIn(w, re.findall(pud.WORD, phrase))
            if "frame" in e:
                _, ref = self.data["grammar"][e["frame"]]
                self.assertTrue(line(ref).startswith("def " + e["frame"] + " "))
            for record in e.get("talk", []):
                self.assertEqual(line(record["back"]).split("\t")[0], record["code"])
                self.assertIn(w, re.findall(pud.WORD, line(record["ref"])))
            if "alternative" in e:
                other, ref = e["alternative"]
                self.assertIn(other, line(ref))
        self.assertEqual(self.entries["лав"]["frame"], "readRoles")
        self.assertEqual(self.entries["мику"]["alternative"][0], "вииу")

    def test_partial_readings_still_check_digests_and_ids(self):
        sid, c = next(iter(self.deck.items()))
        with tempfile.TemporaryDirectory() as tmp, patch.object(lex, "ROOT", Path(tmp)):
            path = Path(tmp) / "back.tsv"
            header = pud.BACK_HEADER.replace(" ", "\t") + "\n"
            valid = f"{sid}\tabc\t{c.digest}\tпример\tядро\tда\n"
            path.write_text(header + valid, encoding="utf-8")
            self.assertEqual(lex.readings(self.deck, path)[sid][0], "ядро")
            for bad in (valid * 2, valid.replace(sid, "n00000000"), valid.replace(c.digest, "00")):
                path.write_text(header + bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    lex.readings(self.deck, path)

    def test_distinguish_reuse_and_displacement(self):
        e = self.entries["вэну"]
        self.assertEqual({s["source"]: s["status"] for s in e["senses"]}, {"PUD": "снято", "TALK": "проба"})
        self.assertEqual([(self.rows[n]["position"], self.rows[n]["version"]) for n in e["refs"]],
                         [(751, "архив")])
        self.assertIn("shared", self.entries["пум"]["flags"])
        for left, right in (("лав", "лэмэ"), ("рукул", "тэвин")):
            self.assertIn(right, self.entries[left]["gloss"])
            self.assertIn(left, self.entries[right]["gloss"])
        self.assertNotIn("лэрин", self.entries["лэмир"].get("gloss", []))

    def test_exact_profiles_and_single_vowel_steps(self):
        combined = self.stock.keys() | self.entries.keys()
        profiles = {}
        shorter = {}
        for v in combined:
            profiles.setdefault(re.sub(r"(.)\1+", r"\1", v), set()).add(v)
            shorter[v] = {v[:i] + v[i+1:] for i, c in enumerate(v)
                          if i and c in "аэиоу" and v[i-1] == c}
        for w, e in self.entries.items():
            self.assertEqual(e["beats"], sum(c in "аэиоу" for c in w))
            key = re.sub(r"(.)\1+", r"\1", w)
            self.assertEqual(key, e.get("short", w))
            self.assertEqual(set(e.get("loss", [])), profiles[key] - {w})
            steps = {v for v in e.get("loss", []) if v in shorter[w] or w in shorter[v]}
            self.assertEqual(set(e.get("duration", [])), steps)
            if "split" in e:
                self.assertGreater(len(e["split"]), 1)
                self.assertEqual("".join(e["split"]), w)
            for original, parts in e.get("opened", []):
                self.assertIn(original, self.stock)
                self.assertIn(w, parts)
                self.assertEqual("".join(parts), original)
        self.assertIn(["сули", ["сул", "и"]], self.entries["сул"]["opened"])
        self.assertIn("пуувон", self.entries["пувон"]["duration"])

    def test_cross_source_ambiguity_with_and_without_vowel_loss(self):
        def probe(name):
            return {"senses": [{"source": name, "status": "проба", "gloss": name}]}
        words = {"ти": probe("TALK"), "тии": probe("PUD"), "тиккэ": probe("EXPR")}
        lex.contrast(words, {"тикэ": {"d": "основа"}})
        self.assertTrue(all(w["cross"] for w in words.values()))
        self.assertEqual(words["ти"]["duration"], ["тии"])
        self.assertEqual(words["тиккэ"]["loss"], ["тикэ"])
        self.assertNotIn("duration", words["тиккэ"])

    def test_portable_output_has_no_tables_or_local_paths(self):
        data = {"text": "</script><img src=x>"}
        self.assertNotIn(data["text"], lex.render(data))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "index.html"
            self.assertEqual(path.resolve(), lex.publish_local(self.data, path))
            page = path.read_text(encoding="utf-8")
            self.assertNotIn(str(pud.ROOT), page)
            raw = page.split('id="data">', 1)[1].split("</script>", 1)[0]
            self.assertEqual(json.loads(raw), self.data)
            self.assertLess(len(self.data["labels"]), len(self.stock))
            self.assertNotIn(next(iter(self.deck.values())).form, page)
            with self.assertRaises(FileExistsError):
                lex.publish_local(self.data, path)
            with self.assertRaises(ValueError):
                lex.publish_local(self.data, path.with_suffix(".tsv"))
            with self.assertRaises(ValueError):
                lex.publish_local(self.data, lex.TEMPLATE)


if __name__ == "__main__":
    unittest.main()
