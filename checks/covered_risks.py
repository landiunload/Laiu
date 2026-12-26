"""Воспроизвести разметку замечаний только для текстов с покрытым словарём."""
import argparse
from collections import Counter
from hashlib import sha256

import pud_laiu as pud

ANNOTATIONS = pud.CORPUS / "pud-risk-coverage.tsv"
GUIDE = """Твоя задача — определить один главный источник сомнения по уже опубликованному замечанию к пересказу. Оцени, что поставлено под вопрос в заметке, не устанавливай причину по одной корреляции. Если несколько существенных замечаний равноправны, выбирай первое существенное. Не кодируй успехи. Категории:
слово — лексическая точность, сужение или расширение понятия, термин, оттенок отдельного слова, название профессии или титула;
роль — участник, владелец, исполнитель, местоименная отсылка, привязка свойства, связь между событиями, о чём идёт речь;
время — время, начало, завершённость, продолжение, длительность, повтор, порядок событий;
логика — охват отрицания или ограничения, модальность, предположение, возможность, достоверность, условие, причина и цель;
счёт — количество, мера, сравнение или величина, граница, точность числа;
контекст — внешнее знание, отсылка за пределы сообщения, метафора, ирония или эффект высказывания, неясный в отрыве от ситуации;
имя — форма или сохранность собственного имени, чужая запись;
прочее — замечание недостаточно ясно для выбора одной категории."""
TAGS = frozenset(line.split(" — ")[0] for line in GUIDE.splitlines()[1:])


def select(deck):
    # A form outside the Atlas must occur in the *other* genre, not just
    # another document or one of the retired versions of the current text.
    live = pud.latest_reviews(deck, through=pud.BINDING)
    known = {tag: set(pud.inventory()) for tag in "nw"}
    for c, *_ in live:
        known[c.sid[0]].update(c.words)
    other = {"n": "w", "w": "n"}
    return sorted(((c, status, note) for c, _, status, note in live
                   if known[other[c.sid[0]]].issuperset(c.words)), key=lambda row: row[0].position)


def marked(rows, path=ANNOTATIONS):
    notes = [(c, note) for c, status, note in rows if status == "риск"]
    labels = pud.read(path, "sent_id position digest note_sha256 first second")
    result = []
    for (c, note), (sid, pos, digest, text_hash, left, right) in zip(notes, labels, strict=True):
        if (c.sid, str(c.position), c.digest, sha256(note.encode()).hexdigest()) != (sid, pos, digest, text_hash):
            raise ValueError(f"Изменилась форма или замечание {sid}")
        if left not in TAGS or right not in TAGS:
            raise ValueError(f"Неизвестная метка {sid}")
        result.append((c, note, left, right))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--guide", action="store_true")
    mode.add_argument("--blind", choices=("first", "second"))
    mode.add_argument("--category", choices=sorted(TAGS) + ["разногласие"])
    opts = parser.parse_args()
    if opts.guide:
        print(GUIDE, end="")
        return
    rows = select(pud.build())
    if opts.blind:
        print("code\tnote")
        for card, result, note in rows if opts.blind == "first" else reversed(rows):
            if result == "риск":
                print(card.digest[:16], note, sep="\t")
        return
    data = marked(rows)
    print("Словарь покрыт", len(rows), "с риском", len(data))
    print("Первая разметка", dict(Counter(x for _, _, x, _ in data)))
    print("Вторая разметка", dict(Counter(y for _, _, _, y in data)))
    groups = [(c, note, a, b, a if a == b else "разногласие") for c, note, a, b in data]
    print("По совпадениям", dict(Counter(t for *_, t in groups)))
    for c, note, left, right, tag in groups:
        if tag == opts.category:
            print(c.position, c.sid, left, right, c.form, note, sep="\t")


if __name__ == "__main__":
    main()
