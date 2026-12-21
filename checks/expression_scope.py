"""EXPR · read the scope of source, degree, negation and question explicitly."""
import argparse
from dataclasses import dataclass
from itertools import product

from expression import LIMIT, STRENGTH, Node, parse, require, say, words
from expression_persons import PEOPLE, normalize_word

QUESTIONS = {"эм": None, "лам": "ла", "лим": "ли"}
CONFIDENCE = ("тэпо", "ра")
INTENSITY = ("нэм", "мэу", "мэло", "ми")
MODES = (*CONFIDENCE, *INTENSITY, "рис", "та", "ро", "мэти", "тим", "мит")


@dataclass(frozen=True)
class Layer:
    who: str
    operator: str
    time: str = ""
    negative: bool = False
    confidence: str = ""
    intensity: str = ""
    continuing: bool = False
    view: str = ""


def extract(node):
    """Outer to inner. A source may introduce a statement, never a truth value."""
    layers = []
    while node.kind in ("source", "stance"):
        if node.kind == "source":
            layers.append(Layer(*node.fields, "мэн"))
        else:
            p, neg, v, t, ongoing, level, view = node.fields
            require(v in MODES and (not level or v in (*CONFIDENCE, *INTENSITY)))
            layers.append(Layer(p, v, t, bool(neg), level if v in CONFIDENCE else "",
                                level if v in INTENSITY else "", bool(ongoing), view))
        node, = node.children
    require(layers and node.kind == "action")
    return tuple(layers), node


@dataclass(frozen=True)
class Message:
    thought: Node
    question: str

    def render(self):
        return words(say(self.thought), self.question)

    def answer(self, truth):
        """Truth is of the complete proposition. No answer inferred from bias."""
        require(self.question in QUESTIONS)
        if truth is None:
            return None
        require(type(truth) is bool)
        return "ла" if truth else "ли"


def read(text):
    require(isinstance(text, str) and 0 < len(text) <= 2048)
    tokens = [normalize_word(w) for w in text.split()]
    require(0 < len(tokens) <= LIMIT)
    question = tokens.pop() if tokens[-1] in QUESTIONS else ""
    body = " ".join(tokens)
    thought = parse(body)
    require(say(thought) == body and not (question and thought.kind == "source"))
    extract(thought)
    return Message(thought, question)


def matrix():
    count = 0
    for p, q, src, conf, force, outer, inner, bias in product(
            PEOPLE, PEOPLE, ("о", "у"), STRENGTH, STRENGTH, ("", "ли"), ("", "ли"), ("", *QUESTIONS)):
        # No expected tree or reading is passed to the reader.
        text = words(p, outer, "тэпо", conf, "тэ мэн", src, "тэ", q,
                     "нэм", force, "тэ и", inner, "ки лу эт эт эт", bias)
        msg = read(text)
        expected = (Layer(p, "тэпо", negative=bool(outer), confidence=conf),
                    Layer(src, "мэн"), Layer(q, "нэм", intensity=force))
        if (msg.render() != text or msg.question != bias
                or extract(msg.thought) != (expected, Node("action", ("и", inner, "ки", "лу")))):
            raise ValueError(text)
        count += 1
    return count


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description="Слои сообщения · эксперимент")
    cli.add_argument("utterance", nargs="?")
    args = cli.parse_args()
    if not args.utterance:
        print("Проверено сообщений", matrix())
    else:
        try:
            msg = read(args.utterance)
            layers, action = extract(msg.thought)
            for i, layer in enumerate(layers, 1):
                print(i, layer)
            print("Действие", say(action))
            if msg.question:
                print("Вопрос обо всём сообщении", msg.question)
        except ValueError as exc:
            cli.error(str(exc))
