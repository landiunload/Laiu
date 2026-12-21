"""EXPR experiment. A closed speech fragment, independent of the canonical parser."""
from dataclasses import dataclass, replace
import re


PEOPLE = ("и", "а", "у", "о")
CLOCKS = ("ло", "лэ", "лу")
JOINT = ("мэу", "нэм", "та", "ро", "тим", "ра")
STRENGTH = ("ааму", "ооу")
ATTITUDES = JOINT + ("мэло", "ми", "рис", "тэпо", "мэти")
ACTIONS = ("роки", "ки", "ру", "но", "вэри")
NAMES = ("лэмир", "лэрин")
LIMIT = 256


@dataclass(frozen=True)
class Node:
    kind: str
    fields: tuple[str, ...] = ()
    children: tuple["Node", ...] = ()


def attitude(who, verb, child, time="", neg="", still="", degree="", view=""):
    return Node("stance", (who, neg, verb, time, still, degree, view), (child,))


def require(condition):
    if not condition:
        raise ValueError("Неполная или неоднозначная конструкция EXPR")


class Reader:
    def __init__(self, text, names):
        require(0 < len(text) <= 2048)
        self.words = text.split()
        require(len(self.words) <= LIMIT)
        self.pos = 0
        self.names = names

    def take(self, *choices, optional=False):
        if self.pos < len(self.words) and self.words[self.pos] in choices:
            self.pos += 1
            return self.words[self.pos - 1]
        if optional:
            return ""
        raise ValueError(f"Слово {self.pos + 1}, ожидается {' / '.join(choices)}")

    def frame(self, depth):
        self.take("тэ")
        result = self.thought(depth + 1)
        self.take("эт")
        return result

    def thought(self, depth):
        require(depth <= 16)
        together = self.take("лэлэ", optional=True)
        left = self.unit(depth)
        join = self.take("на", "эна", optional=True)
        if together:
            require(join == "на")
            right = self.unit(depth)
            require(all(n.kind == "stance" and n.fields[3] == "лэ" for n in (left, right)))
            return Node("joint", (), (left, right))
        if join:
            return Node(join, (), (left, self.unit(depth)))
        return left

    def unit(self, depth):
        if self.pos < len(self.words) and self.words[self.pos] == "тэ":
            return self.frame(depth)
        if self.take("мэн", optional=True):
            return Node("source", (self.take(*PEOPLE),), (self.frame(depth),))
        name = self.take(*NAMES, optional=True)
        if name:
            require(name in self.names)
            return self.names[name]
        if self.take("то", optional=True):
            self.take("лури")
            self.take("ри")
            time = self.take(*CLOCKS)
            self.take("ри")
            return Node("ongoing", (time,))
        if self.take("тэсу", optional=True):
            who, time = self.take(*PEOPLE), self.take(*CLOCKS)
            self.take("лэмэ")
            return Node("profile", (who, time, self.take(*PEOPLE)))
        if self.take("нэпо", optional=True):
            return Node("danger")
        if self.take("ли", optional=True):
            self.take("нэпо")
            return Node("not", (), (Node("danger"),))

        who = self.take(*PEOPLE)
        if self.take("лэ", optional=True):
            x = self.take(*JOINT)
            self.take("на")
            y = self.take(*JOINT)
            require(x != y)
            child = self.frame(depth)
            return Node("joint", (), (attitude(who, x, child, "лэ"),
                                      attitude(who, y, child, "лэ")))

        neg = self.take("ли", optional=True)
        verb = self.take(*ACTIONS, *ATTITUDES, "рувэ", "лэром")
        time = self.take(*CLOCKS, optional=True)
        if verb in ACTIONS:
            event = Node("action", (who, neg, verb, time))
            if self.take("нал", optional=True):
                aspect = self.take("тэпу", "сиу")
                self.take("эн")
                base = self.frame(depth)
                require(base.kind == "action")
                return Node("like", (aspect,), (event, base))
            return event
        if verb in ("рувэ", "лэром"):
            target = self.take("роум", optional=True)
            if target:
                self.take("си")
            self.take("то")
            self.take("тэвин")
            event = Node("event")
            obj = Node("trace", (), (event,)) if target else event
            return Node("edit", (who, neg, verb, time), (obj,))

        still = self.take(verb, optional=True)
        degree = self.take(*STRENGTH, optional=True)
        if self.take("на", optional=True):
            later = self.take(*CLOCKS)
            level = self.take(*STRENGTH)
            child = self.frame(depth)
            a = attitude(who, verb, child, time, neg, still, degree)
            b = attitude(who, verb, child, later, degree=level)
            require(changing(a, b))
            return Node("на", (), (a, b))
        view = ""
        if verb == "мэти" and self.take("эн", optional=True):
            view = self.take(*CLOCKS)
        child = self.frame(depth)
        return attitude(who, verb, child, time, neg, still, degree, view)


def parse(text, names=None):
    reader = Reader(text, names or {})
    result = reader.thought(0)
    require(reader.pos == len(reader.words))
    # Bound expanded references as well as the literal input.
    full = say(result)
    require(len(full.split()) <= LIMIT and len(full) <= 2048)
    if names:
        require(parse(full) == result)
    return result


def define(text, names=None):
    """One explicit definition turn. No implicit global environment."""
    reader = Reader(text, names or {})
    name = reader.take(*NAMES)
    require(name not in reader.names)
    reader.take("ри")
    value = reader.frame(0)
    require(reader.pos == len(reader.words))
    require(parse(say(value)) == value)
    return {**reader.names, name: value}


def words(*items):
    return " ".join(filter(None, items))


def shared(a, b):
    if a.kind == b.kind == "stance" and a.children == b.children:
        who, _, x, *_ = a.fields
        y = b.fields[2]
        child, = a.children
        if (x != y and x in JOINT and y in JOINT and
                a == attitude(who, x, child, "лэ") and b == attitude(who, y, child, "лэ")):
            return who, x, y
    return None


def changing(a, b):
    if a.kind != "stance" or b.kind != "stance" or a.children != b.children:
        return None
    who, neg, verb, t, still, degree, view = a.fields
    u, level = b.fields[3], b.fields[5]
    if (verb in ("мэу", "нэм") and not (neg or still or view)
            and t and u and degree and level and t != u and degree != level
            and b == attitude(who, verb, a.children[0], u, degree=level)):
        return who, verb, t, degree, "на", u, level
    return None


def say(node, compact=False):
    f = node.fields
    kids = node.children

    def frame(child):
        return words("тэ", say(child, compact), "эт")

    def branch(child):
        # A name may expand into a coordination of its own.
        return frame(child) if child.kind in ("на", "эна", "joint") else say(child, compact)

    match node.kind:
        case "joint":
            a, b = kids
            joint = shared(a, b)
            if compact and joint:
                who, x, y = joint
                return words(who, "лэ", x, "на", y, frame(a.children[0]))
            return words("лэлэ", branch(a), "на", branch(b))
        case "на" | "эна":
            a, b = kids
            if compact and node.kind == "на" and (form := changing(a, b)):
                return words(*form, frame(a.children[0]))
            return words(branch(a), node.kind, branch(b))
        case "source":
            return words("мэн", *f, frame(kids[0]))
        case "ongoing":
            return words("то лури ри", *f, "ри")
        case "profile":
            return words("тэсу", f[0], f[1], "лэмэ", f[2])
        case "not":
            return words("ли", say(kids[0]))
        case "danger":
            return "нэпо"
        case "action":
            return words(*f)
        case "like":
            return words(say(kids[0]), "нал", *f, "эн", frame(kids[1]))
        case "edit":
            return words(*f, say(kids[0]))
        case "event":
            return "то тэвин"
        case "trace":
            return words("роум си", say(kids[0]))
        case "stance":
            return words(*f[:-1], "эн" if f[-1] else "", f[-1], frame(kids[0]))
    raise ValueError(node.kind)


def transfer(base, who, verb, time, aspect):
    """Copy the action's polarity. Only the named aspect is claimed equal."""
    require(base.kind == "action" and who in PEOPLE and verb in ACTIONS)
    require(time in CLOCKS and aspect in ("тэпу", "сиу"))
    target = replace(base, fields=(who, base.fields[1], verb, time))
    return Node("like", (aspect,), (target, base))


def patch(root, path, expected, updated):
    """Replace one occurrence, never all incoming edges to a shared node."""
    def descend(node, steps):
        if not steps:
            require(node == expected)
            return updated
        i, *rest = steps
        children = list(node.children)
        require(type(i) is int and 0 <= i < len(children))
        children[i] = descend(children[i], rest)
        return replace(node, children=tuple(children))

    result = descend(root, path)
    require(parse(say(result)) == result)
    return result


def echo(node):
    """Same pair and scene, opposite turn. Never change the grammatical time."""
    fields = tuple({"и": "а", "а": "и"}.get(w, w) for w in node.fields)
    return Node(node.kind, fields, tuple(map(echo, node.children)))


def confirm(original, question, *, same_scene):
    """Compare an explicit read-back, without inheriting unspoken material."""
    body, _, end = question.rpartition(" ")
    require(same_scene and end == "эм")
    return parse(body) == echo(original)


def graph(root):
    """Topologically ordered nodes with numbered edges. Only structure is shared."""
    rows, index = [], {}

    def visit(node):
        if node not in index:
            edges = tuple(visit(child) for child in node.children)
            index[node] = len(rows)
            rows.append((node.kind, node.fields, edges))
        return index[node]

    visit(root)
    return rows


def unfold(rows):
    require(isinstance(rows, list) and 0 < len(rows) <= LIMIT)
    nodes, sizes, depths = [], [], []
    for row in rows:
        require(isinstance(row, (tuple, list)) and len(row) == 3)
        kind, fields, edges = row
        require(isinstance(kind, str) and len(kind) <= 16)
        require(isinstance(fields, (tuple, list)) and len(fields) <= 7)
        require(all(isinstance(w, str) and len(w) <= 16 for w in fields))
        require(isinstance(edges, (tuple, list)) and len(edges) <= 2)
        require(all(type(i) is int and 0 <= i < len(nodes) for i in edges))
        sizes.append(1 + sum(sizes[i] for i in edges))
        depths.append(1 + max((depths[i] for i in edges), default=0))
        require(sizes[-1] <= LIMIT and depths[-1] <= 40)
        nodes.append(Node(kind, tuple(fields), tuple(nodes[i] for i in edges)))
    root = nodes[-1]
    require(graph(root) == [(k, tuple(f), tuple(e)) for k, f, e in rows])
    try:
        require(parse(say(root)) == root)
    except IndexError as exc:
        raise ValueError("Нет обязательного поля или связи") from exc
    return root


def costs(text):
    return len(re.findall("[аиоэу]", text)), len(text.replace(" ", ""))


if __name__ == "__main__":
    import argparse
    import json

    cli = argparse.ArgumentParser(description="EXPR · раскрыть мысль")
    cli.add_argument("-d", "--define", action="append", default=[], help="локальное определение")
    cli.add_argument("utterance")
    args = cli.parse_args()
    context = {}
    try:
        for definition in args.define:
            context = define(definition, context)
        thought = parse(args.utterance, context)
        print(json.dumps(graph(thought), ensure_ascii=False))
        for label, form in (("Полная", say(thought)), ("Краткая", say(thought, True)),
                            ("С определениями", " ".join(args.define + [args.utterance]))):
            beats, letters = costs(form)
            print(f"{label} · {beats} гласных, {letters} букв · {form}")
    except ValueError as error:
        cli.error(str(error))
