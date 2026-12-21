"""EXPR-03 · charge for definitions and read-backs before the first reuse."""
from dataclasses import dataclass, replace

from expression import LocalNames, NAMES, Scene, costs, define, echo, flip_word, hear_turn, parse, require, say


def reverse(scene):
    return replace(scene, speaker=scene.listener, listener=scene.speaker)


def readback(names, name):
    """Expand first, so that a nested name never refers to the wrong speaker."""
    value = parse(name, names, scene=names.scene)
    body = say(echo(value), True)
    if len(names.bindings) > 1:
        return f"{name} ри тэ {body} эт эм"
    return body + " эм"


def receive(names, current, replies):
    """One completed exchange per binding. No carry-over from earlier sessions."""
    require(isinstance(names, LocalNames) and isinstance(replies, (tuple, list)))
    require(1 <= len(replies) <= len(names.bindings))
    accepted = []
    for exchange in replies:
        require(type(exchange) is tuple and len(exchange) == 2)
        accepted.extend(hear_turn(names, current, *exchange).bindings)
    return LocalNames(current, tuple(accepted))


def total(turns):
    return tuple(map(sum, zip(*(costs(turn) for turn in turns), strict=True))) if turns else (0, 0)


@dataclass(frozen=True)
class Plan:
    preparation: tuple[str, ...]
    messages: tuple[str, ...]

    def cost(self, repeats):
        require(type(repeats) is int and repeats > 0)
        return tuple(base + repeats * pair
                     for base, pair in zip(total(self.preparation), total(self.messages), strict=True))

    def threshold(self, direct):
        """First positive integer with a strict advantage in both measures."""
        limits = [1]
        for setup, previous, base, price in zip(total(self.preparation), total(direct.preparation),
                                                total(direct.messages), total(self.messages), strict=True):
            if price >= base:
                return None
            limits.append(1 + (setup - previous) // (base - price))
        return max(limits)


def plans(body="и лэ мэу на нэм тэ а роки лу эт", wrapper="а ро тэ {} эт"):
    scene = Scene("сад", "утро", "Анна", "Соня")
    other = reverse(scene)
    first, second = NAMES
    first_turn = f"{first} ри тэ {body} эт"
    second_turn = f"{second} ри тэ {wrapper.format(first)} эт"
    a = define(first_turn, scene=scene)
    both = define(second_turn, a, scene=scene)
    goals = tuple(echo(parse(key, both, scene=scene)) for key in NAMES)
    direct = Plan((), tuple(say(goal, True) for goal in goals))
    yield direct
    for names, introduction in ((a, (first_turn,)), (both, (first_turn, second_turn))):
        replies = [(readback(names, k), "ла") for k, _ in names.bindings]
        received = receive(names, other, replies)
        setup = introduction + tuple(turn for exchange in replies for turn in exchange)
        # One name leaves the outer frame audible. Two let the speaker refer to either.
        message = second if names is both else wrapper.format(first)
        if names is a:
            # Flip only grammatical roles. Resolve the name solely in the receiver's scene.
            message = " ".join(map(flip_word, message.split()))
        plan = Plan(setup, (first, message))
        require(tuple(parse(text, received, scene=other) for text in plan.messages) == goals)
        yield plan


if __name__ == "__main__":
    choices = list(plans())
    for i, plan in enumerate(choices):
        print(i, "подготовка", total(plan.preparation), "две мысли", total(plan.messages),
              "порог", plan.threshold(choices[0]))
        for line in plan.preparation + plan.messages:
            print("  ", line)
