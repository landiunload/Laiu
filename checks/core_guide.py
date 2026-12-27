"""Learn the scope of a phrase before practising it on the thought map."""
from html import escape
import re

import expression
import expression_trial
import interface
import standard


def local_example():
    here = expression.Scene("сад", "утро", "Анна", "Май")
    there = expression.Scene("сад", "утро", "Май", "Анна")
    definition = "лэмир ри тэ и лэ мэу на нэм тэ а роки лу эт эт"
    question = "лэмир ри тэ а лэ мэу на нэм тэ и роки лу эт эт эм"
    answer = "ла"
    label = "лэмир"
    context = expression.define(definition, scene=here)
    restored = expression.hear_turn(context, there, question, answer)
    thought = expression.parse(label, restored, scene=there)
    if thought != expression.echo(expression.parse(expression_trial.CARDS[0][0])):
        raise ValueError("The speaker or the listener has changed")
    return definition, question, answer, label, expression.say(thought, True)


# The contrast is always the second graph. Pronunciation comes from the reader.
READINGS = [
    ("Я одновременно надеюсь и боюсь, что ты вернёшься.",
     "I hope and fear at the same time that you will come back.",
     "В другой фразе я боюсь, что ты не вернёшься. Общего содержания уже нет.",
     "In the other reading I fear you will not return. The two feelings now have different objects."),
    ("Я скучаю по моменту, который ещё не закончился.",
     "I miss this moment while it is still happening.",
     "Сначала укажите один и тот же момент. Смените время внутри рамки, и наблюдение уйдёт в прошлое.",
     "First agree on which moment you mean. Change the inner tense and the observation moves into the past."),
    ("Я скучаю по тому, каким я был рядом с тобой.",
     "I miss who I was when I was with you.",
     "Поменяйте внутренние местоимения, и речь пойдёт о твоём прежнем состоянии.",
     "Swap the inner pronouns and it is your former self that I miss."),
    ("Я понимаю, что опасности нет, но продолжаю её ощущать.",
     "I understand there is no danger, yet I still feel it.",
     "Повтор продлевает чувство. Если отрицание стоит перед «понимаю», исчезает уверенность в отсутствии опасности.",
     "Repetition sustains the feeling. Negating “understand” removes the claim that I know there is no danger."),
    ("Я хочу хотеть жить так, как раньше.",
     "I want to want to live the way I used to.",
     "Вложенное желание может пока не возникнуть. Соседние повторы показывают длительность одного желания.",
     "The inner wish might not exist yet. Adjacent repetitions express one continuing wish."),
    ("Я хочу изменить воспоминание о событии, сохранив само событие.",
     "I want to change my memory of an event while keeping the event itself unchanged.",
     "Уточните, о каком событии идёт речь. Во втором варианте меняется событие, а память сохраняется.",
     "Agree on one event. The second version changes the event and keeps the memory."),
    ("Из воображаемого будущего я скучаю по нынешнему мгновению.",
     "From an imagined future I miss this very moment.",
     "Проверьте отдельно, откуда я смотрю, когда чувствую тоску и когда длится момент.",
     "Check separately where I look from, when I feel the longing and when the moment unfolds."),
    ("По её словам, он почти уверен, что ты спал.",
     "According to her, he strongly suspects that you slept.",
     "Источник и тот, кто делает предположение, меняются местами. Уверенность не превращает догадку в знание.",
     "The source and the person making the inference switch places. Confidence alone cannot make a guess into knowledge."),
    ("Она очень боялась, что ты уйдёшь, а сейчас боится меньше.",
     "She was very afraid you would go, and now the fear is mild.",
     "Сравните, как меняется сила страха. Событие остаётся в будущем.",
     "Compare how the fear changes in strength. The event stays in the future."),
    ("Он будет двигаться с той же скоростью, с какой она шла.",
     "He will move as fast as she walked.",
     "Равная скорость допускает разный способ движения. Во втором варианте сравнивают сам способ.",
     "Motion can differ even at equal speed. The second version compares how they move."),
]


def precision_examples():
    from precision_speech import parse
    source = (standard.ROOT / "Корпус/Точность речи.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([^`]+\.)` \| ([^|]+) \| ([^|]+) \| \d+ \| \d+ \|$", source, re.M)
    if len(rows) != 14 or not all(parse(line) for line, *_ in rows):
        raise ValueError("Check time, source and modal scope")
    return rows


def render():
    labels = {}
    def local(ru, en):
        if ru in labels and labels[ru] != en:
            raise ValueError(ru)
        labels[ru] = en
        return escape(ru)

    def spoken(text):
        return f'<span class="talk"><span class="form" data-utterance="{escape(text)}">{escape(text)}</span></span>'

    title = local("Смысл фразы", "Meaning in context")
    content = [f'<h1>{title}</h1>', '<nav>']
    for anchor, ru, en in (('turns', 'Разговор', 'Conversation'), ('map', 'Десять мыслей', 'Ten thoughts'),
                           ('precision', 'Точность речи', 'Speaking precisely'), ('words', 'Слова', 'Vocabulary')):
        content.append(f'<a href="#{anchor}">{local(ru, en)}</a>')
    content.append('</nav>')
    def explain(ru, en):
        content.append(f'<p>{local(ru, en)}</p>')

    content.append(f'<h2 id="turns">{local("Чья очередь?", "Whose turn is it?")}</h2>')
    source = standard.SOURCE.read_text(encoding="utf-8")
    frames = re.findall(r"^\| (\d{3}) \| `([^`]+)` \| ([^|]+) \| ([^|]+) \|$", source, re.M)
    if {line for _, line, *_ in frames} != standard.FRAMES - {"ал мэмиам куа а!"}:
        raise ValueError("Check conversation examples")
    for n, line, ru, en in frames:
        content.append(f'<article><small>№ {n}</small>{spoken(line)}<p>{local(ru, en)}</p></article>')
    explain("В вопросе об объятии дождись ответа на этот вопрос. Из приглашения подойти согласие на объятие не следует.",
            "When asking for a hug, wait for an answer to that question. An invitation to come closer gives no permission to hug.")
    content.append(f'<h2 id="map">{local("Одна деталь меняет мысль", "One detail changes the meaning")}</h2>')
    explain("Сначала прочитай фразу. На карте можно потянуть за вершину, свернуть ветвь и проверить чтение без подсказки.",
            "Read the sentence first. On the map, drag a node, fold a branch or practise reading without a hint.")
    for i, (pair, (ru, en, cue, clue)) in enumerate(zip(expression_trial.CARDS, READINGS, strict=True), 1):
        tree = expression.parse(pair[0])
        short, full = (expression.say(tree, compact) for compact in (True, False))
        content.append(f'<article><small>{i:02}</small><h3>{local(ru, en)}</h3>{spoken(short)}')
        if full != short:
            content.append(f'<details><summary>{local("Полная форма", "Full form")}</summary>{spoken(full)}</details>')
        content.append(f'<p><a href="Письмо/Мысль.html?card={i}">{local("Карта мысли →", "Thought map →")}</a></p>')
        content.append(f'<details><summary>{local("Что изменилось?", "What changed?")}</summary>{spoken(pair[1])}')
        explain(cue, clue)
        foil = expression.parse(pair[1])
        mode = "" if pair[1] == expression.say(foil, True) else "&amp;full=1"
        content.append(f'<a href="Письмо/Мысль.html?card={i}&amp;side=b{mode}">{local("Сравнить на карте →", "Compare on the map →")}</a></details></article>')
    content.append(f'<h2 id="precision">{local("Точность речи", "Speaking precisely")}</h2>')
    explain("В этих примерах есть три слова из текстов для пересказа. «Киран» значит работать, «тумо» — год, «тэпоум» — предварительная оценка.",
            "These examples use three words from the reading texts. Kiran means to work, tumo means year and tepoum means a preliminary assessment.")
    for i, (line, ru, en) in enumerate(precision_examples()):
        if i in (0, 5, 8, 12):
            if i:
                content.append('</article>')
            heading, label = {
                0: ("Факт, оценка или условие?", "Fact, estimate or condition?"),
                5: ("Что продолжается?", "What continues?"),
                8: ("О каком годе речь?", "Which year?"),
                12: ("Проверь себя", "Try it yourself"),
            }[i]
            content.append(f'<article class="precision"><h3>{local(heading, label)}</h3>')
        content.append(spoken(line))
        content.append(f'<details><summary>{local("Сверить смысл", "Check the meaning")}</summary>{local(ru, en)}</details>')
        if i == 7:
            explain("Сравни последние две фразы. Повтор «тил» продлевает обязанность, повтор «киран» — работу.",
                    "Compare the last two sentences. Repeating til keeps the obligation in force. Repeating kiran keeps the work going.")
        if i == 9:
            explain("Если в разговоре всплыли два далёких года, «во» подходит к обоим. Назови год числом.",
                    "If you have discussed two distant years, vo could refer to either. Give the year in numbers.")
    content.append('</article>')
    content.append(f'<p><a href="Пересказ.html">{local("Попробовать пересказ →", "Try retelling a text →")}</a></p>')
    content.append(f'<h2 id="words">{local("Слова и границы", "Words and boundaries")}</h2>')
    paragraphs = source.split("\n\n")
    for part in ("`тум` привязан", "Пожелание обращено", "`лав` задаёт", "Время события"):
        i = next(i for i, p in enumerate(paragraphs) if p.startswith(part))
        explain(*(p.strip().replace("`", "") for p in paragraphs[i:i+2]))
    explain("В слитной речи «малэ» звучит как «ма лэ», а «лэмир» как «лэм ир». Сохрани границу между отдельными словами. Если сомневаешься, переспроси полной фразой.",
            "Without a word boundary, “male” sounds like “ma le”, and “lemir” like “lem ir”. Keep separate words distinct. When in doubt, ask again using the full sentence.")
    content.append(f'<h3>{local("Имя на один разговор", "A name for one conversation")}</h3>')
    explain("В саду Анна вводит имя мысли. Май проверяет его со своей точки зрения. Сравни, где теперь «я» и «ты».",
            "In the garden Anna gives the thought a name. Mai checks it from his point of view. Notice how “I” and “you” switch.")
    definition, question, answer, label, meaning = local_example()
    for person, person_en, line in (("Анна", "Anna", definition), ("Май", "Mai", question),
                                    ("Анна", "Anna", answer), ("Май", "Mai", label)):
        content.append(f'<article><small>{local(person, person_en)}</small>{spoken(line)}</article>')
    content.append(f'<details><summary>{local("Что сказал Май?", "What did Mai say?")}</summary>{spoken(meaning)}')
    explain("Ты одновременно надеешься и боишься, что я вернусь.",
            "You hope and fear at the same time that I will return.")
    content.append('</details>')
    explain("Без подтверждения раскрой определение. Две местные метки не входят в словарь. Проверка отдельной фразы не знает их значения. Если определений два, повтори имя в вопросе.",
            "Without confirmation, repeat the definition. The two local labels have no dictionary entries. The standalone checker cannot know their meaning. With two definitions, repeat the name in your question.")
    content.append('<dl>')
    for word, (ru, en, _) in (standard.additions() | standard.additions(precise=True)).items():
        content.append(f'<dt>{spoken(word)}</dt><dd>{local(ru, en)}</dd>')
    content.append('</dl>')
    page = f"""<!doctype html><html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>{title}</title>
<style>body{{max-width:48rem;margin:auto;padding:1.2rem 5% 4rem;font:1.06rem/1.6 system-ui}}
nav{{display:flex;flex-wrap:wrap;gap:1rem}}h1,h2{{font:normal clamp(1.9rem,5vw,3rem)/1.2 var(--display)}}
article{{padding:1.3rem;margin:1rem 0;border-radius:1rem;border:1px solid var(--line);background:var(--card)}}
small{{color:var(--copper);float:right;padding-left:1rem}}h3{{margin:0 0 .7rem;font-size:1.1rem}}
a,summary{{cursor:pointer;color:var(--green);text-underline-offset:.2rem}}.form{{font:1.23rem/1.5 Georgia,serif}}
.talk{{display:flex;gap:.5rem;align-items:center;color:var(--copper)}}details{{padding:.5rem 0}}
dl{{display:grid;grid-template-columns: auto 1fr;gap:.5rem 1rem;align-items:center}}dd{{margin:0}}</style></head>
<body><main>{''.join(content)}</main></body></html>"""
    return interface.screen(page, "standard", kit=True, core=True, english_override=labels)
