"""Bilingual practice with verified alternatives for speech and writing."""
from html import escape
import json
import re
from urllib.parse import quote

import compact_speech
import endearments
import interface
import length_comparison
import lettering
import standard


CHATS = [
    ("нулун, и мил а.", "вимун, и мил а.", "вимун, на мил.",
     "Лунушка, я люблю тебя. — И я тебя, сердечко.",
     "Moonbeam, I love you. — I love you too, sweetheart."),
    ("мали, эмкуа ки лу?", "и ки лу куа тив.", "тив.",
     "Привет! Куда пойдёшь? — В сад.",
     "Hi! Where are you going? — To the garden."),
    ("мэло и эм?", "ла. а мэло и эм?", "ла. на эм?",
     "Скучаешь по мне? — Да. А ты по мне?",
     "Do you miss me? — Yes. Do you miss me too?"),
    ("эмас а нум?", "и нум нэпу.", "нэпу.",
     "Что пьёшь? — Чай.",
     "What are you drinking? — Tea."),
    ("нулун, эмас а пи?", "и пи ви вэви.", "ви вэви.",
     "Луночка, что ты видишь? — Маленького зверька.",
     "Little moon, what do you see? — A little animal."),
    ("эмас а ми?", "и ми помэр.", "помэр.",
     "Чего тебе хочется? — Леденец.",
     "What would you like? — A lollipop."),
    ("эмкуа а пунат лу?", "и пунат лу куа тунис.", "тунис.",
     "Куда ты побежишь? — На берег реки.",
     "Where will you run? — To the riverbank."),
    ("пи ло ар эм?", "ли, и пи ло ну.", "ли, ну.",
     "Ты видел солнце? — Нет, луну.",
     "Did you see the sun? — No, the moon."),
    ("эмбо а пи ло биван?", "и пи ло биван ин там.", "там.",
     "Где ты видел гитару? — В доме.",
     "Where did you see the guitar? — In the house."),
    ("эмас а ми?", "и ми мэлут.", "мэлут.",
     "Чего тебе хочется? — Утешения.",
     "What would you like? — A little comfort."),
    ("эмкуа ки лу?", "и ки лу куа супо.", "супо.",
     "Куда ты отправишься? — На остров.",
     "Where will you go? — To the island."),
    ("ми ки эм?", "ла, и ми ки ин тив.", "ла, ин тив.",
     "Хочешь погулять? — Да, в саду.",
     "Would you like to go for a walk? — Yes, in the garden."),
    ("мил и эм?", "пувалун, и мил а.", "пувалун, мил.",
     "Ты меня любишь? — Булочка, я тебя люблю.",
     "Do you love me? — Sweet bun, I love you."),
    ("арун, мэло и эм?", "вимун, и мэло а.", "вимун, мэло.",
     "Солнышко, скучаешь по мне? — Сердечко, я по тебе скучаю.",
     "Sunshine, do you miss me? — Sweetheart, I miss you."),
    ("арун, ал мэмиам куа а!", "ал мэмиам куа а!", "на мэмиам!",
     "Солнышко, добрых тебе снов! — И тебе добрых снов!",
     "Sweet dreams, sunshine! — Sweet dreams to you too!"),
    ("ми ки эм?", "ла, ила мо ки!", "ла, ила мо!",
     "Хочешь пойти пешком? — Да, пойдём вместе!",
     "Want to walk? — Yes, let's go together!"),
    ("а мо мит мэра куа и.", "и мит мэра куа а лэм ну эм?", "лэм ну эм?",
     "Расскажи мне сказку. — Про луну?",
     "Tell me a story. — About the moon?"),
    ("эмас а пи?", "пипулун, и пи ви вумипо.", "пипулун, ви вумипо.",
     "Что ты видишь? — Крольчонок, маленького котёнка.",
     "What do you see? — Bunny, a little kitten."),
    ("эмас а би?", "и би муром.", "муром.",
     "Что ты слышишь? — Мурлыканье кошки.",
     "What do you hear? — A cat’s purr."),
    ("эмас а ми?", "и ми мэбим, вумиполун.", "мэбим, вумиполун.",
     "Чего тебе хочется? — Поцелуя, котёнок.",
     "What would you like? — A kiss, Kitten."),
    ("арун, пи ну эм?", "ла. ну ри сим!", "ла. ну сим!",
     "Солнышко, видишь луну? — Да. Луна красивая!",
     "Sunshine, can you see the moon? — Yes. The moon is beautiful!"),
    ("пи коур эм?", "ла, коур ри ин тив.", "ла, коур ин тив.",
     "Видишь мастера? — Да, мастер в саду.",
     "Can you see the craftsperson? — Yes, the craftsperson is in the garden."),
    ("а мо ки куа и.", "ла. и ки куа а.", "ла. ки.",
     "Иди ко мне. — Да. Иду к тебе.", "Come over to me. — Yes. I’m coming over to you."),
    ("арун, мо роки куа и.", "ла. вимун, и роки куа а.", "ла. вимун, роки.",
     "Солнышко, вернись ко мне. — Да. Сердечко, возвращаюсь к тебе.",
     "Sunshine, come back to me. — Yes. Sweetheart, I’m coming back to you."),
    ("и тал ру куа а эм?", "ла. а тал ру куа и.", "ла. тал.",
     "Можно к тебе? — Да, можно.", "May I come over? — Yes, you may."),
    ("пувалун, и тал ки куа а эм?", "ла. а тал ки куа и, арун!", "ла. тал, арун!",
     "Булочка, можно к тебе? — Да. Можно, солнышко!",
     "Sweet bun, may I come over? — Yes. You may, Sunshine!"),
    ("эмти а вэл и?", "и вэл а мулому.", "мулому.",
     "Как ты меня обнимаешь? — Мягко.", "How do you hug me? — Gently."),
    ("арун, эмти а вэл лу и?", "и вэл лу а ратэс, вимун!", "ратэс, вимун!",
     "Солнышко, как ты меня обнимешь? — С заботой, сердечко!",
     "Sunshine, how will you hug me? — With care, Sweetheart!"),
]

TOPIC = [
    ("Mia → Lia", "эмбо а пи ло ви вэви?", "Где ты видела зверька?", "Where did you see the little animal?"),
    ("Rin → Lia", "эмас а ми?", "Чего тебе хочется?", "What would you like?"),
    ("Lia → Rin", "мэлут.", "Утешения.", "A little comfort."),
]
IMPLICIT = "ин тив."
SETTING = [
    ("Mia → Lia", "и ри ин мэпон.", "Я на рынке.", "I’m at the market."),
    ("Mia → Lia", "то ри мулом пува.", "Вот мягкая булочка.", "This is a soft bun."),
    ("Lia → Mia", "эмбо а нум нэпу? эмас а ми?", "Где ты пьёшь чай? Чего хочешь?",
     "Where are you having tea? What do you want?"),
]
MEMORY = [
    ("ила нум ло нэпу ин тив.", "Мы с тобой пили чай в саду.", "We had tea together in the garden."),
    ("ила нум ло нэпу ин мэпон.", "Мы с тобой пили чай на рынке.", "We had tea together at the market."),
    ("ила ролу нум лу нэпу ин тив эм?", "Выпьем снова чаю в саду?", "Shall we have tea in the garden again?"),
    ("лу ролу эм?", "Повторим?", "Shall we do it again?"),
    ("лэм тив, лу ролу эм?", "А в саду повторим?", "How about the garden again?"),
    ("лэм мэпон, лу ролу эм?", "А на рынке повторим?", "How about the market again?"),
    ("ла.", "Да.", "Yes."),
]
REVERSED_REPLY = "тоу. то."
INDICATE = ("и ми мулом пува. и нум нэпу ин мэпон.", "мулом пува. ин мэпон.", "то. тоу.")
THREAD = ("эмбо а ри? эмлу а ки?", "тумлу и ки. и ри ин там.", "тумлу. ин там.")
RETURN = ("и пи ло ви вэви ин тив.", "лэм вэви, тив.")


# In each conversation Mia and Lia alternate. The middle two turns
# change length, the opening question and acceptance stay the same.
EPISODES = [
    ("эмас ила нум ло ин тив?", MEMORY[0][0], "нэпу.", MEMORY[2][0],
     "Обе снова пьют чай в саду", "Both have tea in the garden again"),
    ("эмбо ила нум ло нэпу?", MEMORY[1][0], "мэпон.", "ила ролу нум лу нэпу ин мэпон эм?",
     "Обе снова пьют чай на рынке", "Both have tea at the market again"),
    ("эмас а му ло куа и?", "и му ло ил куа а.", "ил.", "а ролу му лу ил куа и эм?",
     "Лия снова даёт Мие воду", "Lia gives Mia water again"),
    ("эмас и му ло куа а?", "а му ло ил куа и.", "ил.", "и ролу му лу ил куа а эм?",
     "Мия снова даёт Лии воду", "Mia gives Lia water again"),
]


# Cross the name and the object independently. Varying the word order keeps
# the hearer from identifying the object simply by its position after a pause.
LITTLE = (
    ('арилун', 'ари', 'Назвала Звёздочкой, видит звезду', 'Calls her Star, sees a star'),
    ('арилун', 'пува', 'Назвала Звёздочкой, видит булочку', 'Calls her Star, sees a bun'),
    ('пувалун', 'ари', 'Назвала Булочкой, видит звезду', 'Calls her Sweet Bun, sees a star'),
    ('пувалун', 'пува', 'Назвала Булочкой, видит булочку', 'Calls her Sweet Bun, sees a bun'),
)


PICNIC_NAMES = [('', '', ''), ('арун', 'Солнышко', 'Sunshine'), ('вумиполун', 'Котёнок', 'Kitten')]
PICNIC_MENU = [
    ('нэпу', 'чай', 'чаю', 'some tea'),
    ('пувир', 'какао', 'какао', 'some cocoa'),
    ('пулика', 'печенье', 'печенья', 'a cookie'),
    ('вимису', 'клубнику', 'клубники', 'some strawberries'),
    ('нубон', 'сок', 'сока', 'some juice'),
    ('ви пува', 'маленькую булочку', 'маленькую булочку', 'a little bun'),
]


# The object after a second “emas” is free. A yes/no question keeps
# the whole first object, including its size.
MOCHI = [
    ('ми', 'мипуло', 'мамусу',
     'Чего хочется?', 'Моти', 'зефира', 'Тоже хочешь моти', 'А тебе чего хочется',
     'What would you like?', 'Mochi', 'a fruit marshmallow', 'Would you like mochi too', 'What would you like'),
    ('мил', 'мэриму', 'порим',
     'Что любишь?', 'Карамель', 'шоколад', 'Тоже любишь карамель', 'А ты что любишь',
     'What do you love?', 'Caramel', 'chocolate', 'Do you love caramel too', 'What do you love'),
    ('пи', 'ви пэмису', 'палуку',
     'Что видишь?', 'Маленький кекс', 'пончик', 'Тоже видишь маленький кекс', 'А ты что видишь',
     'What can you see?', 'A little cupcake', 'a doughnut', 'Can you see a little cupcake too', 'What can you see'),
    ('ву', 'пусин', 'мубипу',
     'Что ешь?', 'Вафлю', 'пудинг', 'Ты тоже ешь вафлю', 'А ты что ешь',
     'What are you eating?', 'A waffle', 'pudding', 'Are you eating a waffle too', 'What are you eating'),
    ('нум', 'нупуло', 'пубэн',
     'Что пьёшь?', 'Молочный коктейль', 'кофе', 'Тоже пьёшь молочный коктейль', 'А ты что пьёшь',
     'What are you drinking?', 'A milkshake', 'coffee', 'Are you drinking a milkshake too', 'What are you drinking'),
    ('ми', 'ви моман', 'вэрэл',
     'Что хочешь?', 'Маленькую конфету', 'вишню', 'Тоже хочешь маленькую конфету', 'А ты что хочешь',
     'What would you like?', 'A little piece of candy', 'a cherry', 'Would you like a little piece of candy too', 'What would you like'),
    ('мэло', 'мулом пува', 'пунэм',
     'По чему скучаешь?', 'По мягкой булочке', 'по пирогу', 'Тоже скучаешь по мягкой булочке', 'А ты по чему скучаешь',
     'What do you miss?', 'A soft bun', 'pie', 'Do you miss a soft bun too', 'What do you miss'),
    ('би', 'бибуку', 'муром',
     'Что слышишь?', 'Щебет птиц', 'мурлыканье', 'Тоже слышишь щебет птиц', 'А ты что слышишь',
     'What do you hear?', 'Birdsong', 'purring', 'Do you hear birdsong too', 'What do you hear'),
]


def mochi():
    for v, item, other, ru, one, two, yes, free, en, first, second, same, choose in MOCHI:
        ask = 'эмас а ' + v + '?'
        for before, after, ru_name, en_name in (
                ('', '', '', ''),
                ('восонун, ', '', 'Персик', 'Peach'),
                ('', ', вумиполун', 'котёнок', 'Kitten')):
            def question(text, name):
                if before:
                    return name + ', ' + text[:1].lower() + text[1:] + '?'
                return text + (', ' + name if after else '') + '?'

            for mode, answer, r, e in (
                    ('polar', 'ла', 'Да', 'Yes'), ('polar', 'ли', 'Нет', 'No'),
                    ('open', other, two.capitalize(), second.capitalize())):
                fixed = mode == 'polar'
                full = 'и ' + v + ' ' + item + '. ' + before + (
                    'а ' + v + ' ' + item + ' эм' if fixed else 'эмас а ' + v) + after + '?'
                short = item + '. ' + before + ('а эм' if fixed else 'эмас а') + after + '?'
                costs = [compact_speech.profile(ask + ' ' + s + ' ' + answer + '.').beats for s in (full, short)]
                yield dict(ask=ask, full=full, short=short, answer=answer + '.', mode=mode,
                           ru=ru + ' — ' + one + '. ' + question(yes if fixed else free, ru_name) + ' — ' + r + '.',
                           en=en + ' — ' + first + '. ' + question(same if fixed else choose, en_name) + ' — ' + e + '.',
                           costs=costs)


def mochi_audio():
    for scene in mochi():
        for key in ('full', 'short'):
            yield ' '.join((scene['ask'], scene[key], scene['answer']))


NEST = [
    ('мил мэлуми вумипо', 'Любишь пушистого котёнка?', 'Do you love the fluffy kitten?'),
    ('мил нумипул витупу', 'Любишь сонного хомячка?', 'Do you love the sleepy hamster?'),
    ('би бэмусу', 'Слышишь мяуканье?', 'Can you hear that meow?'),
    ('мил момос мипуло', 'Любишь сладкие моти?', 'Do you like sweet mochi?'),
    ('пи ласипо', 'Видишь бантик?', 'Can you see the bow?'),
    ('мил пувими пувир', 'Любишь тёплое какао?', 'Do you like warm cocoa?'),
    ('пи булуку', 'Видишь шарик?', 'Can you see the balloon?'),
    ('мэло бусипо бэмусу', 'Скучаешь по тихому мяуканью?', 'Do you miss that quiet meow?'),
]


def nest():
    # Keep the first question identical. Either speaker may say no without
    # negating the question that goes back to the other person.
    answers = [('ла.', 'Да.', 'Yes.'), ('ли.', 'Нет.', 'No.')]
    for tail, ru, en in NEST:
        ask = tail + ' эм?'
        for front, end, back, return_to in (
            ('', '', 'А ты?', 'How about you?'),
            ('арун, ', '', 'Солнышко, а ты?', 'Sunshine, how about you?'),
            ('', ', витупулун', 'А ты, хомячок?', 'How about you, Hammy?'),
        ):
            for first, a, one in answers:
                lead = first + ' ' + front
                full = lead + 'а ' + tail + ' эм' + end + '?'
                short = lead + 'на эм' + end + '?'
                for last, b, two in answers:
                    costs = [compact_speech.profile(' '.join((ask, line, last))).beats for line in (full, short)]
                    yield dict(ask=ask, full=full, short=short, answer=last, costs=costs,
                               ru=f'{ru} — {a} {back} — {b}', en=f'{en} — {one} {return_to} — {two}')


STROLL = [
    ('мил мэбини нэлопо', 'Любишь милого снеговика?', 'Do you love the cute snowman?'),
    ('пи павивэ пулипу', 'Видишь розовую варежку?', 'Can you see the pink mitten?'),
    ('би бимипу', 'Слышишь бубенчик?', 'Can you hear the bell?'),
    ('мэло рэнун', 'Скучаешь по санкам?', 'Do you miss the sledge?'),
    ('мил бопулу', 'Любишь мыльный пузырь?', 'Do you love the soap bubble?'),
    ('пи нибопо лубапо', 'Видишь голубого воздушного змея?', 'Can you see the light blue kite?'),
    ('ро бапуну', 'Помнишь качели?', 'Do you remember the swing?'),
    ('ми пувими понол', 'Хочешь тёплый свитер?', 'Would you like a warm jumper?'),
]


def stroll():
    negative_reply = {'мил': 'не люблю', 'пи': 'не вижу', 'би': 'не слышу', 'мэло': 'не скучаю',
                      'ро': 'не помню', 'ми': 'не хочу'}
    for tail, ru, en in STROLL:
        for front, end, ru_call, en_call in (
            ('', '', '', ''), ('арун, ', '', 'солнышко', 'sunshine'),
            ('', ', папонун', 'помпончик', 'Pompom'),
        ):
            for negative in (False, True):
                reply = 'ли.' if negative else 'ла.'
                shared = 'мэсо ли' if negative else 'мэсо'
                full = f'{front}и {shared} {tail}{end}.'
                short = f'{front}{shared}{end}.'
                ask = tail + ' эм?'
                costs = [compact_speech.profile(' '.join((ask, reply, line))).beats for line in (full, short)]
                a, b = ('Нет.', 'Я тоже ' + negative_reply[tail.split()[0]]) if negative else ('Да.', 'Я тоже')
                c, d = ('No.', 'Me neither') if negative else ('Yes.', 'Me too')
                if front:
                    b = ru_call.capitalize() + ', ' + b.lower()
                    d = en_call.capitalize() + ', ' + d.lower()
                elif end:
                    b += ', ' + ru_call
                    d += ', ' + en_call
                yield dict(ask=ask, reply=reply, full=full, short=short, costs=costs,
                           ru=f'{ru} — {a} — {b}.', en=f'{en} — {c} — {d}.')


QUALITY = [
    ('ну', 'сим', 'ариам', 'Луна красивая? — Да. И луна, и звёзды красивые.',
     'Is the moon beautiful? — Yes. Both the moon and the stars are beautiful.'),
    ('вумипо', 'мэлуми', 'витупу', 'Котёнок пушистый? — Да. И котёнок, и хомячок пушистые.',
     'Is the kitten fluffy? — Yes. Both the kitten and the hamster are fluffy.'),
    ('пува', 'момос', 'мипуло', 'Булочка сладкая? — Да. И булочка, и моти сладкие.',
     'Is the bun sweet? — Yes. Both the bun and the mochi are sweet.'),
    ('нэпу', 'пувими', 'пувир', 'Чай тёплый? — Да. И чай, и какао тёплые.',
     'Is the tea warm? — Yes. Both the tea and the cocoa are warm.'),
    ('пипу', 'мэбини', 'вумипо', 'Кролик милый? — Да. И кролик, и котёнок милые.',
     'Is the rabbit cute? — Yes. Both the rabbit and the kitten are cute.'),
    ('понол', 'пувими', 'пэмом', 'Свитер тёплый? — Да. И свитер, и шапка тёплые.',
     'Is the jumper warm? — Yes. Both the jumper and the hat are warm.'),
    ('пулипу', 'павивэ', 'папон', 'Варежка розовая? — Да. И варежка, и помпон розовые.',
     'Is the mitten pink? — Yes. Both the mitten and the pompom are pink.'),
    ('нэлопо', 'мэбини', 'вумипо', 'Снеговик милый? — Да. И снеговик, и котёнок милые.',
     'Is the snowman cute? — Yes. Both the snowman and the kitten are cute.'),
    ('пулипу', 'павивэ', 'ласипо', 'Варежка розовая? — Да. И варежка, и бантик розовые.',
     'Is the mitten pink? — Yes. Both the mitten and the bow are pink.'),
    ('нэлопо', 'мэбини', 'пипу', 'Снеговик милый? — Да. И снеговик, и кролик милые.',
     'Is the snowman cute? — Yes. Both the snowman and the rabbit are cute.'),
]


def quality():
    for first, prop, other, ru, en in QUALITY:
        ask = f'{first} ри {prop} эм?'
        full = f'ла. {first} ри {prop} на {other} ри {prop}.'
        short = f'ла. {first} {prop} {other} {prop}.'
        yield dict(ask=ask, full=full, short=short, ru=ru, en=en,
                   costs=[compact_speech.profile(ask + ' ' + line).beats for line in (full, short)])


ONE_OBJECT = [
    ('и', 'пи', 'би', 'мэлуми вумипо', 'Я вижу и слышу пушистого котёнка.',
     'I can see and hear the fluffy kitten.'),
    ('о', 'би', 'бис', 'мэли мон', 'Она слышит дорогой ей голос и прислушивается к нему.',
     'She hears a voice dear to her and listens to it.'),
    ('ила', 'пи', 'мил', 'мэмуни там', 'Мы с тобой видим и любим уютный дом.',
     'You and I see the cosy house and love it.'),
    ('и', 'би', 'ро', 'бусипо бэмусу', 'Я слышу и помню тихое мяуканье.',
     'I hear and remember the quiet meow.'),
    ('и', 'пи', 'ро', 'нибопо булуку', 'Я вижу и помню голубой шарик.',
     'I see and remember the light blue balloon.'),
    ('ила', 'ро', 'мэло', 'тив', 'Мы с тобой помним сад и скучаем по нему.',
     'You and I remember the garden and miss it.'),
    ('и', 'пи', 'би', 'бинопо', 'Я вижу и слышу попугая.', 'I can see and hear the parrot.'),
    ('и', 'пи', 'мэло', 'ну', 'Я вижу луну и скучаю по ней.', 'I see the moon and miss it.'),
]


def one_object():
    for who, first, second, obj, ru, en in ONE_OBJECT:
        full = f'{who} тэ {first} на {second} эт {obj}.'
        short = f'{who} {first} {second} {obj}.'
        yield dict(full=full, short=short, ru=ru, en=en,
                   costs=[compact_speech.profile(line).beats for line in (full, short)])


MUTUAL = [
    ('ила пи наа на би наа.', 'ила пи би наа.',
     'Мы с тобой видим и слышим друг друга.', 'We can see and hear each other.'),
    ('арун, ила бис наа на мил наа!', 'арун, ила бис мил наа!',
     'Солнышко, мы с тобой слушаем и любим друг друга!', 'Sunshine, we listen to each other and love each other!'),
    ('ила би ло наа на пи лу наа.', 'ила би ло пи лу наа.',
     'Мы слышали друг друга и увидим друг друга.', 'We heard each other and will see each other.'),
    ('ила би наа на бис наа.', 'ила би бис наа.',
     'Мы слышим друг друга и прислушиваемся друг к другу.', 'We hear each other and listen to each other.'),
]


def mutual():
    for full, short, ru, en in MUTUAL:
        yield dict(full=full, short=short, ru=ru, en=en,
                   costs=[compact_speech.profile(line).beats for line in (full, short)])


def exchange_audio(rows):
    for row in rows:
        for key in ('full', 'short'):
            yield ' '.join(filter(None, (row.get('ask'), row.get('reply'), row[key], row.get('answer'))))


RAIN = [
    ('пи випику', 'вижу светлячка', 'can see a firefly'),
    ('пи ви вуруку', 'вижу маленького ежа', 'can see a little hedgehog'),
    ('би бэнупу', 'слышу шелест листьев', 'can hear leaves rustling'),
    ('мил нупику', 'люблю мелкий дождик', 'love a light drizzle'),
    ('ми мунису', 'хочу мягкую игрушку', 'want a plush toy'),
    ('бис бибуку', 'слушаю щебет птиц', 'am listening to the birds chirping'),
    ('пи нэвуку', 'вижу радугу', 'can see a rainbow'),
    ('ми пунилу', 'хочу ночник', 'want a night light'),
]


def rain():
    for tail, ru, en in RAIN:
        for before, after, ask_ru, ask_en in (
            ('', '', 'А ты?', 'How about you?'),
            ('випикулун, ', '', 'Светлячок, а ты?', 'Firefly, how about you?'),
            ('', ', вумиполун', 'А ты, котёнок?', 'How about you, Kitten?'),
        ):
            lead = 'и ' + tail + '. ' + before
            full = lead + 'а ' + tail + ' эм' + after + '?'
            short = lead + 'а эм' + after + '?'
            for answer, yes_ru, yes_en in (('ла.', 'Да.', 'Yes.'), ('ли.', 'Нет.', 'No.')):
                costs = [compact_speech.profile(s + ' ' + answer).beats for s in (full, short)]
                yield dict(full=full, short=short, answer=answer,
                           ru='Я ' + ru + '. ' + ask_ru + ' — ' + yes_ru,
                           en='I ' + en + '. ' + ask_en + ' — ' + yes_en, costs=costs)


def rain_audio():
    for scene in rain():
        for key in ('full', 'short'):
            yield scene[key] + ' ' + scene['answer']


SHORE = [
    ('пи вимуку', 'вижу дельфина', 'can see a dolphin'),
    ('пи ви санису', 'вижу маленькую ракушку', 'can see a little seashell'),
    ('би бавипу', 'слышу лёгкий ветерок', 'can hear a gentle breeze'),
    ('мил нувэ', 'люблю море', 'love the sea'),
    ('ми ви пува', 'хочу маленькую булочку', 'want a little bun'),
    ('мэло нувэ', 'скучаю по морю', 'miss the sea'),
    ('пи повису', 'вижу закат', 'can see the sunset'),
    ('ми но', 'хочу спать', 'want to sleep'),
]

def shore():
    for tail, ru, en in SHORE:
        for host, guest, end, ru1, ru2, en1, en2 in (
            ('', '', '', 'Я ', 'Я тоже.', 'I ', 'Me too.'),
            ('арун, ', 'вимун, ', '', 'Солнышко, я ', 'Сердечко, я тоже.', 'Sunshine, I ', 'Sweetheart, me too.'),
            ('вимун, ', '', ', вумиполун', 'Сердечко, я ', 'Я тоже, котёнок.', 'Sweetheart, I ', 'Me too, Kitten.'),
        ):
            prompt = host + 'и ' + tail + '.'
            answer = guest + 'и мэсо ' + tail + end + '.'
            short = guest + 'мэсо' + end + '.'
            costs = [compact_speech.profile(prompt + ' ' + s).beats for s in (answer, short)]
            yield dict(ask=prompt, full=answer, short=short, ru=ru1+ru+'. — '+ru2,
                       en=en1+en+'. — '+en2, costs=costs)


def shore_audio():
    for scene in shore():
        for key in ('full', 'short'):
            yield scene['ask'] + ' ' + scene[key]


def picnic():
    def address(name, words):
        return name + ', ' + words if name else words

    def sentence(name, words):
        text = address(name, words)
        return text[0].upper() + text[1:]

    for name, ru, en in PICNIC_NAMES:
        for item, obj, want, english in PICNIC_MENU:
            for intent in ('choose', 'yes', 'no'):
                choice, no = intent == 'choose', intent == 'no'
                ask = address(name, 'эмас а ми?' if choice else f'ми {item} эм?')
                answer = f'и ли ми {item}, малу.' if no else f'и ми {item}, малэ.'
                brief = f'{item}, малэ.' if choice else 'ли, малу.' if no else 'ла, малэ.'
                qru = sentence(ru, 'чего тебе хочется?' if choice else f'хочешь {want}?')
                qen = sentence(en, 'what would you like?' if choice else f'would you like {english}?')
                aru = sentence('', obj + ', пожалуйста.') if choice else 'Нет, спасибо.' if no else 'Да, пожалуйста.'
                aen = sentence('', english + ', please.') if choice else 'No, thank you.' if no else 'Yes, please.'
                costs = [compact_speech.profile(ask + ' ' + s).beats for s in (answer, brief)]
                yield dict(name=name, item=item, intent=intent, ask=ask, full=answer, short=brief,
                           ru=qru+' — '+aru, en=qen+' — '+aen, costs=costs)


def picnic_audio():
    for scene in picnic():
        for key in ('full', 'short'):
            yield scene['ask'] + ' ' + scene[key]


def little_audio():
    def phrase(name, noun, first, full):
        what = ('и пи ' if full else '') + 'ви ' + noun
        parts = (name, what) if first else (what, name)
        return 'эмас а пи? ' + ', '.join(parts) + '.'

    return [[[phrase(name, noun, first, full) for full in (True, False)]
             for name, noun, *_ in LITTLE] for first in (True, False)]


def episode_audio():
    return [(" ".join((ask, answer, full, "ла.")), " ".join((ask, brief, "лу ролу эм?", "ла.")))
            for ask, answer, brief, full, *_ in EPISODES]


def example_tables():
    source = (standard.ROOT / 'Корпус/Краткая речь.md').read_text(encoding="utf-8")
    # Later tables compare questions and replies, including a request
    # ending in a period. Those pairs need a dialogue context.
    source = source.split("## Что проверено · Coverage", 1)[0]
    rows = re.findall(r"^\| `([^`]+\.)` \| `([^`]+\.)` \| ([^|]+) \| ([^|]+) \|$", source, re.M)
    if len(rows) != 5:
        raise ValueError("Check the spoken examples")
    actions = re.findall(r"^\| \d+ \| `([^`]+\.)` \| `([^`]+\.)` \| ([^|]+) \| ([^|]+) \|$", source, re.M)
    if len(actions) != 4:
        raise ValueError("Check the shared action examples")
    return rows, actions


def examples():
    rows, actions = example_tables()
    for full, short, *_ in rows:
        if compact_speech.shorten(full) != short or compact_speech.expand(short) != full:
            raise ValueError(short)
    for full, short, *_ in actions:
        if compact_speech.shorten_actions(full) != short or compact_speech.expand_actions(short) != full:
            raise ValueError(short)
    return rows + actions


def speech_rules():
    return json.dumps(dict(clear=compact_speech.CLEAR, verbs=compact_speech.VERBS,
                           nouns=compact_speech.NOUNS, times=compact_speech.TIMES), ensure_ascii=False)


def render():
    labels = {}

    def local(ru, en):
        if labels.setdefault(ru, en) != en:
            raise ValueError(ru)
        return escape(ru)

    def spoken(s):
        return f'<span class="talk"><span class="form" data-utterance="{escape(s)}">{escape(s)}</span></span>'

    def alternatives(full, short):
        return f"""<div class="pair"><div><small>{local('Полностью', 'In full')}</small>{spoken(full)}</div>
<div class="short"><small>{local('Кратко', 'Short form')}</small>{spoken(short)}
<div class="native" aria-hidden="true">{escape(short)}</div></div></div>"""

    rows = []
    for index, (full, short, ru, en) in enumerate(examples(), 1):
        a, b = [compact_speech.profile(s).beats for s in (full, short)]
        if index == 6:
            rows.append('<h2>' + local('Несколько действий, общее время', 'Several actions in one tense') + '</h2>')
            rows.append('<p>' + local('Назови участника один раз перед «тэ». Время первого действия относится ко всей рамке. После «на» глагол начинает новое действие, а дополнение продолжает предыдущий ряд. Закрой рамку словом «эт».',
                                      'Name the subject once before “te”. The first verb sets the tense throughout the frame. After “na”, a verb starts a new action and an object continues the current list. Close the frame with “et”.') + '</p>')
        rows.append(f"""<article>
<div class="cap">0{index} <span>{local('Гласные доли', 'Vowel beats')}</span> <b>{a} → {b}</b></div>
<h3>{local(ru, en)}</h3>
{alternatives(full, short)}</article>""")

    chats = []
    for question, full, short, ru, en in CHATS:
        ask_ru, reply_ru = ru.split(" — ")
        ask_en, reply_en = en.split(" — ")
        a, b = (compact_speech.profile(s).beats for s in (full, short))
        example = quote(question + "\n" + full, safe="!'()*")
        chats.append(f"""<article class="exchange">
<div class="prompt"><h3><span class="speaker">A</span>{local(ask_ru, ask_en)}</h3>{spoken(question)}</div>
<h3><span class="speaker">B</span>{local(reply_ru, reply_en)}</h3>
{alternatives(full, short)}
<footer><div class="cap"><span>{local('Гласные доли в ответе', 'Vowel beats in the reply')}</span><b>{a} → {b}</b></div>
<a href="Письмо/Проверка.html?conversation=1#example={example}">{local('Открыть в режиме «Вдвоём» →', 'Open in Two speakers →')}</a>
</footer></article>""")
    scene = []
    for name, line, ru, en in TOPIC:
        scene.append(f'<div class="turn"><b>{name}</b><span>{local(ru, en)}</span>{spoken(line)}</div>')
    full, short = RETURN
    a, b = (compact_speech.profile(s).beats for s in RETURN)
    scene.append(f"""<div class="turn"><b>Lia → Mia</b><span>{local('Я видела зверька в саду.', 'I saw the little animal in the garden.')}</span></div>
{alternatives(full, short)}
<footer><div class="cap"><span>{local('С учётом темы', 'Including the topic')}</span><b>{a} → {b}</b></div>
<a href="Письмо/Проверка.html#topics">{local('Разобрать разговор →', 'Parse this conversation →')}</a></footer>""")
    ask, whole, pieces = THREAD
    overhead = sum(compact_speech.profile(s).beats for s in (ask, TOPIC[1][1], TOPIC[2][1]))
    a, b = [overhead + compact_speech.profile(s).beats for s in (whole, pieces)]
    turns = [("Mia → Lia", ask, "Где ты? Когда пойдёшь?", "Where are you? When will you go?"), *TOPIC[1:]]
    thread = [f'<div class="turn"><b>{name}</b><span>{local(ru, en)}</span>{spoken(line)}</div>'
              for name, line, ru, en in turns]
    thread.append(f"""<div class="turn"><b>Lia → Mia</b><span>{local('Завтра. Я дома.', 'Tomorrow. I’m at home.')}</span></div>
{alternatives(whole, pieces)}
<footer><div class="cap"><span>{local('Гласные доли во всей беседе', 'Vowel beats in the whole conversation')}</span><b>{a} → {b}</b></div>
<a href="Письмо/Проверка.html#threads">{local('Найти оба вопроса →', 'Find both questions →')}</a></footer>""")
    setting = [f'<div class="turn"><b>{name}</b><span>{local(ru, en)}</span>{spoken(line)}</div>'
               for name, line, ru, en in SETTING]
    given = sum(compact_speech.profile(line).beats for _, line, *_ in SETTING)
    labels_for_replies = [("Полностью", "In full"), ("По вопросам", "From the questions"),
                          ("С опорой на место и жест", "With the place and gesture")]
    setting.append(f'<h3>Mia → Lia · <span>{local("Хочу мягкую булочку. Пью чай на рынке.", "I want a soft bun. I’m having tea at the market.")}</span></h3>')
    for line, label in zip(INDICATE, labels_for_replies, strict=True):
        cost = given + compact_speech.profile(line).beats
        setting.append(f'<div class="turn"><span>{local(*label)}</span>{spoken(line)}<b>{cost}</b></div>')
    memory = []
    for line, ru, en in MEMORY:
        count = compact_speech.profile(line).beats
        memory.append(f'<div class="turn"><span>{local(ru, en)}</span>{spoken(line)}<b>{count}</b></div>')
    def panel(prefix, panel_id, stories, prompts):
        fields = dict(prompts, PREFIX=prefix, PANEL=panel_id)
        fields['ANSWERS'] = '\n'.join(
            f'<button type="button" value="{i}">{local(ru, en)}</button>'
            for i, (*_, ru, en) in enumerate(stories, 1))
        return re.sub(r"__(\w+)__", lambda m: fields[m[1]], interface.read('checks/paired.html'))

    events = panel('trial', 'pairTrial', EPISODES, {
        'RECALL': '{{Вспомни, кто что сделает и где.|Recall who will do what and where.}}',
        'WRITE': '{{Скажи своими словами, о чём договорились. Запиши пересказ для себя или оставь поле пустым.|Say what they agreed to do in your own words. Jot down your retelling or leave the box empty.}}',
        'CHOOSE': '{{Что произойдёт дальше?|What happens next?}}',
        'REVIEW': '{{Сравни пересказ с последним вопросом каждой пары. Первое и второе прослушивание одной истории могут давать разные результаты.|Compare your retelling with the last question in each exchange. Hearing the same story a second time can change your answer.}}',
    })
    names = panel('role', 'littleTrial', LITTLE, {
        'RECALL': '{{Вспомни прозвище и предмет.|Recall the name and the object.}}',
        'WRITE': '{{Как Лия назвала Мию? Что она видит? Запиши ответ для себя или оставь поле пустым.|What did Lia call Mia? What can she see? Write your answer or leave this blank.}}',
        'CHOOSE': '{{Какое имя и какой предмет ты услышал?|Which name and object did you hear?}}',
        'REVIEW': '{{Сравни прозвище и предмет в каждой паре. Второй раз ты уже знаешь ситуацию.|Compare the name and object in each pair. The second time, you already know the situation.}}',
    })
    # In the kitten exchange Lia answers first and Mia answers last.
    # Keep one topic and no pet names so only polarity and length vary.
    nest_rows = list(nest())
    kitten_clips = [list(exchange_audio([row])) for row in nest_rows
                    if row['ask'] == 'мил мэлуми вумипо эм?' and ',' not in row['short']]
    kitten = panel('kitten', 'kittenTrial', [
        ('Обе', 'Both'), ('Только Лия', 'Only Lia'),
        ('Только Мия', 'Only Mia'), ('Ни одна', 'Neither'),
    ], {
        'RECALL': '{{Вспомни оба ответа.|Recall both answers.}}',
        'WRITE': '{{Что ответила Лия? А Мия? Можно оставить поле пустым.|What did Lia say? And Mia? You can leave this blank.}}',
        'CHOOSE': '{{Кто любит пушистого котёнка?|Who loves the fluffy kitten?}}',
        'REVIEW': '{{Лия отвечает первой, Мия последней. Сверь оба ответа. Повторное прослушивание может помочь вспомнить беседу.|Lia answers first and Mia last. Check both answers. Hearing the same exchange again may help you remember it.}}',
    })
    # Each opening has two possible continuations. The question alone
    # cannot identify the second object.
    winter = panel('winter', 'winterTrial', [
        ('Варежка и помпон', 'Mitten and pompom'), ('Снеговик и котёнок', 'Snowman and kitten'),
        ('Варежка и бантик', 'Mitten and bow'), ('Снеговик и кролик', 'Snowman and rabbit'),
    ], {
        'RECALL': '{{Вспомни оба имени и их общий признак.|Recall both nouns and the quality they share.}}',
        'WRITE': '{{Какие два слова ты услышал в ответе? Можно записать их для себя.|Which two things did the reply mention? You can jot them down for yourself.}}',
        'CHOOSE': '{{Кого или что описали вместе?|Which pair was described?}}',
        'REVIEW': '{{С одним и тем же вопросом возможны два разных ответа. Послушай, какое слово стоит перед последним признаком.|Each question has two possible replies. Listen for the word before the last adjective.}}',
    })
    winter_clips = [list(exchange_audio([row])) for row in quality()
                    if row['ask'] in ('пулипу ри павивэ эм?', 'нэлопо ри мэбини эм?')]
    first, last = little_audio()
    pair = alternatives(*episode_audio()[0])
    template = interface.read("checks/concise.html")
    exchange = interface.read("checks/exchange.html").strip()
    for name in ('sea', 'rain', 'mochi', 'nest', 'mutual', 'stroll', 'quality', 'oneObject'):
        panel = exchange.replace('__ID__', name)
        if name in ('mutual', 'oneObject'):
            panel = panel.replace('Весь диалог в долях|Beats in the conversation', 'Доли в одной фразе|Beats in the sentence')
            panel = panel.replace('Разобрать диалог →|Check the dialogue →', 'Разобрать фразу →|Check the sentence →')
        template = template.replace('__' + name.upper() + '_PANEL__', panel)
    template = template.replace("__KITTEN_TRIAL__", kitten).replace("__WINTER_TRIAL__", winter)
    template = template.replace("__EVENT_TRIAL__", events).replace("__LITTLE_TRIAL__", names)
    page = re.sub(r"\{\{([^{}|]+)\|([^{}|]+)\}\}", lambda m: local(*m.groups()), template)
    fields = {
        'ENDEARMENTS': json.dumps(endearments.names()), 'PICNIC': json.dumps(list(picnic())),
        'SHORE': json.dumps(list(shore())), 'RAIN': json.dumps(list(rain())),
        'MOCHI': json.dumps(list(mochi())),
        'NEST': json.dumps(nest_rows), 'MUTUAL': json.dumps(list(mutual())),
        'STROLL': json.dumps(list(stroll())), 'QUALITY': json.dumps(list(quality())),
        'ONE_OBJECT': json.dumps(list(one_object())),
        'KITTEN_CLIPS': json.dumps(kitten_clips), 'WINTER_CLIPS': json.dumps(winter_clips),
        'EVENT_PAIR': pair, 'TRIAL_CLIPS': json.dumps(episode_audio()),
        'NAME_FIRST': json.dumps(first), 'NAME_LAST': json.dumps(last),
        'LITTLE_EXAMPLE': alternatives(*last[2]),
        'LITTLE_LINK': quote(last[2][0].replace('? ', '?\n'), safe=''),
        'PAST': '\n'.join(memory[:2]), 'AGAIN': '\n'.join(memory[2:]),
        'SPEECH': interface.read('checks/compact_speech.js'),
        'RULES': speech_rules(),
        'SCENE': '\n'.join(scene), 'IMPLICIT': spoken(IMPLICIT),
        'THREAD': '\n'.join(thread), 'SETTING': '\n'.join(setting),
        'QUESTIONS': json.dumps([MEMORY[i][0] for i in (4, 5, 3)]),
        'ORDERS': json.dumps([INDICATE[2], REVERSED_REPLY]),
        'COST': f'{compact_speech.profile(full).beats} → {compact_speech.profile(IMPLICIT).beats}',
        'ROWS': '\n'.join(rows), 'CHATS': '\n'.join(chats), 'FONT': lettering.css(folder="Письмо/", ink=".native"),
        'SELECT': lettering.selector().replace('value="FlowNarrow"', 'value="FlowNarrow" selected'),
        'PLACES': json.dumps(length_comparison.places(), ensure_ascii=False),
        'CODEC': interface.read('checks/numerals.js'),
    }
    page = re.sub(r"__(\w+)__", lambda m: fields[m[1]], page)
    return interface.screen(page, "standard", kit=True, core=True, english_override=labels)
