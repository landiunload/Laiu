"""Short Laiu lines for the experimental two-choice reading task."""


def pairs() -> list[tuple[str, str]]:
    """Four blocks of four. The browser assigns fonts, targets and option order.

    The shorter spelling always comes first here. Keep this selection static
    for offline use. The tests trace it to one_vowel_duration.trial_cases.
    """
    return [
        ("и ки ки.", "ии ки ки."),
        ("и тим а.", "и тим аа."),
        ("и ми но.", "ии ми но."),
        ("то ри и!", "то ри ии!"),

        ("ил ри нар эм?", "ил ри наар эм?"),
        ("у ки лулу эм?", "уу ки лулу эм?"),
        ("ну ри сим эм?", "ну ри сиим эм?"),
        ("лоло о ки эм?", "лоло оо ки эм?"),

        ("то ри ви там эм?", "то ри вии там эм?"),
        ("эмбо там сула ри?", "эмбо там сулаа ри?"),
        ("и ми тэ а ри тоу.", "и ми тэ аа ри тоу."),
        ("и ли пи ас иам ти.", "ии ли пи ас иам ти."),

        ("ли, а кэ ло ил эн и.", "ли, а кэ ло ил эн ии."),
        ("и мэу тэ а роки лу.", "и мэу тэ аа роки лу."),
        ("и би ло мон ин тив.", "ии би ло мон ин тив."),
        ("ли, там сули ри воу.", "ли, там сулии ри воу."),
    ]
