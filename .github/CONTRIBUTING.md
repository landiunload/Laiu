# Как помочь Laiu · Contributing to Laiu

Можно начать с одной фразы прямо в браузере. Пишите по-русски или по-английски.

Try one line in your browser. Feedback in English or Russian is welcome.

| Попробуйте | Try it | Поделитесь · Share |
| --- | --- | --- |
| [Послушайте разговор](https://landiunload.github.io/Laiu/Краткость.html?lang=ru#recall). Что удалось понять с первого раза? | [Listen to a conversation](https://landiunload.github.io/Laiu/Краткость.html?lang=en#recall). What did you catch on the first play? | [На слух · Listening](https://github.com/landiunload/Laiu/issues/new?template=01-feedback.yml) |
| [Прочтите фразу](https://landiunload.github.io/Laiu/Пересказ.html?lang=ru#solo). Сначала перескажите её своими словами, затем сверьтесь с ответом. | [Read a line](https://landiunload.github.io/Laiu/Пересказ.html?lang=en#solo). Retell it in your own words before checking the answer. | [Перевод · Meaning](https://github.com/landiunload/Laiu/issues/new?template=01-feedback.yml) |
| Что-то сломалось? Укажите страницу и шаги. | Something broke? Include the page and steps. | [Ошибка · Bug](https://github.com/landiunload/Laiu/issues/new?template=02-bug.yml) |
| Какой мысли трудно подобрать слова? Приведите короткий пример. | What was hard to express? Give a short example. | [Идея · Idea](https://github.com/landiunload/Laiu/issues/new?template=03-idea.yml) |

**Обсуждения открыты всем.** Достаточно номера задания и ваших слов. Не прикладывайте голосовые записи, личную переписку и тексты частных книг.

**Reports are public.** An exercise number and your own words are enough. Please leave out recordings, private conversations and book files.

## Правки · Pull requests

Начните с актуальной ветки `main`. Для нового правила покажите две фразы, которые важно различать. Сверьтесь со [стандартом](../Стандарт%20Laiu.md) и [решениями](../SYNC.md). Для сайта меняйте исходники и проверяйте обе языковые версии. В PR приведите пример, результаты и ограничения проверки.

Start from the latest `main`. For a new rule, show two lines that need distinct meanings. See the [course](https://landiunload.github.io/Laiu/?lang=en) and [project decisions in Russian](../SYNC.md). For site changes, edit the source and check both languages. In the PR, give an example, report what you tested and note any gaps.

| Из корня проекта · From the repository root | Команда · Command |
| --- | --- |
| Ссылки и аудиоматериалы · Links and listening materials | `python checks/check_docs.py` |
| Обновить сайт после правки исходников · Rebuild the site after editing its source | `python checks/release.py --site` |
| Сверить сборку · Verify the published files | `python checks/release.py --check-dir docs` |

[Все проверки · Full CI workflow](workflows/checks.yml)
