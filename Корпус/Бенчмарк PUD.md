# Корпус для сравнения длины

[[README|Laiu]] · [[Ревизия языка]]

> [!info] Зафиксированный источник
> Для контрольного сравнения выбран полный **PUD r2.19**: одни и те же 1000 предложений на английском, русском, китайском, итальянском, французском и японском. Выборка не меняется в зависимости от полученных длин.

## Состав

| Язык | Репозиторий | Фиксированный файл | SHA-256 |
| --- | --- | --- | --- |
| Английский | [UD_English-PUD](https://github.com/UniversalDependencies/UD_English-PUD/tree/b476442618b0bd52c973bbc0235205397f765f03) | `en_pud-ud-test.conllu` | `94a4ac756feac250c50630cdb49f6053e86c35361fd44b948d6fc9c4fc6bdecd` |
| Русский | [UD_Russian-PUD](https://github.com/UniversalDependencies/UD_Russian-PUD/tree/878b61922328a8cecdec890a4352de981fcae5da) | `ru_pud-ud-test.conllu` | `b2e7c253a21f6d8b9d34e1eb9a18b180cfeaea5e6b4363e8b3ff85902744418a` |
| Китайский | [UD_Chinese-PUD](https://github.com/UniversalDependencies/UD_Chinese-PUD/tree/49e46c3520fe412d6b9dc5f8fe43e65bfe423f0f) | `zh_pud-ud-test.conllu` | `57ce58185f10f22b0e14f839b33938a69fa392d565c3104f957a692919406968` |
| Итальянский | [UD_Italian-PUD](https://github.com/UniversalDependencies/UD_Italian-PUD/tree/85b341bc75e399cdaf278168fe5a9467ce8f7328) | `it_pud-ud-test.conllu` | `6bc54c5670a95d1dbcdbe8f4c4676a01a07e306d67f0a0bb295414fc1c41f525` |
| Французский | [UD_French-PUD](https://github.com/UniversalDependencies/UD_French-PUD/tree/39795fdf1dfbe2c51a8a77256c41cd97c8107b01) | `fr_pud-ud-test.conllu` | `17cede0c484aab1e659e74385cf03a05b6573bf6fa3378bb75fc87e7ef5e2fc7` |
| Японский | [UD_Japanese-PUD](https://github.com/UniversalDependencies/UD_Japanese-PUD/tree/4abd575c57bfa125dd4bc564f2ceb8973bbbf422) | `ja_pud-ud-test.conllu` | `0323bba9854781a80d2bcf28d07e98f59dcf4d0dc3a23bf15ffd2144e52b0ec9` |

Полные хеши и машинно-читаемые сведения находятся в [`pud-r2.19.lock.json`](pud-r2.19.lock.json). Контрольный скрипт сверяет хеш каждого файла, число строк-предложений, уникальность и полный порядок `sent_id` во всех шести языках. Файлы проверены: **1000 уникальных и одинаково упорядоченных ID в каждом языке**.

## Что измеряет выборка

Официальное описание PUD указывает новости и Википедию, попарное выравнивание в одном порядке и по 1000 предложений на язык. Половина ID относится к новостям, половина — к Википедии. 750 предложений исходно английские; оставшиеся 250 происходят из немецких, французских, итальянских и испанских материалов и переводились через английский. Поэтому этот корпус пригоден для фиксированного межъязыкового сопоставления, но не представляет все жанры и несёт англоязычное смещение.

## Как воспроизвести сверку

Клонируй каждый репозиторий по указанному коммиту в одну папку, затем запусти:

```sh
py -3 checks/check_pud_lock.py PATH/TO/PUD
```

Скрипт не выбирает и не исключает предложения по результатам измерения. Переводы на Laiu ещё не добавлены; длина, произношение и сохранение смысла пока не измерялись.

## Источник и распространение

PUD r2.19 распространяется под [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). В репозитории хранятся только фиксация версий, хеши и проверяющий скрипт; тексты источника не копируются. Перевод на Laiu будет адаптацией исходных текстов, поэтому перед публикацией самих переводов нужно отдельно определить совместимую лицензию. Проект пока не содержит общего файла `LICENSE`.

Официальные описания: [английский](https://universaldependencies.org/treebanks/en_pud/index.html), [русский](https://universaldependencies.org/treebanks/ru_pud/index.html), [китайский](https://universaldependencies.org/treebanks/zh_pud/index.html), [итальянский](https://universaldependencies.org/treebanks/it_pud/index.html), [французский](https://universaldependencies.org/treebanks/fr_pud/index.html), [японский](https://universaldependencies.org/treebanks/ja_pud/index.html).
