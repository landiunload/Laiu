# Корпус для сравнения длины

[[README|Laiu]] · [[Ревизия языка]]

> [!info] Зафиксированный источник
> Для контрольного сравнения выбран полный **PUD r2.19**: одни и те же 1000 предложений на английском, русском, китайском, итальянском, французском и японском. Выборка не меняется в зависимости от полученных длин.

## Состав

| Язык | Репозиторий | Фиксированный файл | SHA-256 |
| --- | --- | --- | --- |
| Английский | [UD_English-PUD](https://github.com/UniversalDependencies/UD_English-PUD/tree/b476442618b0bd52c973bbc0235205397f765f03) | `en_pud-ud-test.conllu` | `befc5e901b58732f2308b1aac5cdd804d938362ab31c9fe400c61c28e8e155d8` |
| Русский | [UD_Russian-PUD](https://github.com/UniversalDependencies/UD_Russian-PUD/tree/878b61922328a8cecdec890a4352de981fcae5da) | `ru_pud-ud-test.conllu` | `777eb1776510d78550cb8a1ce2263ccc5c394c71bfad0cedd76a3be8d5a17350` |
| Китайский | [UD_Chinese-PUD](https://github.com/UniversalDependencies/UD_Chinese-PUD/tree/49e46c3520fe412d6b9dc5f8fe43e65bfe423f0f) | `zh_pud-ud-test.conllu` | `38ad4f76224567a275f3492a87a9b7ed91690b8f0959ee4eabac0ae022d6cf41` |
| Итальянский | [UD_Italian-PUD](https://github.com/UniversalDependencies/UD_Italian-PUD/tree/85b341bc75e399cdaf278168fe5a9467ce8f7328) | `it_pud-ud-test.conllu` | `769d9774908d9e19f4bd296a0a7e93b4153ad2b60b25112555b96246d2b38f07` |
| Французский | [UD_French-PUD](https://github.com/UniversalDependencies/UD_French-PUD/tree/39795fdf1dfbe2c51a8a77256c41cd97c8107b01) | `fr_pud-ud-test.conllu` | `ba05186d6b61fdf13ac08293ced11dcfdd7721cc570150eecc6b681179f14e23` |
| Японский | [UD_Japanese-PUD](https://github.com/UniversalDependencies/UD_Japanese-PUD/tree/4abd575c57bfa125dd4bc564f2ceb8973bbbf422) | `ja_pud-ud-test.conllu` | `7ac51383189bdf5513102f9f8ac7ee1b967d5449f8c2dc1a9108fa21a8f1a688` |

Полные хеши и машинно-читаемые сведения находятся в [`pud-r2.19.lock.json`](pud-r2.19.lock.json). SHA-256 считается для UTF-8-байтов после приведения переводов строк к LF. Поэтому файл с LF и его checkout-копия с CRLF дают один хеш на Windows, Linux и macOS; одиночный `CR` отклоняется. Контрольный скрипт также сверяет число предложений, уникальность и полный порядок `sent_id` во всех шести языках. Проверены: **1000 уникальных и одинаково упорядоченных ID в каждом языке**.

## Что измеряет выборка

Официальное описание PUD указывает новости и Википедию, попарное выравнивание в одном порядке и по 1000 предложений на язык. Половина ID относится к новостям, половина — к Википедии. 750 предложений исходно английские; оставшиеся 250 происходят из немецких, французских, итальянских и испанских материалов и переводились через английский. Поэтому этот корпус пригоден для фиксированного межъязыкового сопоставления, но не представляет все жанры и несёт англоязычное смещение.

## Как воспроизвести сверку

Скрипт загружает только шесть закреплённых файлов, не клонируя целые репозитории. Запусти:

```sh
py -3 checks/fetch_pud.py PATH/TO/PUD
py -3 checks/check_pud_lock.py PATH/TO/PUD
```

Скрипт не выбирает и не исключает предложения по результатам измерения. Переводы на Laiu ещё не добавлены; длина, произношение и сохранение смысла пока не измерялись.

## Источник и распространение

PUD r2.19 распространяется под [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). В репозитории хранятся только фиксация версий, хеши и проверяющий скрипт; тексты источника не копируются. Перевод на Laiu будет адаптацией исходных текстов, поэтому перед публикацией самих переводов нужно отдельно определить совместимую лицензию. Проект пока не содержит общего файла `LICENSE`.

Официальные описания: [английский](https://universaldependencies.org/treebanks/en_pud/index.html), [русский](https://universaldependencies.org/treebanks/ru_pud/index.html), [китайский](https://universaldependencies.org/treebanks/zh_pud/index.html), [итальянский](https://universaldependencies.org/treebanks/it_pud/index.html), [французский](https://universaldependencies.org/treebanks/fr_pud/index.html), [японский](https://universaldependencies.org/treebanks/ja_pud/index.html).
