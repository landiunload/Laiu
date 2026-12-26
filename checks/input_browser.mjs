// Optional headless test from the project root. Never touch the system clipboard.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {assertWriting} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Письмо/Проверка.html')).href;
const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true, viewport:{width, height:820}});
    const errors = [];
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (!req.url().startsWith('file:')) errors.push(req.url()); });
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'clipboard', {value:{
        async writeText(text) {
          if (window.rejectCopy) throw Error();
          window.copied = text;
        },
      }});
    });
    page.setDefaultTimeout(5000);
    await page.goto(url);
    const studio = ['Печатный · Bloom Narrow', 'Рукописный сжатый · Flow Narrow', 'Табличный · Mono Narrow'];
    assert.deepEqual(await page.locator('#font option').allTextContents(), studio);
    assert.equal(await page.locator('#archive').count(), 0);
    assert.deepEqual(await page.evaluate(() => [...document.fonts].map(face => face.family)
      .filter(f => ['Hand', 'Compact', 'Script'].includes(f))), []);
    const input = page.locator('#phrase');
    const words = await page.evaluate(() => Object.keys(window.LAIU.words));
    assert.equal(words.length, 830);
    const read = () => input.evaluate(el => el.value.slice(el.selectionStart, el.selectionEnd));
    const fit = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    assert.ok(await fit());
    const title = () => page.textContent('#syntaxTitle');
    const syntax = () => page.innerText('#syntax');
    assert.equal(await title(), 'Сообщение');
    assert.match(await syntax(), /Вопрос внутри мысли/);
    const initial = await input.inputValue();
    await page.click('#lang');
    assert.equal(await input.inputValue(), 'ii ta te a ki em.');
    assert.equal(await page.getAttribute('#phrase', 'placeholder'), 'Try i ta te a ki et em?');
    assert.doesNotMatch(await page.innerText('#sample'), /[а-яё]/i);
    assert.doesNotMatch(await page.locator('#keys').ariaSnapshot(), /[а-яё]/i);
    assert.equal(await page.locator('#keys button .glyph[aria-hidden="true"]').count(),15);
    assert.deepEqual(await page.locator('#keys button[aria-label]').evaluateAll(keys => keys.map(k => k.getAttribute('aria-label'))),
      [...'iuaoelrtksbpnvm']);
    assert.equal(await title(), 'Statement');
    assert.match(await syntax(), /Question within a thought/);
    assert.equal(await page.textContent('#count'), '830 Atlas forms');
    assert.deepEqual(await page.evaluate(() => {
      const {words, en} = window.LAIU;
      return Object.keys(words).filter(word => !en[word] || window.laiuTranslate(words[word].d) !== window.laiuRoman(en[word]));
    }), []);
    assert.equal(await page.textContent('#writing'), initial);
    assert.equal(await page.innerText('#font option[value="FlowNarrow"]'), 'Narrow handwriting · Flow Narrow');
    await assertWriting(page, '#writing .glyph', 'BloomNarrow', 1);
    assert.equal(await page.getAttribute('#writing','aria-hidden'), 'true');
    assert.ok(await page.isVisible('#phrase'));
    await page.selectOption('#sample', {index:2});
    assert.equal(await input.inputValue(), 'i ta te u ki et em?');
    await page.click('#lang');
    assert.equal(await input.inputValue(), 'и та тэ у ки эт эм?');
    await page.click('#lang');
    await page.selectOption('#sample', {index:3});
    assert.equal(await input.inputValue(), 'mali, ‹Dana [ˈdana]›.');
    const latin = 'I  ɾi sim.';
    await input.fill(latin);
    assert.equal(await title(), 'Statement');
    assert.equal(await page.textContent('#writing'), 'И  ри сим.');
    await page.locator('#syntax button').filter({hasText:'ɾi'}).click();
    assert.equal(await read(), 'ɾi');
    const typed = 'I  ki ‹Lana [ˈlana] 🪷›. «mi ta ka»\nii ta tɛ u ki em.';
    const written = 'И  ки ‹Lana [ˈlana] 🪷›. «mi ta ka»\nии та тэ у ки эм.';
    await input.fill(typed);
    assert.equal(await page.textContent('#writing'), written);
    await page.click('#copy');
    assert.equal(await page.evaluate(() => window.copied), typed);
    await page.locator('#items button').filter({hasText:/^tɛ$/u}).click();
    assert.equal(await read(), 'tɛ');
    await page.click('#lang');
    assert.equal(await input.inputValue(), typed);
    assert.equal(await page.textContent('#writing'), written);
    await page.click('#lang');
    assert.equal(await read(), 'tɛ');
    await page.click('#keys [aria-label="a"]');
    assert.equal(await input.inputValue(), typed.replace('tɛ', 'a'));
    await page.selectOption('#sample', {index:1});
    await page.click('#restore');
    assert.equal(await input.inputValue(), typed.replace('tɛ', 'a'));
    await input.fill('«i ta te u ki em» ‹Lana›');
    assert.equal(await page.locator('#writing .glyph').count(), 0);
    await page.click('details summary');
    await page.check('#speech');
    assert.equal(await page.textContent('#writing'), '«и та тэ у ки эм» ‹Lana›');
    await page.uncheck('#speech');
    await page.click('details summary');
    await input.fill('mэli meli');
    assert.equal(await page.textContent('#writing'), 'mэli мэли');
    assert.deepEqual(await page.locator('#writing .glyph').allTextContents(), ['мэли']);
    assert.equal(await page.locator('#items .error').count(), 1);
    await page.click('#lang');
    assert.match(await page.innerText('#items .error'), /латиницу или кириллицу/);
    await page.click('#lang');
    await input.fill('kiiV');
    for (const face of ['BloomNarrow', 'FlowNarrow', 'MonoNarrow', 'BloomNarrow']) {
      await page.selectOption('#font', face);
      assert.equal(await page.textContent('#writing'), 'кииВ');
      await assertWriting(page, '#writing .glyph', face, 3);
      await assertWriting(page, '#keys .glyph', face, 1);
    }
    for (let i=0; i<words.length; i+=180) {
      const batch = words.slice(i, i+180);
      const latinWords = batch.join(' ').replace(/[а-я]/g, c => 'aeioupbtkvsmnrl'['аэиоупбтквсмнрл'.indexOf(c)]);
      await input.fill(latinWords);
      assert.deepEqual(await page.locator('#writing .glyph').allTextContents(), batch);
      assert.equal(await input.inputValue(), latinWords);
    }
    await input.fill('И тал вэл а эм?');
    assert.match(await page.innerText('#items'), /hug/);
    await input.fill('вэма');
    assert.match(await page.innerText('#items'), /Trial · Doctor/);
    await input.fill('‹Кто или что› «Вопрос»');
    assert.equal(await page.textContent('#writing'), '‹Кто или что› «Вопрос»');
    await page.click('#lang');
    assert.equal(await input.inputValue(), '‹Кто или что› «Вопрос»');
    await input.fill(initial);
    assert.equal(await title(), 'Сообщение');
    for (const [phrase, label, selection, state] of [
      ['И ри ов лик эн  у.', 'С кем сравниваем', 'эн  у', 'ok'],
      ['куа тив эла куа там эла куа ти', 'Путь 3', 'куа ти', 'group'],
      ['ир тэ и му ил куа тэр эт', 'Кому дают', 'куа тэр', 'group'],
      ['ир тэ а пи ло тэр эт ки лу', 'Главное действие', 'ки лу', 'ok'],
      ['и пи ло ка кити ти.', 'Число предметов', 'кити', 'ok'],
      ['и китивэ пи ло ка ти.', 'Число случаев', 'китивэ', 'ok'],
      ['им у та ло, у ли ки ло.', 'Открытое условие', 'им у та ло', 'ok'],
      ['и мут а кэ ил', 'Кто побуждает', 'и', 'ok'],
    ]) {
      await input.fill(phrase);
      assert.equal(await page.getAttribute('#syntaxTitle','data-state'), state, phrase);
      await page.locator('#syntax button').filter({hasText:label}).click();
      assert.equal(await read(), selection, phrase);
      assert.equal(await input.inputValue(), phrase);
      assert.ok(await fit());
    }
    await input.fill('и сэ пи');
    assert.match(await syntax(), /Исполнитель не назван/);
    await input.fill('Им о ки ло, эли роки лу.');
    assert.equal(await title(), 'Сообщение');
    assert.match(await syntax(), /тот же участник «о»/);
    await page.locator('#syntax button').filter({hasText:'Следствие'}).click();
    assert.equal(await read(), 'роки лу');
    await input.fill('Ним у та ло, ли эли роки лу.');
    await page.locator('#syntax button').filter({hasText:'Невозможность'}).click();
    assert.equal(await read(), 'ли эли');
    for (const tail of ['ли роки лу', 'ки лу']) {
      await input.fill('Им о ки ло, эли ' + tail + '.');
      assert.equal(await title(), 'За границей разбора');
    }
    await input.fill('Им о ки ло, эли у ки лу.');
    assert.equal(await title(), 'Сообщение');
    assert.doesNotMatch(await syntax(), /тот же участник/);
    for (const bad of ['па','па ти','нэ ирам','кити тивам']) {
      await input.fill(bad);
      assert.equal(await title(), 'Проверьте форму', bad);
      await page.locator('#syntax .where').click();
      assert.equal(await read(), bad.startsWith('па') ? 'па' : bad.split(' ')[1]);
    }
    await input.fill('кити па нэ');
    assert.equal(await title(), 'Группа без контекста');
    assert.match(await syntax(), /20000000/);
    await input.fill('и пи лу кити ти');
    assert.doesNotMatch(await syntax(), /видели/);
    await input.fill('и нэвэ пи лу ти');
    assert.match(await syntax(), /Число случаев · 0/);
    assert.doesNotMatch(await syntax(), /произошло/);
    for (const [phase,scope] of [['нэо','прекращение'],['тиа','начало']]) {
      await input.fill('эли у ли ' + phase + ' ки лу');
      assert.ok((await syntax()).includes('отрицает ' + scope));
      assert.doesNotMatch(await syntax(), /отрицает само действие/);
    }
    await input.fill('ир тэ и му ил тэр эт');
    assert.equal(await title(), 'За границей разбора');
    const shared = 'и лэ мэу ааму на нэм ооу тэ а роки лу эт';
    const full = 'лэлэ и мэу лэ ааму тэ а роки лу эт на и нэм лэ ооу тэ а роки лу эт';
    await input.fill(shared);
    assert.match(await syntax(), /Включите эксперименты/);
    assert.equal(await page.isChecked('#experiments'), false);
    await page.check('#experiments');
    assert.match(await title(), /Эксперимент/);
    assert.ok((await syntax()).includes(full));
    await page.locator('#syntax button').filter({hasText:'Сила страха'}).click();
    assert.equal(await read(), 'ооу');
    await input.fill(full);
    assert.ok((await syntax()).includes(shared));
    await input.fill(full.replace('ооу тэ а роки', 'ооу тэ а ли роки'));
    assert.match(await syntax(), /Содержание различается/);
    assert.doesNotMatch(await syntax(), /Краткая запись/);
    await input.fill('эли тэ а ки лу на о ли роки ло эт');
    assert.match(await title(), /Эксперимент/);
    assert.match(await syntax(), /один вариант/);
    await page.locator('#syntax button').filter({hasText:'Второе событие'}).click();
    assert.equal(await read(), 'о ли роки ло');
    await input.fill('эли а ки лу на эли о ки лу');
    assert.match(await syntax(), /по отдельности/);
    await input.fill('эли а ки лу на о ки лу');
    assert.doesNotMatch(await title(), /Эксперимент/);
    for (const [tail,label] of [['бу эт','Только получатель'],['эт бу','Только сообщение']]) {
      await input.fill('о мит тэ а му лу ил куа и ' + tail);
      assert.equal(await page.getAttribute('#syntaxTitle','data-state'),'trial');
      assert.match(await syntax(), /не подтверждает передачу/);
      await page.locator('#syntax button').filter({hasText:label}).click();
      assert.equal(await read(),'бу');
      assert.ok(await fit());
    }
    await page.uncheck('#experiments');
    assert.doesNotMatch(await syntax(), /не подтверждает передачу/);
    await input.fill('И ли та ло тэ а ли роки лу эт эм?');
    assert.equal(await title(), 'Вопрос');
    assert.match(await syntax(), /Содержание мысли/);
    await page.locator('#syntax .nested button').filter({hasText:'Отрицание'}).click();
    assert.equal(await read(), 'ли');
    assert.equal(await input.evaluate(el => el.selectionStart), (await input.inputValue()).lastIndexOf('ли'));
    await input.fill('о му ло ил куа  а.');
    await page.locator('#syntax button').filter({hasText:'Кому'}).click();
    assert.equal(await read(), 'куа  а');
    await input.fill('Тив ри ваа.');
    assert.equal(await title(), 'Сообщение');
    await page.locator('#syntax button').filter({hasText:'Признак'}).click();
    assert.equal(await read(), 'ваа');
    await input.fill('И ри сим ин тив.');
    await page.locator('#syntax button').filter({hasText:'Где'}).click();
    assert.equal(await read(), 'ин тив');
    await input.fill('И ри сиим ин тив.');
    await page.locator('#syntax button').filter({hasText:'Ориентир сравнения'}).click();
    assert.equal(await read(), 'ин тив');
    assert.doesNotMatch(await syntax(), /Где/);
    assert.ok(await fit());
    await input.fill('а ли роки лу эм? ла.');
    assert.equal(await title(), 'Вопрос и ответ');
    assert.match(await syntax(), /подтверждает «а ли роки лу» целиком, включая отрицание/);
    assert.ok(await fit());
    await input.fill('И пи ас ли  ам ир эм? ли.');
    assert.equal(await title(), 'Вопрос и ответ');
    assert.match(await syntax(), /не всех .*хотя бы одно исключение/);
    assert.match(await page.textContent('#syntax'), /отвергает «И пи ас ли  ам ир» целиком, включая отрицание/);
    assert.match(await syntax(), /Охват в вопросе — не всех/);
    assert.match(await syntax(), /Охват в ответе — все без исключения/);
    for (const [label, expected] of [['Знак объекта','ас'], ['Количество','ли  ам'],
                                     ['Объект','ир'], ['Опровержение','ли']]) {
      await page.locator('#syntax button').filter({has:page.getByText(label, {exact:true})}).click();
      assert.equal(await read(), expected);
    }
    assert.equal(await input.evaluate(el => el.selectionStart), (await input.inputValue()).lastIndexOf('ли'));
    for (const [prefix, scope] of [['ли пи иам', 'никого'], ['пи нэ', 'никого'], ['пи ли иам','никого'],
                                   ['ли пи нэ','хотя бы один'], ['пи ли нэ','хотя бы один'],
                                   ['ли пи ли ам','все без исключения'], ['ли пи ам','не всех']]) {
      await input.fill('и ' + prefix + ' ир.');
      assert.equal(await title(), 'Сообщение');
      assert.ok((await syntax()).includes('Охват группы — ' + scope));
    }
    await input.fill('и ли пи ас ли ам ир.');
    await page.locator('#syntax button').filter({hasText:'Отрицание'}).click();
    assert.equal(await read(), 'ли');
    assert.equal(await input.evaluate(el => el.selectionStart), 2);
    await page.locator('#syntax button').filter({hasText:'Количество'}).click();
    assert.equal(await read(), 'ли ам');
    assert.ok(await fit());
    await input.fill('и пи ли ам ир ин тив.');
    assert.equal(await title(), 'За границей разбора');
    assert.doesNotMatch(await syntax(), /перед глаголом/);
    await input.fill('о пи ас иам там эм? ли.');
    assert.match(await syntax(), /Охват в вопросе — хотя бы один/);
    assert.match(await syntax(), /Охват в ответе — ни одного/);
    for (const [phrase, label, part, full] of [
      ['У нонки ло.', 'Действие', 'нонки', 'у нэо ки ло.'],
      ['и ли рунки лу эм?', 'Действие', 'рунки', 'и ли ролу ки лу эм?'],
      ['ирман там', 'Кто внутри', 'ирман', 'ирам ин там'],
      ['и ал мав.', 'Степень', 'мав', 'и ри ааму ал.'],
      ['ва мав ну', 'Степень', 'мав', 'ааму ва ну'],
      ['и ки тив.', 'Цель', 'тив', 'и ки куа тив.'],
      ['а ки ло ка тив эм?', 'Цель', 'тив', 'а ки ло ка куа тив эм?'],
      ['ила мо ки сок.', 'Цель', 'сок', 'ила мо ки куа сок.'],
    ]) {
      await input.fill(phrase);
      assert.match(await title(), /краткая запись/, phrase);
      assert.ok((await syntax()).includes('Полная запись — ' + full), phrase);
      assert.equal(await page.locator('#items .error').count(), 0);
      await page.locator('#syntax button').filter({hasText:label}).click();
      assert.equal(await read(), part);
      assert.equal(await input.inputValue(), phrase);
      assert.ok(await fit());
    }
    for (const phrase of ['и рунки', 'ирман ну', 'и ал мав?', 'и ки ти.', 'у нонки тив.', 'а мо ки или.']) {
      await input.fill(phrase);
      assert.doesNotMatch(await title(), /краткая запись/, phrase);
    }
    await input.fill('О мил мон сул.');
    assert.equal(await title(), 'Сообщение');
    assert.match(await syntax(), /Владелец — «о»/);
    assert.match(await page.textContent('#items'), /Грамматика/);
    assert.match(await page.textContent('#totals'), /По правилу 1 · Проб 0 · Отказов 0 · Долей 4/);
    await page.locator('#syntax button').filter({hasText:'Чей'}).click();
    assert.equal(await read(),'сул');
    await input.fill('о мил мон суло.');
    assert.equal(await title(), 'Сообщение');
    assert.match(await syntax(), /нельзя узнать, совпадает ли владелец/);
    assert.doesNotMatch(await syntax(), /Можно короче|«Сул» значит/);
    for (const [full, short] of [['и ри ааму ал.', 'и ал мав.'], ['ирам ин там','ирман там'],
                                 ['а ки тив эм?', null], ['и ролу ки.', null], ['а ки куа ти.',null],
                                 ['и ли ролу ки лу эм?', 'и ли рунки лу эм?']]) {
      await input.fill(full);
      if (short) assert.ok((await syntax()).includes(short), full);
      else assert.doesNotMatch(await syntax(), /Можно короче/);
      assert.equal(await input.inputValue(), full);
    }
    await input.fill('У нэо ки куа тив.');
    assert.match(await syntax(), /Выберите одно сокращение/);
    assert.match(await syntax(), /у нонки куа тив\./);
    assert.match(await syntax(), /у нэо ки тив\./);
    assert.doesNotMatch(await syntax(), /у нонки тив\./);
    assert.ok(await fit());
    for (const phrase of ['мон сул','о мил мон сул эм?','ирам мил са сул.', 'о мил мон сулсии.']) {
      await input.fill(phrase);
      assert.match(await page.textContent('#items'), /Проба · OWN/, phrase);
      assert.doesNotMatch(await syntax(), /Владелец —/);
    }
    await input.fill('И ми ми.');
    assert.match(await syntax(), /Желание продолжается/);
    await page.locator('#syntax button').filter({hasText:'Продолжение'}).click();
    assert.equal(await input.evaluate(el => el.selectionStart), 5);
    assert.equal(await read(), 'ми');
    await input.fill('И ми тэ ми эт.');
    assert.match(await syntax(), /Участник хочет хотеть/);
    assert.doesNotMatch(await syntax(), /Желание продолжается/);
    for (const [label, expected] of [['Начало рамки','тэ'], ['Конец рамки','эт']]) {
      await page.locator('#syntax button').filter({hasText:label}).click();
      assert.equal(await read(), expected);
    }
    assert.ok(await fit());
    await input.fill('и ми тэ ми эт эм?');
    assert.equal(await title(), 'За границей разбора');
    await input.fill('пи ам ир эм?');
    assert.equal(await title(), 'За границей разбора');
    assert.equal(await page.getByRole('button', {name:'Обращаюсь на «ты»'}).count(), 0);
    await input.fill('ли.');
    assert.equal(await title(), 'Короткий ответ');
    assert.match(await syntax(), /Без вопроса/);
    await input.fill('и ки ил.');
    assert.equal(await title(), 'Проверьте форму');
    await page.click('#syntax .where');
    assert.equal(await read(), 'ил');
    assert.equal(await page.locator('#items .error').count(), 0);
    await input.fill('и мэло тэ а ки эт.');
    assert.equal(await title(), 'За границей разбора');
    assert.match(await page.innerText('#items'), /Проба EXPR/);
    const one = page.getByRole('button', {name:'Обращаюсь на «ты»'});
    await input.fill('ли лип ки эм?');
    assert.equal(await title(), 'За границей разбора');
    await one.click();
    assert.equal(await title(), 'Вопрос');
    assert.match(await syntax(), /Подразумевается «а»/);
    assert.match(await syntax(), /отрицает «лип»/);
    assert.match(await syntax(), /Действует тот же участник/);
    assert.equal(await input.inputValue(), 'ли лип ки эм?');
    assert.ok(await fit());
    await page.getByRole('button', {name:'Убрать подсказку'}).click();
    assert.equal(await title(), 'За границей разбора');
    await one.click();
    await input.fill('лип ли ки эм?');
    assert.equal(await title(), 'За границей разбора');
    await one.click();
    assert.match(await syntax(), /отрицает «ки»/);
    await page.locator('#syntax .nested button').filter({hasText:'Отрицание'}).click();
    assert.equal(await read(), 'ли');
    for (const [phrase,modal,completed,negated] of [
      ['и ко ло там.', false, false],
      ['и лип ло ко там.', true, false],
      ['и лип ло ко ка там.', true, true],
      ['и ко ло ка там.', false, true],
      ['и ли ко ло ка там.', false, true, 'ко'],
      ['и ли лип ло ко там.', true, false, 'лип'],
      ['и ли лип ло ко ка там.', true, true, 'лип'],
      ['и лип ло ли ко ка там.', true, true, 'ко'],
    ]) {
      await input.fill(phrase);
      assert.equal(await title(), 'Сообщение', phrase);
      assert.equal(await page.locator('#syntax .nested').count(), Number(modal), phrase);
      if (negated) assert.ok((await syntax()).includes('отрицает «'+negated+'»'), phrase);
      const completedParts = page.locator('#syntax button').filter({hasText:'Результат'});
      assert.equal(await completedParts.count(), Number(completed), phrase);
      if (completed) {
        assert.equal(await completedParts.evaluate(b => !!b.closest('.nested')), modal, phrase);
        await completedParts.click();
        assert.equal(await read(), 'ка');
      }
    }
    await input.fill('и ми тэ а ри тоу.');
    assert.match(await syntax(), /Зависимое действие/);
    assert.doesNotMatch(await syntax(), /Действует тот же участник/);
    await input.fill('и та тэ ки эт.');
    assert.equal(await title(), 'За границей разбора');
    assert.equal(await one.count(), 0);
    await input.fill('и му лу ил бу куа а эм?');
    await page.locator('#syntax button').filter({hasText:'Только · предмет'}).click();
    assert.equal(await read(), 'бу');
    await input.fill('эмас и би ло?');
    assert.equal(await title(), 'Открытый вопрос');
    await page.locator('#syntax button').filter({hasText:'эмас'}).click();
    assert.equal(await read(), 'эмас');
    await input.fill('Эмки  ари и пи?');
    await page.locator('#syntax button').filter({hasText:'Сколько объектов'}).click();
    assert.equal(await read(), 'Эмки  ари');
    await input.fill('ла. вимун, и мил а.');
    assert.equal(await title(), 'Сообщение');
    await page.locator('#syntax button').filter({hasText:'Обращение'}).click();
    assert.equal(await read(), 'вимун');
    await input.fill('ила мо ки носу.');
    assert.equal(await title(), 'Побуждение');
    assert.ok(await fit());
    await input.fill('ин там сулила.');
    assert.equal(await title(), 'Группа без контекста');
    assert.equal(await one.count(), 0);
    await page.locator('#syntax button').filter({hasText:'Место'}).click();
    assert.equal(await read(), 'ин там сулила');
    assert.match(await syntax(), /кто там находится/);
    assert.equal(await page.isChecked('#dialogue'), false);
    await input.fill('И тал вэл а эм?');
    assert.equal(await title(), 'За границей разбора');
    await page.check('#dialogue');
    assert.equal(await title(), 'Вопрос');
    assert.match(await syntax(), /Эксперимент · TALK/);
    await page.locator('#syntax .nested button').filter({hasText:'Объект'}).click();
    assert.equal(await read(), 'а');
    await input.fill('И мит мэра куа  а лэм ну эм?');
    await page.locator('#syntax button').filter({hasText:'О чём'}).click();
    assert.equal(await read(), 'лэм ну');
    await page.locator('#syntax button').filter({hasText:'Кому'}).click();
    assert.equal(await read(), 'куа  а');
    assert.match(await syntax(), /Вопрос о самом рассказе/);
    await input.fill('И мит лу мэра куа а лэм ну эм?');
    assert.match(await syntax(), /Вопрос о будущем рассказе/);
    await input.fill('А ми тэ и мит мэра куа а лэм ну эт эм?');
    assert.equal(await title(), 'Вопрос');
    assert.match(await syntax(), /Вопрос о желании/);
    await page.locator('#syntax .nested button').filter({hasText:'Кому'}).click();
    assert.equal(await read(), 'куа а');
    await page.locator('#syntax .nested button').filter({hasText:'О чём'}).click();
    assert.equal(await read(), 'лэм ну');
    await page.locator('#syntax button').filter({hasText:'Желание'}).click();
    assert.equal(await read(), 'ми');
    await input.fill('А ми тэ и мит мэра куа а лэм ну эм эт?');
    assert.equal(await title(), 'За границей разбора');
    await input.fill('И би а эна ли тим а.');
    assert.equal(await title(), 'Противопоставление');
    assert.match(await syntax(), /восстановлено подлежащее «и»/);
    await page.locator('#syntax .nested button').filter({hasText:'Отрицание'}).click();
    assert.equal(await read(), 'ли');
    await input.fill('Во ри ти. Пи во эм?');
    assert.equal(await title(), 'За границей разбора');
    await one.click();
    assert.equal(await title(), 'Сообщение и вопрос');
    assert.match(await syntax(), /Подразумевается «а»/);
    assert.ok(await fit());
    await input.fill('Малэ, мо ролу мит то.');
    assert.equal(await title(), 'За границей разбора');
    await one.click();
    assert.equal(await title(), 'Побуждение');
    await input.fill('Арун, ал мэмиам куа а!');
    assert.equal(await title(), 'Пожелание');
    await page.locator('#syntax button').filter({hasText:'Что желают'}).click();
    assert.equal(await read(), 'ал мэмиам');
    assert.ok(await fit());
    await input.fill('И тал вэл эм?');
    assert.equal(await title(), 'За границей разбора');
    assert.match(await syntax(), /рамку диалога/);
    await input.fill('Мон сула.');
    assert.equal(await title(), 'Группа без контекста');
    assert.match(await syntax(), /назван владелец/);
    await input.fill('И тал вэл а эм?');
    await page.uncheck('#dialogue');
    assert.equal(await title(), 'За границей разбора');
    await input.fill('эмир мил эмир?');
    assert.equal(await title(), 'Открытый вопрос');
    assert.match(await syntax(), /Эксперимент · TALK/);
    assert.match(await syntax(), /взаимност/);
    await page.locator('#syntax button').filter({hasText:'Кого'}).click();
    assert.equal(await input.evaluate(el => el.selectionStart), 'эмир мил '.length);
    for (const [question, words, hint] of [
      ['эмас эн пар эла нар?', 'эн пар эла нар', /один из двух признаков/],
      ['эмас эн ал эла эл?', 'эн ал эла эл', /предмет/],
      ['эмас эн ариам а пи?', 'эн ариам', /«во»/],
      ['эмас эн тамам и пи?', 'эн тамам', /из названной группы/],
    ]) {
      await input.fill(question);
      for (const enabled of [false,true]) {
        await page.setChecked('#dialogue', enabled);
        assert.equal(await page.getAttribute('#syntaxTitle','data-state'), 'trial', question);
        assert.match(await syntax(), /Эксперимент · TALK/);
        assert.match(await syntax(), hint);
        await page.locator('#syntax button').filter({hasText:'Из чего выбрать'}).click();
        assert.equal(await read(), words);
        assert.ok(await fit());
      }
    }
    await page.uncheck('#dialogue');
    for (const ordinary of ['эмки ари а пи?', 'эмас а пи?', 'эмир пи ну?', 'ила мил наа.']) {
      await input.fill(ordinary);
      assert.equal(await page.getAttribute('#syntaxTitle','data-state'), 'ok', ordinary);
      assert.doesNotMatch(await syntax(), /Эксперимент/);
    }
    await input.fill('ла. и ми ру куа там сули.');
    await page.locator('#syntax .nested button').filter({hasText:'Чей ориентир'}).click();
    assert.equal(await read(), 'сули');
    await input.fill('пи ир тэ тэр ко там эт эм?');
    await one.click();
    assert.match(await syntax(), /Какой человек/);
    await page.locator('#syntax .nested button').filter({hasText:'Объект'}).click();
    assert.equal(await read(), 'там');
    await input.fill('а тал вэл и, малэ.');
    assert.equal(await title(), 'За границей разбора');
    assert.equal(await one.count(), 0);
    const client = await page.context().newCDPSession(page);
    await client.send('DOM.enable');
    await client.send('CSS.enable');
    const {root} = await client.send('DOM.getDocument');
    async function actualFonts(selector) {
      const {nodeId} = await client.send('DOM.querySelector', {nodeId:root.nodeId, selector});
      return (await client.send('CSS.getPlatformFontsForNode', {nodeId})).fonts;
    }
    assert.equal(await page.inputValue('#font'), 'BloomNarrow');
    const quote = '‹Dáňa [daːna]› «киив [θɛʃ]»';
    for (const font of ['BloomNarrow', 'FlowNarrow', 'MonoNarrow']) {
      const sample = 'киив ' + quote;
      await input.fill(sample);
      if (font !== 'BloomNarrow') await page.selectOption('#font', font);
      assert.ok(await page.evaluate(async font => {
        await document.fonts.ready;
        return [...document.fonts].some(f => f.family === font && f.status === 'loaded');
      }, font));
      assert.equal(await page.textContent('#fontState'), '');
      assert.equal(await page.textContent('#writing'), sample);
      assert.equal(await input.inputValue(), sample);
      assert.deepEqual(await page.locator('#writing .glyph').allTextContents(), ['киив']);
      assert.equal(await page.locator('#keys .glyph').count(), 15);
      for (const selector of ['#writing .glyph', '#keys .glyph']) {
        const fonts = (await actualFonts(selector)).filter(f => f.isCustomFont);
        assert.deepEqual(fonts.map(f => f.postScriptName), ['Laiu' + font + '-Regular']);
        assert.equal(fonts[0].glyphCount, selector.startsWith('#keys') ? 1 : 3);
      }
      assert.ok(await page.locator('#keys button[aria-label]').evaluateAll(keys => keys.length === 15 && keys.every(key =>
        key.getAttribute('aria-label') === key.textContent && key.scrollWidth <= key.clientWidth)));
      assert.equal(await page.locator('#writing .glyph').evaluate(el => getComputedStyle(el).letterSpacing), 'normal');
      await input.fill(quote);
      const plain = await actualFonts('#writing');
      assert.ok(plain.length && plain.every(f => !f.isCustomFont));
      assert.ok(await fit());
      for (let n=0; n<words.length; n+=240) {
        const batch = words.slice(n,n+240);
        const text = batch.join(' ');
        await input.fill(text);
        assert.equal(await page.textContent('#writing'), text);
        assert.equal(await page.locator('#writing .glyph').count(), batch.length);
        assert.ok(await page.locator('#writing .glyph').evaluateAll(els =>
          els.every(el => el.getClientRects().length === 1)));
        await page.click('#copy');
        assert.equal(await page.evaluate(() => window.copied), text);
      }
    }
    const original = 'И  ки ‹Dáňa [daːna]›.\nии та тэ у ки эм.';
    await input.fill(original);
    await page.locator('#items button').filter({hasText:/^ии$/u}).click();
    assert.equal(await read(), 'ии');
    await page.locator('#keys button').filter({hasText:/^а$/u}).click();
    assert.equal(await input.inputValue(), original.replace('ии', 'а'));
    await page.selectOption('#sample', {index:2});
    await page.click('#restore');
    assert.equal(await input.inputValue(), original.replace('ии', 'а'));
    await page.click('#clear');
    assert.equal(await input.inputValue(), '');
    assert.equal(await title(), '');
    await page.click('#restore');
    await page.evaluate(() => {window.rejectCopy=true;});
    await page.click('#copy');
    assert.equal(await read(), await input.inputValue());
    await page.click('summary');
    await page.setInputFiles('#terms', resolve('Корпус/pud-terms.tsv'));
    await page.waitForFunction(() => !document.getElementById('detach').hidden);
    await input.fill('вэну тумо коасам');
    const labels = () => page.innerText('#items');
    assert.match(await labels(), /Архивное значение PUD «возраст» снято/);
    assert.match(await labels(), /устало/);
    assert.match(await labels(), /орудия труда/);
    assert.match(await labels(), /год/);
    const upload = text => page.setInputFiles('#terms', {
      name:'probe.tsv', mimeType:'text/tab-separated-values', buffer:Buffer.from(text),
    });
    await upload('не те данные');
    await page.waitForFunction(() => document.getElementById('loadState').textContent.includes('не подключён'));
    assert.match(await labels(), /год/);
    await upload('форма\tзначение\nтипу\t<img src=x onerror=alert(1)>');
    await input.fill('типу');
    await page.waitForFunction(() => document.getElementById('items').textContent.includes('<img'));
    assert.equal(await page.locator('img').count(), 0);
    await page.click('#detach');
    assert.doesNotMatch(await labels(), /<img/);
    await input.fill('ииии. эт. «и та тэ у ки эм»');
    await page.check('#speech');
    assert.match(await labels(), /Вопрос внутри/);
    assert.equal(await page.locator('#items .error').count(), 2);
    await input.fill('и'.repeat(4097));
    assert.match(await page.textContent('#fatal'), /4096/);
    assert.equal(await title(), '');
    assert.equal(await syntax(), '');
    assert.equal((await input.inputValue()).length, 4097);
    await input.fill('а'.repeat(400));
    assert.ok(await fit());
    assert.deepEqual(errors, []);
    await page.goto(url + '?lang=en#example=i%20tal%20vel%20a%20em%3F');
    assert.equal(await input.inputValue(), 'i tal vel a em?');
    assert.equal(await page.textContent('#writing'), 'и тал вэл а эм?');
    await input.fill('I ta te a ki em.');
    await page.evaluate(() => { location.hash = 'example=ii%20ki'; });
    await page.click('#lang');
    assert.equal(await input.inputValue(), 'I ta te a ki em.');
    assert.equal(await page.textContent('#writing'), 'И та тэ а ки эм.');
    await page.goto(url);
    // Simulate absent optional globals, then a broken parser. The dictionary
    // and original offsets must still work without changes to the stock files.
    await page.evaluate(() => {
      window.inputDialogue.prepare = () => () => { throw Error(); };
      window.inputNumbers.prepare = () => () => { throw Error(); };
      document.getElementById('detach').click();
    });
    await input.fill('и ри ов лик эн у');
    assert.equal(await title(), 'Сообщение');
    await input.fill('кити тэл ото');
    assert.equal(await title(), 'За границей разбора');
    await input.fill('И ри сим.');
    assert.ok(await page.isHidden('#dialogue'));
    assert.equal(await title(), 'Сообщение');
    await page.addInitScript(() => Object.defineProperty(window, 'inputDialogue',
      {configurable:true, get:() => undefined, set() {}}));
    await page.reload();
    assert.ok(await page.isHidden('#dialogue'));
    await input.fill('эмас эн ариам а пи?');
    assert.match(await syntax(), /Эксперимент · TALK/);
    await input.fill('И би а.');
    assert.equal(await title(), 'Сообщение');
    await page.addInitScript(() => Object.defineProperty(window, 'shortSeams',
      {configurable:true, get:() => undefined, set() {}}));
    await page.reload();
    await input.fill('Им о ки ло, эли роки лу.');
    assert.equal(await title(), 'За границей разбора');
    for (const tail of ['роки лу','эли о ли роки лу']) {
      await input.fill('Им о ки ло, ' + tail + '.');
      assert.equal(await title(), 'Сообщение');
    }
    await input.fill('о мил мон сул.');
    assert.match(await page.textContent('#items'), /Проба · OWN/);
    await input.fill('у нонки ло.');
    assert.doesNotMatch(await title(), /краткая запись/);
    await input.fill('и ми ми.');
    assert.equal(await title(), 'Сообщение');
    await page.addInitScript(() => {
      for (const key of ['inputTrials', 'inputJoint', 'inputSyntax'])
        Object.defineProperty(window, key, {configurable:true, get:() => undefined, set() {}});
    });
    await page.reload();
    await input.fill('и би ас а.');
    assert.match(await title(), /недоступен/);
    assert.equal(await page.locator('#items button').count(), 4);
    assert.match(await page.textContent('#loadState'), /подключён только Атлас/i);
    await page.evaluate(() => {
      Object.defineProperty(window, 'inputSyntax', {value:{prepare:() => () => { throw Error(); }}});
      document.getElementById('detach').click();
    });
    assert.match(await title(), /недоступен/);
    assert.equal(await page.textContent('#writing'), 'и би ас а.');
    await page.click('#copy');
    assert.equal(await page.evaluate(() => window.copied), 'и би ас а.');
    assert.deepEqual(errors, []);
    await page.close();
  }
  console.log('Без сети, 1180 и 360 px, три шрифта Studio, клавиатура, вставки, 830 форм, роли, выделение и копирование через заглушку, отказы, TSV и отсутствие модулей.');
} finally {
  await browser.close();
}
