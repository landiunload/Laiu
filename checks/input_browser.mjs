// Optional headless test from the project root. Never touch the system clipboard.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';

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
    await input.fill('эмир мил эмир?');
    assert.equal(await title(), 'Открытый вопрос');
    await page.locator('#syntax button').filter({hasText:'Кого'}).click();
    assert.equal(await input.evaluate(el => el.selectionStart), 'эмир мил '.length);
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
    for (const font of ['Hand', 'Compact', 'Script']) {
      await page.selectOption('#font', font);
      assert.ok(await page.evaluate(async font => {
        await document.fonts.ready;
        return [...document.fonts].some(f => f.family === font && f.status === 'loaded');
      }, font));
      for (let n=0; n<words.length; n+=240) {
        const batch = words.slice(n,n+240);
        const text = batch.join(' ');
        await input.fill(text);
        assert.equal(await page.textContent('#writing'), text);
        assert.equal(await page.locator('#writing .glyph').count(), batch.length);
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
    // Simulate absent optional globals, then a broken parser. The dictionary
    // and original offsets must still work without changes to the stock files.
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
  console.log('Без сети, 1180 и 360 px, три шрифта, 830 форм, роли, выделение и копирование через заглушку, отказы, TSV и отсутствие модулей.');
} finally {
  await browser.close();
}
