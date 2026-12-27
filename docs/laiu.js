// Text-only localisation. The learner's answers and Laiu examples are never rewritten.
(() => {
  'use strict';
  const root = document.documentElement;
  // A reversible keyboard spelling. Fold neither repeated vowels nor boundaries.
  const cyrillic = 'аэиоупбтквсмнрл', latin = 'aeioupbtkvsmnrl';
  function transcribe(text, from, to) {
    return text.replace(/‹[^›]*(?:›|$)|[\p{L}\p{M}]+/gu, word => {
      if (word.startsWith('‹')) return word;
      const lower = word.toLowerCase();
      const plain = from===latin ? lower.replaceAll('ɛ','e').replaceAll('ɾ','r') : lower;
      if (plain.length!==word.length || ![...plain].every(c => from.includes(c))) return word;
      return [...plain].map((c,i) => {
        const mapped = to[from.indexOf(c)];
        return word[i]===lower[i] ? mapped : mapped.toUpperCase();
      }).join('');
    });
  }
  window.laiuRoman = text => transcribe(text,cyrillic,latin);
  window.laiuInput = text => transcribe(text,latin,cyrillic);
  const atlas = window.LAIU;
  const words = Object.create(null);
  if (atlas) for (const [word, item] of Object.entries(atlas.words)) {
    if (atlas.en[word]) words[item.d] = atlas.en[word];
    if (item.detailEn) words[item.detail] = item.detailEn;
    if (atlas.en[item.group]) words[item.group] = atlas.en[item.group];
  }
  const dict = Object.assign(words, window.laiuEnglish, {
    'Все разделы':'All sections', 'Начертание Laiu':'Laiu typeface',
    'Печатный · Bloom Narrow':'Print · Bloom Narrow',
    'Рукописный сжатый · Flow Narrow':'Narrow handwriting · Flow Narrow',
    'Табличный · Mono Narrow':'Tabular · Mono Narrow', 'Письмо Laiu':'Laiu script'
  });
  const clean = s => s.trim().replace(/\s+/g,' ');
  // Delimited slots are literal text, not regular expressions or HTML.
  const patterns = Object.keys(dict).filter(k => /\{\d+\}/.test(k))
    .sort((a,b) => b.length-a.length).map(k => [k.split(/(\{\d+\})/),dict[k]]);
  function translate(source) {
    const key = clean(source);
    if (!key) return source;
    let value = dict[key];
    if (!value && key.endsWith(' · Атлас') && dict[key.slice(0,-8)]) {
      value = dict[key.slice(0,-8)]+' · Atlas';
    }
    if (!value && root.dataset.reader==='trial_lexicon' && /[·→]/.test(key) && !key.startsWith('Пробных форм ')) {
      value = key.split(/([·→])/).map(s => /^[·→]$/.test(s)?s:translate(s)).join('');
    }
    if (!value) {
      outer: for (const [parts, target] of patterns) {
        if (!key.startsWith(parts[0]) || !key.endsWith(parts.at(-1))) continue;
        const captures = {};
        let from = parts[0].length;
        for (let i=1;i<parts.length;i+=2) {
          const until = i+2===parts.length ? key.length-parts[i+1].length : key.indexOf(parts[i+1],from);
          if (until<from) continue outer;
          captures[parts[i]] = key.slice(from,until);
          from = until+parts[i+1].length;
        }
        value = target.replace(/\{\d+\}/g,s => captures[s] ?? s);
        break;
      }
    }
    return value ? source.replace(source.trim(), () => value) : source;
  }
  window.laiuTranslate = s => window.laiuRoman(translate(s));
  window.laiuLocal = s => root.lang==='en' ? window.laiuTranslate(s) : s;
  const original = new WeakMap();
  const attributes = ['placeholder','title','aria-label','alt','label'];
  function localize(node, field, raw) {
    let saved = original.get(node);
    if (!saved) original.set(node,saved = new Map());
    const previous = saved.get(field);
    const input = previous?.shown===raw ? previous.source : raw;
    const shown = window.laiuLocal(input);
    saved.set(field,{source:input,shown});
    if (shown===raw) return;
    if (field) node.setAttribute(field,shown);
    else node.data = shown;
  }
  const skip = 'script,style,code,kbd,samp,[translate=no],[contenteditable=true],.glyph,.native,.ref,[lang=und],[data-reader=grammar_reference] :is(.form,dt,q,mark)';
  function visit(node) {
    if (node.nodeType===3) {
      if (node.data.trim() && node.parentElement?.tagName!=='TEXTAREA') localize(node,'',node.data);
    } else if (node.nodeType===1 && !node.matches(skip)) {
      if (node.matches('option:not([value])')) node.value=node.text;
      for (const attr of attributes) if (node.hasAttribute(attr)) localize(node,attr,node.getAttribute(attr));
      if (!node.matches('textarea')) for (const child of node.childNodes) visit(child);
    }
  }
  let explicit = new URLSearchParams(location.search).has('lang');
  function links() {
    for (const a of document.querySelectorAll('a[href]')) {
      const href = a.getAttribute('href');
      if (!href.startsWith('?') && !/^(?![a-z]+:|\/\/)[^?#]+\.html(?:[?#]|$)/i.test(href)) continue;
      const [path,fragment] = href.split('#');
      const [name,query] = path.split('?'), args = new URLSearchParams(query);
      if (root.lang==='en'||explicit) args.set('lang',root.lang);
      else args.delete('lang');
      const next = name+(args.size?'?'+args:'')+(fragment?'#'+fragment:'');
      if (href!==next) a.setAttribute('href',next);
    }
  }
  function start() {
    const bar = document.createElement('div');
    bar.className = 'laiu-bar';
    const logo = document.createElement('span');
    logo.className = 'wordmark';
    logo.textContent = 'Laiu';
    bar.append(logo);
    if (root.dataset.home) {
      const where = document.createElement('span'), a = document.createElement('a');
      where.className = 'trail';
      a.href = root.dataset.home;
      a.textContent = 'Все разделы';
      where.append(a);
      bar.append(where);
    }
    const toggle = document.createElement('button');
    toggle.type='button';
    toggle.id='lang';
    toggle.translate=false;
    bar.append(toggle);
    document.body.prepend(bar);
    function apply(lang) {
      root.lang = lang==='en' ? 'en':'ru';
      toggle.textContent = root.lang==='en'?'RU':'EN';
      toggle.title = root.lang==='en'?'Switch to Russian':'Переключить на английский';
      toggle.setAttribute('aria-label',toggle.title);
      visit(document.querySelector('title'));
      visit(document.body);
      for (const img of document.querySelectorAll('[data-reader=study] img[src^="data:image/svg+xml"]')) {
        const source = img.getAttribute('src').split('#')[0];
        img.src = source + (root.lang==='en'?'#en':'');
      }
      links();
      window.dispatchEvent(new CustomEvent('laiu-language',{detail:root.lang}));
    }
    function remember(lang) {
      try { localStorage.setItem('laiu.language',lang); } catch {}
    }
    toggle.onclick=()=>{
      explicit = true;
      apply(root.lang==='ru'?'en':'ru');
      remember(root.lang);
      const args = new URLSearchParams(location.search);
      args.set('lang',root.lang);
      try { history.replaceState(history.state,'','?'+args+location.hash); } catch {}
    };
    let lang = new URLSearchParams(location.search).get('lang');
    if (lang==='en'||lang==='ru') remember(lang);
    else try { lang=localStorage.getItem('laiu.language'); } catch {}
    apply(lang);
    new MutationObserver(records=>{
      let addedLinks = false;
      for (const r of records) {
        const owner = r.target.nodeType===1?r.target:r.target.parentElement;
        if (!owner || owner.closest(skip)) continue;
        if (r.type==='attributes') {
          if (r.attributeName==='href') addedLinks=true;
          else if (owner.hasAttribute(r.attributeName)) localize(owner,r.attributeName,owner.getAttribute(r.attributeName));
        } else if (r.type==='characterData') visit(r.target);
        else for (const node of r.addedNodes) {
          if (!node.isConnected) continue;
          visit(node);
          if (node.nodeType===1 && (node.matches('a')||node.querySelector('a'))) addedLinks=true;
        }
      }
      if (addedLinks) links();
    }).observe(document.body,{subtree:true,childList:true,characterData:true,attributeFilter:[...attributes,'href']});
  }
  if (document.readyState==='loading') document.addEventListener('DOMContentLoaded',start,{once:true});
  else start();
})();
