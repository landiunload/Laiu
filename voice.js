// Local, on-demand practice audio. Nothing is played or sent on page load.
(() => {
  'use strict';
  const clips = window.laiuClips || {};
  const en = () => document.documentElement.lang === 'en';
  let active;
  function paint(button, state) {
    const form = button.previousElementSibling?.dataset.utterance || '';
    const display = en() ? (window.laiuRoman || window.laiuGraph?.roman || String)(form) : form;
    const busy = state==='playing', failed = state==='failed';
    const action = failed ? (en()?'Retry audio':'Повторить звук') :
      busy ? (en()?'Stop':'Остановить') : (en()?'Listen':'Слушать');
    const label = action+' · '+display+(en()?' · synthetic voice':' · синтез речи');
    button.title = label;
    button.setAttribute('aria-label',label);
    button.setAttribute('aria-pressed',String(busy));
    button.dataset.state = state;
    button.dataset.caption = action;
  }
  function stop(state='idle') {
    if (!active) return;
    const {audio,button} = active;
    active = null;
    audio.onended = audio.onerror = null;
    audio.pause();
    audio.removeAttribute('src');
    audio.load();
    paint(button,state);
  }
  function play(event) {
    event.stopPropagation();
    const button = event.currentTarget;
    const same = active?.button===button;
    stop();
    if (same) return;
    const audio = new Audio();
    const token = active = {button,audio};
    const finish = state => { if (active===token) stop(state); };
    audio.onended = () => finish('idle');
    audio.onerror = () => finish('failed');
    paint(button,'playing');
    audio.src = 'data:audio/mpeg;base64,'+clips[button.previousElementSibling.dataset.utterance];
    audio.play().catch(()=>finish('failed'));
  }
  function attach(el) {
    const line = el.dataset.utterance;
    if (el.matches('article code:not(.talk code),small span')) return;
    if (!Object.hasOwn(clips,line) || el.nextElementSibling?.classList.contains('listen')) return;
    const b = document.createElement('button');
    b.type = 'button';
    b.translate = false;
    b.className = 'listen';
    const icon = document.createElement('i');
    icon.setAttribute('aria-hidden','true');
    b.append(icon);
    el.after(b);
    paint(b,'idle');
    b.addEventListener('click',play);
  }
  function mount() {
    document.querySelectorAll('[data-utterance]').forEach(attach);
    const stopIfHidden = () => {
      if (!active) return;
      const {button} = active;
      // Closed details can retain the previous layout box in Chromium.
      if (!button.isConnected || button.closest('details:not([open])') || !button.getClientRects().length) stop();
    };
    new MutationObserver(records=>{
      stopIfHidden();
      for(const change of records) for(const node of change.addedNodes) {
        if(node.nodeType!==1 || !node.isConnected) continue;
        if(node.hasAttribute('data-utterance')) attach(node);
        node.querySelectorAll('[data-utterance]').forEach(attach);
      }
    }).observe(document.body,{childList:true,subtree:true,attributes:true,attributeFilter:['hidden','open']});
    new MutationObserver(()=>{
      stop();
      for (const b of document.querySelectorAll('button.listen')) paint(b,'idle');
    }).observe(document.documentElement,{attributes:true,attributeFilter:['lang']});
    window.addEventListener('pagehide',()=>stop());
    document.addEventListener('visibilitychange',()=>{ if (document.hidden) stop(); });
    document.addEventListener('keydown',e=>{ if(e.key==='Escape') stop(); });
  }
  if (document.readyState==='loading') document.addEventListener('DOMContentLoaded',mount,{once:true});
  else mount();
})();
