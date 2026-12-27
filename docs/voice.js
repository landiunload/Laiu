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
    const {audio,button,done,timer} = active;
    active = null;
    clearTimeout(timer);
    audio.onended = audio.onerror = audio.onplaying = null;
    audio.pause();
    audio.removeAttribute('src');
    audio.load();
    if (button) paint(button,state==='ended'?'idle':state);
    if (done) done(state==='idle'?'stopped':state);
  }
  function start(form,button,done) {
    if (!Object.hasOwn(clips,form) || !clips[form]) {
      if (button) paint(button,'failed');
      if (done) done('failed');
      return;
    }
    const audio = new Audio();
    const token = active = {button,audio,done};
    const finish = state => { if (active===token) stop(state); };
    let heard = false;
    audio.onplaying = () => { heard=true; };
    audio.onended = () => finish(heard && audio.currentTime>0 ? 'ended':'failed');
    audio.onerror = () => finish('failed');
    if (button) paint(button,'playing');
    // A stalled local decoder must never count as a completed listening trial.
    if (done) token.timer = setTimeout(()=>finish('failed'),30000);
    audio.src = 'data:audio/mpeg;base64,'+clips[form];
    audio.play().catch(()=>finish('failed'));
  }
  function playBlind(form,done) {
    // No answer-bearing attributes, tooltips or labels on a blind prompt.
    stop();
    start(form,null,done);
  }
  window.laiuVoice = Object.freeze({playBlind,stop:()=>stop()});
  function play(event) {
    event.stopPropagation();
    const button = event.currentTarget;
    const same = active?.button===button;
    stop();
    if (same) return;
    start(button.previousElementSibling.dataset.utterance,button);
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
      if (!active?.button) return;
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
