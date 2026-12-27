// Optional written display. Never convert a whole multi-block number to a JS Number.
window.numberCodec = function numberCodec(places) {
  const invalid = message => { throw new RangeError(message); };
  const decimal = Object.create(null);
  const word = Object.create(null);
  for (const [label, value] of Object.entries(places)) {
    if (!/^[аэиоупбтквсмнрл]+$/.test(label) || label === 'па' ||
        !Number.isInteger(value) || !/^(?:0|[1-9]0{0,6})$/.test(String(value)) || word[value]) {
      invalid('Invalid place vocabulary');
    }
    decimal[label] = String(value);
    word[value] = label;
  }
  if (Object.keys(word).length !== 64) invalid('Incomplete place vocabulary');

  function spell(digits) {
    if (!/^(?:0|[1-9][0-9]{0,6})$/.test(digits)) invalid('Invalid decimal block');
    if (digits === '0') return word[0];
    const terms = [];
    for (let i = 0; i < digits.length; i++) {
      if (digits[i] !== '0') terms.push(word[digits[i].padEnd(digits.length - i, '0')]);
    }
    return terms.join(' ');
  }

  function block(terms, encode) {
    if (!terms.length || terms.length > 7) invalid('Invalid number of places');
    if (!encode && terms.length === 1 && /^[0-9]/.test(terms[0])) return spell(terms[0]);
    // Fill each place once, leaving the skipped digits at zero.
    const digits = Array(7).fill('0');
    let previous = -1;
    for (const label of terms) {
      const place = decimal[label];
      if (!place || (place === '0' && terms.length !== 1)) invalid('Expected place words');
      const index = 7 - place.length;
      if (index <= previous) invalid('Places must descend');
      digits[index] = place[0];
      previous = index;
    }
    const short = digits.join('').replace(/^0+(?=[0-9])/, '');
    return encode && short.length < terms.join('').length ? short : terms.join(' ');
  }

  function convert(text, encode) {
    if (typeof text !== 'string' || !text.trim() || text.includes('  ')) invalid('Invalid Laiu text');
    const tokens = text.match(/‹[A-Z][A-Za-z0-9]*(?:[-' ][A-Za-z0-9]+)*›|[аэиоупбтквсмнрл]+|[0-9]+|[ «».,()!?—]/g);
    if (!tokens || tokens.join('') !== text) invalid('Unsupported character or malformed name');
    const output = [];
    let terms = [];
    let afterSeparator = false;
    let previous = '';
    const lexical = t => /^[аэиоупбтквсмнрл0-9‹]/.test(t);
    function finish() {
      output.push(block(terms, encode));
      terms = [];
    }
    // Defer spaces inside numbers so a block may shrink to one token.
    for (const token of tokens) {
      if (lexical(previous) && lexical(token)) invalid('Missing space between tokens');
      if (token === 'па') {
        if (!afterSeparator && (terms[0] === '0' || terms[0] === word[0])) invalid('Zero leading block');
        finish();
        output.push(' па ');
        afterSeparator = true;
      } else if (decimal[token] || /^[0-9]/.test(token)) {
        terms.push(token);
      } else if (token !== ' ' || !(terms.length || afterSeparator)) {
        if (terms.length || afterSeparator) {
          finish();
          if (previous === ' ') output.push(' ');
          afterSeparator = false;
        }
        output.push(token);
      }
      previous = token;
    }
    if (terms.length || afterSeparator) {
      finish();
      if (previous === ' ') output.push(' ');
    }
    const result = output.join('');
    if (/[0-9][.,][0-9]/.test(encode ? result : text)) invalid('Ambiguous numeric punctuation');
    return result;
  }
  return {compact: text => convert(text, true), expand: text => convert(text, false)};
};
