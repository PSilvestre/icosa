// The same clock drives the frame checks and the lossless WebP export.
const mint = '#5ae2c1', gold = '#ffcb79', white = '#f2fafb', dim = '#adcad2';
const bg = '#091e29', mono = 'DejaVu Sans Mono';
const paint = layer => layer === 'A' ? mint : gold;
const clamp = x => Math.min(1, Math.max(0, x));

function label(x, y, text, size, color = white, weight = 500, anchor = 'start', font = 'Inter, sans-serif') {
  return `<text x="${x}" y="${y}" font-family="${font}" text-anchor="${anchor}"
    font-size="${size}" font-weight="${weight}" fill="${color}">${text}</text>`;
}

function box(x, y, w, h, fill, r = 0) {
  return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${fill}"/>`;
}

function arrow(x, y, vertical, color, progress) {
  const length = (vertical ? 47 : 27) * progress;
  return `<path d="M0 0 H${length} m-6 -6 l6 6 -6 6" stroke="${color}" stroke-width="2.6"
    stroke-linecap="round" fill="none" transform="translate(${x} ${y}) rotate(${vertical ? 90 : 0})"/>`;
}

function calls(order) {
  const count = {A: 0, B: 0};
  return Array.from(order, layer => layer + (++count[layer]));
}

function network(plan, step, phase, seconds) {
  const order = plan?.order ?? '';
  const intro = !order;
  const sequence = calls(order);
  let svg = '';
  for (const [layer, y] of [['A', 218], ['B', 326]]) {
    const color = paint(layer);
    svg += label(44, y + 8, 'Layer ' + layer, 22, color, 650);
    for (let i = 0; i < 6; i++) {
      const x = 176 + i * 84;
      const call = sequence.indexOf(layer + (i + 1));
      const active = !intro && call === step;
      const done = !intro && call <= step;
      const released = layer === 'A' && done && !plan.trace[step].live.includes(i);
      const horizontal = intro ? clamp((seconds - i * .24) * 3) : 1;
      const down = intro ? clamp((seconds - 1.65 - i * .18) * 3) : 1;
      const stroke = active ? white : done || intro ? color : '#42616f';
      if (i && horizontal) svg += arrow(x - 56, y, false, stroke, horizontal);
      if (layer === 'B' && down) svg += arrow(x, 248, true, intro ? mint : stroke, down);
      if (active) svg += `<circle cx="${x}" cy="${y}" r="${32 - 4 * phase}" fill="none" stroke="white" stroke-width="2"/>`;
      svg += `<circle cx="${x}" cy="${y}" r="22" stroke="${stroke}" stroke-width="2"
        fill="${released ? '#1a4244' : done ? color : bg}"/>`;
      svg += label(x, y + 8, i + 1, 23, released ? mint : done ? bg : intro ? color : dim, 660, 'middle');
    }
  }
  return svg;
}

function sequence(order, step, x, y, width, height) {
  const stride = width / order.length;
  return Array.from(order, (layer, i) => {
    const ink = paint(layer);
    const fill = i <= step ? ink : layer === 'A' ? '#204b4d' : '#4c463a';
    return box(x + i * stride, y, stride - 3, height, fill, 2);
  }).join('');
}

function measurements(report, plan, step) {
  const trace = plan?.trace.slice(0, step + 1);
  const states = trace ? Math.max(0, ...trace.map(row => row.live.length)) : 1;
  const loads = trace ? trace.at(-1)?.loads ?? 0 : 1;
  return label(710, 202, plan ? 'Peak A state' : 'One A state', 22, dim) +
    label(708, 248, states * report.stateBytes / 1024 + ' KiB', 39, mint, 650) +
    label(710, 310, plan ? 'Weights copied' : 'One weight load', 22, dim) +
    label(708, 356, loads * report.weightBytes / 1024 + ' KiB', 39, gold, 650);
}

function comparison(report, t) {
  let svg = label(44, 290, 'Peak A state', 23, dim) +
    label(44, 349, 'Weights copied', 23, dim) +
    label(44, 456, 'Sum', 26, white, 600);
  for (const [i, plan] of report.story.entries()) {
    const x = 356 + i * 230;
    const state = plan.peak / 1024;
    const copied = plan.loads * report.weightBytes / 1024;
    svg += label(x, 184, ['Pairs', 'Layer by layer', 'Groups of three'][i], 24, white, 550, 'middle');
    svg += sequence(plan.order, 11, x - 88, 207, 179, 18);
    svg += label(x, 290, state + ' KiB', 26, mint, 550, 'middle');
    svg += label(x, 349, copied + ' KiB', 26, gold, 550, 'middle');
    svg += label(x, 456, (state + copied).toLocaleString('en-GB') + ' KiB', 32,
      i === 2 ? white : dim, i === 2 ? 750 : 450, 'middle');
  }
  return svg + box(44, 388, 872 * clamp(t * 3), 2, '#365661');
}

function draw(report, time) {
  const scene = [5, 10, 15, 21].filter(s => time >= s).length;
  const t = time - [0, 5, 10, 15, 21][scene];
  const [lead, claim, code] = [
    ['One RNN, ', report.count + ' legal schedules', 'icosa.rank(json.dumps(request))'],
    ['Pairs minimise ', 'peak state', 'minimize(peak, copied)'],
    ['One switch ', 'minimises weight loads', 'minimize(copied)'],
    ['Groups of three ', 'minimise the sum', 'minimize({"sum": [peak, copied]})'],
    [report.count + ' schedules, ', 'identical outputs', ''],
  ][scene];
  let svg = box(0, 0, 960, 540, bg) +
    label(42, 77, lead + '<tspan font-weight="720">' + claim + '</tspan>', 41, white, 420);
  if (scene === 4) {
    svg += comparison(report, t);
  } else {
    const plan = report.story[scene - 1];
    const clock = (t - (scene === 3 ? 1 : .5)) / .3;
    const step = Math.min(11, Math.max(-1, Math.floor(clock + .0001)));
    const phase = clamp((clock - step) * 1.5);
    svg += label(44, 125, code, 25, dim, 400, 'start', mono);
    svg += network(plan, step, phase, t);
    svg += measurements(report, plan, step);
    if (!plan) {
      svg += label(44, 467, 'Each layer switch reloads the weights.', 28, white, 500);
    } else {
      svg += sequence(plan.order, step, 44, 440, 875, 35);
    }
  }
  document.querySelector('#frame').innerHTML = svg;
}
