const style = `
  .farkas {
    --safe: light-dark(#09766e, #68d6c6);
    --early: light-dark(#b63d20, #ff977e);
    --base: light-dark(white, #17191c);
    --line: color-mix(in srgb, currentColor 18%, transparent);
    font: 15px/1.5 system-ui, sans-serif;
    font-variant-numeric: tabular-nums;
    border-block: 1px solid var(--line);
    padding-block: 14px;
    container-type: inline-size;
  }
  .farkas .plots { display: grid; grid-template-columns: repeat(2, 1fr); gap: 20px }
  .farkas header, .farkas footer, .farkas .choices {
    display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
  }
  .farkas header, .farkas footer { justify-content: space-between }
  .farkas header { padding: 0 5px 6px }
  .farkas header span { font: italic 18px Georgia, serif }
  .farkas svg { display: block; width: 100%; overflow: visible; fill: currentColor }
  .farkas svg text { font-size: 13px; text-anchor: middle; user-select: none }
  .farkas svg .axis { font: italic 19px Georgia, serif }
  .farkas [role=application] { cursor: crosshair; touch-action: none }
  .farkas [role=application]:active { cursor: grabbing }
  .farkas [role=application] .handle { cursor: grab }
  .farkas .caption { text-align: center; font-size: 14px }
  .farkas .early { color: var(--early) }
  .farkas .late { color: var(--safe) }
  .farkas footer { border-top: 1px solid var(--line); margin-top: 15px; padding-top: 12px }
  .farkas button {
    background: transparent; color: inherit; border: 1px solid var(--line);
    border-radius: 4px; padding: 5px 12px; font: inherit; cursor: pointer;
  }
  .farkas button:hover, .farkas button[aria-pressed=true] {
    background: color-mix(in srgb, currentColor 8%, transparent);
    border-color: currentColor;
  }
  .farkas .example { font-variant-numeric: tabular-nums }
  @container (max-width: 630px) {
    .farkas .plots { grid-template-columns: 1fr; gap: 22px }
    .farkas svg { max-width: 340px; margin: auto }
    .farkas header { justify-content: center; gap: 18px }
    .farkas footer { justify-content: center; text-align: center }
  }
`;

const number = n => String(n).replace("-", "−");
const term = (n, name) => n === 0 ? "" :
  ` ${n < 0 ? "−" : "+"} ${Math.abs(n) === 1 ? "" : Math.abs(n)}${name}`;

function plane(low, high, horizontal, vertical) {
  const scale = 252 / (high - low);
  const x = n => 44 + (n - low) * scale;
  const y = n => 268 - (n - low) * scale;
  const polygon = points => points.map(([u, v]) => `${x(u)},${y(v)}`).join(" ");
  let grid = "";
  for (let i = low; i <= high; i++) {
    grid += `
      <path d="M${x(i)} 16v252 M44 ${y(i)}h252" stroke="currentColor"
        opacity="${i === 0 ? 0.55 : 0.13}" />
      <text x="${x(i)}" y="289">${number(i)}</text>
      <text x="25" y="${y(i) + 4}">${number(i)}</text>`;
  }
  grid += `<text class="axis" x="319" y="${y(0)+5}">${horizontal}</text>
           <text class="axis" x="${x(0)}" y="5">${vertical}</text>`;
  return { x, y, scale, grid, polygon };
}

const left = plane(-4, 4, "a", "b");
const right = plane(0, 6, "x", "y");
const triangle = [[0, 0], [6, 0], [6, 6]];

function drawTriangle(points, a, b) {
  const { x, y, grid, polygon } = right;
  const delay = ([i, j]) => 6 + a*i + b*j;
  const early = [];
  const boundary = [];
  for (const [k, p] of triangle.entries()) {
    const q = triangle[(k + 1) % 3];
    const d = delay(p);
    if (d <= 0) early.push(p);
    if (d === 0) boundary.push(p);
    if (d * delay(q) < 0) {
      const t = d / (d - delay(q));
      const cut = p.map((v, i) => v + t * (q[i] - v));
      early.push(cut);
      boundary.push(cut);
    }
  }
  let drawing = `${grid}
    <polygon points="${polygon(triangle)}" fill="var(--safe)" fill-opacity=".09"
      stroke="currentColor" stroke-width="1.3"/>
    <polygon points="${polygon(early)}" fill="var(--base)"/>
    <polygon points="${polygon(early)}" fill="var(--early)" fill-opacity=".18"/>
    <polyline points="${polygon(boundary)}" fill="none" stroke="currentColor"
      stroke-width="1.6" stroke-dasharray="5 4"/>`;
  let reversed = 0, tied = 0;
  for (const p of points) {
    const d = delay(p);
    if (d < 0) reversed++;
    if (d === 0) tied++;
    const mark = d < 0
      ? '<path d="M-5 -5L5 5 M-5 5L5 -5" stroke="var(--early)" stroke-linecap="round" stroke-width="3"/>'
      : d === 0
      ? '<circle r="6" stroke="currentColor" stroke-width="2.5" fill="var(--base)"/>'
      : '<circle r="4.6" fill="var(--safe)"/>';
    drawing += `<g transform="translate(${x(p[0])},${y(p[1])})" data-point="${p}">
      <title>(${p}) · Δ = ${number(d)}</title><circle r="12" fill="transparent"/>${mark}</g>`;
  }
  const late = points.length - reversed - tied;
  const counts = `<span class="early">✕ ${reversed} early</span> &nbsp;
    ○ ${tied} tied &nbsp; <span class="late">● ${late} later</span>`;
  return { drawing, counts };
}

function diagram(a, b, points, live) {
  const {drawing, counts} = drawTriangle(points, a, b);
  return `<style>${style}</style>
    <div class="farkas">
      <div class="plots">
        <div>
          <header><strong>Schedule coefficients</strong><span class="pair">a = ${number(a)}, b = ${number(b)}</span></header>
          <svg viewBox="0 -9 340 311" ${live
            ? 'tabindex="0" role="application" aria-label="Schedule coefficients. Use arrow keys to change a and b."'
            : 'role="img" aria-label="Schedule coefficients and feasible region"'}>
            ${left.grid}
            <polygon points="${left.polygon([[-1,4],[4,4],[4,-4],[3,-4],[-1,0]])}"
              fill="var(--safe)" fill-opacity=".13"/>
            <polyline points="${left.polygon([[-1,4],[-1,0],[3,-4]])}"
              stroke="var(--safe)" fill="none" stroke-width="2"/>
            <g class="handle" transform="translate(${left.x(a)},${left.y(b)})">
              <circle r="15" opacity=".14"/>
              <circle r="9" stroke="var(--base)" stroke-width="2.5"/>
            </g>
          </svg>
          <div class="caption late">Shaded region · no reversals</div>
        </div>
        <div>
          <header><strong>Readers</strong><span class="formula">Δ = 6${term(a,"x")}${term(b,"y")}</span></header>
          <svg viewBox="0 -9 340 311" role="img" aria-label="Reader delays">${drawing}</svg>
          <div class="caption counts" aria-live="polite">${counts}</div>
        </div>
      </div>
      ${live ? `<footer>
        <div class="choices">Try
          ${[-3,-2,-1].map(b => `<button data-b="${b}">(1, ${number(b)})</button>`).join("")}
        </div>
        <span class="example"></span>
      </footer>` : ""}
    </div>`;
}

export function snapshot({coefficients: [a, b], points}) {
  return diagram(a, b, points, false);
}

function render({ el, model }) {
  el.innerHTML = diagram(...model.get("coefficients"), model.get("points"), true);
  const find = selector => el.querySelector(selector);
  const plane = find('[role="application"]');
  const plot = find('[role="img"]');
  const points = model.get("points");

  function update() {
    const [a, b] = model.get("coefficients");
    find(".pair").textContent = `a = ${number(a)}, b = ${number(b)}`;
    find(".handle").setAttribute("transform", `translate(${left.x(a)},${left.y(b)})`);
    find(".formula").textContent = `Δ = 6${term(a,"x")}${term(b,"y")}`;
    const corner = 6 + 6*a + 6*b;
    const order = corner < 0 ? "reversal" : corner === 0 ? "tie" : "after the write";
    find(".example").textContent = `At (6, 6), Δ = ${number(corner)} · ${order}`;
    const {drawing, counts} = drawTriangle(points, a, b);
    plot.innerHTML = drawing;
    find(".counts").innerHTML = counts;
    plot.setAttribute("aria-label", `a = ${a}, b = ${b}. ${find(".counts").textContent}`);
    for (const btn of el.querySelectorAll("button")) {
      btn.setAttribute("aria-pressed", a === 1 && b === Number(btn.dataset.b));
    }
  }
  function select(a, b) {
    const next = [a, b].map(v => Math.min(4, Math.max(-4, Math.round(v))));
    if (next.every((v, i) => v === model.get("coefficients")[i])) return;
    model.set("coefficients", next);
    model.save_changes();
  }
  function drag(e) {
    const pt = new DOMPoint(e.clientX, e.clientY).matrixTransform(plane.getScreenCTM().inverse());
    select((pt.x - left.x(0)) / left.scale, (left.y(0) - pt.y) / left.scale);
  }
  plane.onpointerdown = e => {
    plane.setPointerCapture(e.pointerId);
    drag(e);
  };
  plane.onpointermove = e => {
    if (plane.hasPointerCapture(e.pointerId)) drag(e);
  };
  plane.onkeydown = e => {
    const [a, b] = model.get("coefficients");
    const keys = {ArrowLeft:[a-1,b], ArrowRight:[a+1,b], ArrowUp:[a,b+1], ArrowDown:[a,b-1]};
    if (!keys[e.key]) return;
    e.preventDefault();
    select(...keys[e.key]);
  };
  for (const btn of el.querySelectorAll("button")) {
    btn.onclick = () => select(1, Number(btn.dataset.b));
  }
  model.on("change:coefficients", update);
  update();
  return () => model.off("change:coefficients", update);
}

export default { render };
