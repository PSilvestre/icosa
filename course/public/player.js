function attach(figure) {
  const frames = figure.querySelectorAll("[data-frame]");
  const rounds = Number(figure.dataset.rounds);
  const items = figure.querySelectorAll("[data-round]");
  const last = rounds || frames.length - 1;
  const unit = rounds ? "Round" : "Step";
  const controls = document.createElement("div");
  controls.className = "playback";
  controls.innerHTML = `
    <button type="button" data-play>Play</button>
    <button type="button" data-back aria-label="Previous ${unit.toLowerCase()}">−</button>
    <input aria-label="${unit}" type="range" min="0" max="${last}">
    <button type="button" data-next aria-label="Next ${unit.toLowerCase()}">+</button>
    <output aria-live="polite"></output>`;
  figure.querySelector(".question").after(controls);
  const slider = controls.querySelector("input");
  const play = controls.querySelector("[data-play]");
  const back = controls.querySelector("[data-back]");
  const next = controls.querySelector("[data-next]");
  const output = controls.querySelector("output");
  let timer;

  function pause() {
    clearInterval(timer);
    timer = null;
    play.textContent = "Play";
  }

  function show(step) {
    slider.value = step;
    frames.forEach((frame, i) => { frame.hidden = i !== step; });
    for (const cell of items) {
      const round = Number(cell.dataset.round);
      cell.classList.toggle("serving", round === step);
      cell.classList.toggle("pending", step > 0 && round > step);
    }
    back.disabled = step === 0;
    next.disabled = step === last;
    output.textContent = rounds && !step ? "All rounds" : `${unit} ${step} / ${last}`;
    slider.setAttribute("aria-valuetext", output.textContent);
    if (step === last) pause();
  }

  function seek(offset) {
    pause();
    show(slider.valueAsNumber + offset);
  }

  back.onclick = () => seek(-1);
  next.onclick = () => seek(1);
  slider.oninput = () => seek(0);
  play.onclick = () => {
    if (timer) return pause();
    if (slider.valueAsNumber === last) show(0);
    if (rounds && !slider.valueAsNumber) show(1);
    play.textContent = "Pause";
    timer = setInterval(() => show(slider.valueAsNumber + 1), 1000);
  };
  show(rounds ? 0 : Number(figure.querySelector("[data-frame]:not([hidden])").dataset.frame));
}

document.querySelectorAll(".ic-figure[data-rounds], .ic-figure:has(> [data-frame][hidden])").forEach(attach);
if (window.frameElement) {
  new ResizeObserver(([entry]) => {
    window.frameElement.style.height = `${Math.ceil(entry.contentRect.height) + 2}px`;
  }).observe(document.body);
}
