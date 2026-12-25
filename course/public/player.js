const slider = document.querySelector("input");
const play = document.querySelector("[data-play]");
const back = document.querySelector("[data-back]");
const next = document.querySelector("[data-next]");
const frames = document.querySelectorAll("[data-frame]");
const output = document.querySelector("output");
const last = frames.length - 1;
let timer;

function pause() {
  clearInterval(timer);
  timer = null;
  play.textContent = "Play";
}

function show(step) {
  slider.value = step;
  frames.forEach((frame, i) => { frame.hidden = i !== step; });
  back.disabled = step === 0;
  next.disabled = step === last;
  output.textContent = `Step ${step} / ${last}`;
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
  play.textContent = "Pause";
  timer = setInterval(() => show(slider.valueAsNumber + 1), 1000);
};
show(slider.valueAsNumber);
if (window.frameElement) {
  new ResizeObserver(([entry]) => {
    window.frameElement.style.height = `${Math.ceil(entry.contentRect.height) + 2}px`;
  }).observe(document.body);
}
