function attachStudy(study) {
  const cases = study.querySelectorAll(".switch button");
  const views = study.querySelectorAll(".view");
  const corner = study.querySelector("#corner-work");

  function select(index) {
    cases.forEach((button, i) => button.setAttribute("aria-pressed", i === index));
    views.forEach((view, i) => view.hidden = i !== index);
    if (corner) {
      corner.textContent = views[index].querySelector("[data-corner]").dataset.corner;
      for (const row of study.querySelectorAll(".visual > table tr")) {
        [...row.cells].forEach((cell, i) => cell.classList.toggle("current", i === index + 3));
      }
    }
  }

  cases.forEach((button, i) => button.addEventListener("click", () => select(i)));
  if (cases.length) select(0);

  const toggles = study.querySelectorAll(".widths button");
  for (const toggle of toggles) {
    toggle.addEventListener("click", () => {
      const expand = toggle.getAttribute("aria-expanded") !== "true";
      toggles.forEach(button => button.setAttribute("aria-expanded", expand));
    });
  }

  const choices = study.querySelector(".choices");
  const solution = study.querySelector(".solution");
  const feedback = study.querySelector(".feedback");
  const correct = choices.querySelector('[data-right="1"]');
  for (const choice of choices.children) {
    choice.addEventListener("click", () => {
      for (const option of choices.children) option.setAttribute("aria-pressed", option === choice);
      choices.classList.add("revealed");
      feedback.classList.toggle("miss", choice !== correct);
      feedback.textContent = choice === correct
        ? "Correct"
        : `You chose “${choice.textContent}”. The answer is “${correct.textContent}”.`;
      solution.querySelector(".hint").textContent = choice.dataset.hint ? choice.dataset.hint + " " : "";
      solution.hidden = false;
    });
  }
}

document.querySelectorAll("[data-study]").forEach(attachStudy);
if (window.frameElement) {
  new ResizeObserver(([entry]) => {
    window.frameElement.style.height = `${Math.ceil(entry.contentRect.height) + 2}px`;
  }).observe(document.body);
}
