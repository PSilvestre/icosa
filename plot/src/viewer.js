const frames = document.querySelectorAll("section")
const slider = document.querySelector("input")
const statusLine = document.querySelector("output")
let frame = frames[0]
let pinned = null

function highlight(key) {
    const neighbors = new Set()
    for (const edge of frame.querySelectorAll("[data-from]")) {
        const {from, to} = edge.dataset
        const hit = key === from || key === to
        if (hit) neighbors.add(key === from ? to : from)
        edge.classList.toggle("linked", hit)
        edge.classList.toggle("dim", !!key && !hit)
    }
    let label
    for (const point of frame.querySelectorAll("[data-key]")) {
        const hit = point.dataset.key === key
        const related = !hit && neighbors.has(point.dataset.key)
        if (hit) label = point.getAttribute("aria-label")
        point.classList.toggle("selected", hit)
        point.classList.toggle("related", related)
        point.classList.toggle("dim", !!key && !hit && !related)
    }
    statusLine.textContent = label
        ? label + (pinned ? " · Esc to clear" : " · Click to pin")
        : "Select a point to follow its connections."
}

function show() {
    frame.hidden = true
    if (slider) {
        frame = frames[slider.valueAsNumber]
        document.querySelector("b").textContent = frame.dataset.caption
        slider.setAttribute("aria-valuetext", frame.dataset.caption)
    }
    frame.hidden = false
    const points = frame.querySelectorAll("[data-key]")
    statusLine.hidden = !points.length
    if (![...points].some(p => p.dataset.key === pinned)) pinned = null
    highlight(pinned)
}

const keyOf = target => target.closest("[data-key]")?.dataset.key ?? null
function toggle(key) {
    pinned = pinned === key ? null : key
    highlight(pinned)
}
for (const event of ["pointerover", "focusin"]) {
    document.addEventListener(event, e => {
        if (!pinned) highlight(keyOf(e.target))
    })
}
document.addEventListener("click", e => {
    if (e.target.closest("section")) toggle(keyOf(e.target))
})
document.addEventListener("keydown", e => {
    if (e.key === "Escape") toggle(null)
    if (keyOf(e.target) && (e.key === "Enter" || e.key === " ")) {
        e.preventDefault()
        toggle(keyOf(e.target))
    }
})
slider?.addEventListener("input", show)
show()
