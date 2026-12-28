// Shows the description of a name when the mouse is over it, or when it has the keyboard focus.
// Names in a description have descriptions too, so the open windows form a stack: each one but the
// first belongs to a name in the window before it.
const tips = []; // { name, box }, outermost first
let timer = 0;

function later(f, ms) { clearTimeout(timer); timer = setTimeout(f, ms); }

// Close all windows but the first n.
function keep(n) {
  clearTimeout(timer);
  while (tips.length > n) {
    const t = tips.pop();
    t.name.classList.remove("open");
    t.box.remove();
  }
}

// The number of windows up to the one that contains el: 0 for the text of the page.
const depth = el => tips.findIndex(t => t.box.contains(el)) + 1;

function show(name) {
  const n = depth(name);
  if (tips[n] && tips[n].name === name) return keep(n + 1);
  keep(n);
  const box = document.createElement("div");
  box.className = "tip";
  box.append(document.getElementById("d" + name.dataset.s).content.cloneNode(true));
  document.body.append(box);
  name.classList.add("open");
  tips.push({ name, box });
  // below the name if there is room, and otherwise on the side with more room
  const r = name.getClientRects()[0], gap = 4, edge = 8;
  const below = innerHeight - r.bottom - gap - edge, above = r.top - gap - edge;
  const down = box.offsetHeight <= below || below >= above;
  box.style.maxHeight = Math.min(innerHeight * 0.6, down ? below : above) + "px";
  box.style.left = Math.max(edge, Math.min(r.left, innerWidth - box.offsetWidth - edge)) + "px";
  box.style.top = (down ? r.bottom + gap : r.top - gap - box.offsetHeight) + "px";
}

document.addEventListener("mouseover", e => {
  const name = e.target.closest("[data-s]");
  // The delay lets the mouse cross other names on its way into a window.
  if (name) later(() => show(name), 150);
  // Inside a window, only the windows opened from it close.
  else { const n = depth(e.target); later(() => keep(n), 200); }
});
document.documentElement.addEventListener("mouseleave", () => later(() => keep(0), 200));
document.addEventListener("focusin", e => {
  const name = e.target.closest("[data-s]");
  if (name && name.matches(":focus-visible")) show(name);
});
document.addEventListener("focusout", () => {
  if (!tips.some(t => t.box.matches(":hover"))) later(() => keep(0), 200);
});
document.addEventListener("keydown", e => { if (e.key === "Escape") keep(tips.length - 1); });
document.addEventListener("click", e => { if (e.target.closest("a[href]")) keep(0); });
document.addEventListener("scroll", e => keep(depth(e.target)), true);
addEventListener("resize", () => keep(0));

const box = document.getElementById("comments");
const toggle = () => { keep(0); document.body.classList.toggle("comments", box.checked); };
box.addEventListener("change", toggle);
toggle();
