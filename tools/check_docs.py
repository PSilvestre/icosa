"""Check local links, heading anchors and private details in the tracked documentation."""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PRIVATE = re.compile(r"/(?:home|Users)/\w+|docs/agent_docs/\w+")
LINK = re.compile(r"\]\(<?([^)\s>]+)>?[^)]*\)|(?:src|srcset|href)=\"([^\"]+)\"")


def prose(path):
    """The lines of a page outside fenced code."""
    fenced = False
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.lstrip().startswith("```"):
            fenced = not fenced
        elif not fenced:
            yield line


def anchors(path):
    found, seen = set(), {}
    for line in prose(path):
        found.update(re.findall(r"\bid=\"([^\"]+)\"", line))
        if heading := re.match(r"#+ (.*)", line):
            text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading[1]).lower()
            slug = re.sub(r"[^\w\- ]", "", text).strip().replace(" ", "-")
            count = seen[slug] = seen.get(slug, -1) + 1
            found.add(f"{slug}-{count}" if count else slug)
    return found


def problems(page):
    for line in prose(page):
        for private in PRIVATE.findall(line):
            yield f"private path {private}"
        for target in (a or b for a, b in LINK.findall(line)):
            if re.match(r"[a-z]+:", target):
                continue
            name, _, anchor = target.partition("#")
            other = page.parent / name if name else page
            if not other.exists():
                yield f"missing file {target}"
            elif anchor and other.suffix == ".md" and anchor not in anchors(other):
                yield f"missing heading {target}"


def main():
    listing = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.md"]
    names = subprocess.check_output(listing, cwd=ROOT, text=True).split("\0")
    pages = [ROOT / name for name in names if name and (ROOT / name).exists()]
    found = [f"{page.relative_to(ROOT)}: {text}" for page in pages for text in problems(page)]
    print("\n".join(found) or f"{len(pages)} pages checked")
    return bool(found)


if __name__ == "__main__":
    sys.exit(main())
