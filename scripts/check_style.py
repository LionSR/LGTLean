#!/usr/bin/env python3
"""Check the rules of style that neither Lean nor Mathlib's linters check.

    python3 scripts/check_style.py            # the check run in CI
    python3 scripts/check_style.py --update   # rewrite scripts/style_exceptions.txt

Rules, by the name used in the list of exceptions:

* `linter`: no file turns a linter off; `set_option linter.x false in` needs a comment on the line above
  that says why.
* `option`: an option that raises a limit of Lean or changes unification (`maxHeartbeats`, `maxRecDepth`,
  `backward.*`, ...) is set for one declaration, with a comment on the line above that says why.
* `spacing`: a space after every comma, and around `+ * / ^ = < ≤ |` in the forms the formatter of the
  repository has normalized.
* `proof-length`: no declaration is longer than 100 lines.
* `module-doc`: the module docstring has a title and at least two lines of text.
* `migration`: a docstring does not say that the file is to move to another library; that is recorded in
  `docs/upstream.md`.
* `quoted-name`: the declarations quoted in docstrings exist; `scripts/check_doc_references.py` checks it.

`scripts/style_exceptions.txt` lists the files that break a rule today. The list may only become shorter:
fix the file and delete its line. It is not a place to register new files.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXCEPTIONS = ROOT / "scripts" / "style_exceptions.txt"
MAX_DECLARATION = 100
README_LINES = 300

COMMENT = re.compile(r"/-.*?-/|--[^\n]*|\"(?:\\.|[^\"\\])*\"", re.S)
OPTION = re.compile(r"^\s*set_option\s+(\S+)\s+\S+(\s+in)?\s*$", re.M)
LIMIT = re.compile(r"(maxHeartbeats|maxRecDepth|maxSynthPendingDepth|synthInstance\..*|backward\..*)$")
COMMA = re.compile(r",(?=[\w(⟨‖←?][^ ]?)(?!\*)")
TIGHT = re.compile(r"(?<=[\w)\]⟩])[*+=<≤|](?=[\w(⟨])")
MODULE_DOC = re.compile(r"/-!(.*?)-/", re.S)
MIGRATION = re.compile(r"\b(?:belongs?|moves?|moved|go(?:es)?)\b[^.]{0,80}\b(?:QICLean|TNLean)\b")
START = re.compile(r"^(?:@\[.*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                   r"(?:theorem|lemma|def|instance|abbrev)\b")
TOPLEVEL = re.compile(r"^(?:\S)")


def blank(match: re.Match[str]) -> str:
    """Replace a comment by blanks, keeping the line breaks."""
    return re.sub(r"[^\n]", " ", match[0])


def problems(path: Path) -> list[tuple[str, int, str]]:
    """The violations in one file: rule, line, message."""
    text = path.read_text(encoding="utf-8")
    code = COMMENT.sub(blank, text)
    lines, code_lines = text.split("\n"), code.split("\n")
    found = []

    def line(position: int) -> int:
        return text.count("\n", 0, position) + 1

    for m in OPTION.finditer(code):
        number = line(m.start(1))
        explained = lines[number - 2].strip().startswith("--")
        rule = "linter" if m[1].startswith("linter.") else "option" if LIMIT.match(m[1]) else None
        if rule and not (m[2] and explained):
            found.append((rule, number, f"`{m[1]}` needs `in` and a comment with the reason"))
    for number, content in enumerate(code_lines, 1):
        if COMMA.search(content) or TIGHT.search(content) and "notation" not in content:
            found.append(("spacing", number, "missing space"))
            break
    start = None
    for number, content in enumerate([*code_lines, "end"], 1):
        if start and TOPLEVEL.match(content):
            last = number - 1
            while not code_lines[last - 1].strip():
                last -= 1
            if last - start + 1 > MAX_DECLARATION:
                found.append(("proof-length", start, f"declaration of {last - start + 1} lines"))
            start = None
        if START.match(content):
            start = number
    doc = MODULE_DOC.search(text)
    body = [x for x in doc[1].split("\n") if x.strip() and not x.startswith("#")] if doc else []
    if len(body) < 2:
        found.append(("module-doc", 1, "no module docstring that explains the file"))
    for m in re.finditer(r"/-[-!].*?-/", text, re.S):
        if hit := MIGRATION.search(m[0]):
            found.append(("migration", line(m.start() + hit.start()), "remark on a later move"))
            break
    return found


def main() -> int:
    exceptions = set(EXCEPTIONS.read_text().split("\n")) if EXCEPTIONS.exists() else set()
    used, errors = set(), []
    for path in sorted((ROOT / "LGTLean").rglob("*.lean")):
        name = str(path.relative_to(ROOT))
        for rule, number, message in problems(path):
            key = f"{rule} {name}"
            used.add(key)
            if key not in exceptions:
                errors.append(f"{name}:{number}: {rule}: {message}")
    if "--update" in sys.argv:
        EXCEPTIONS.write_text("\n".join(sorted(used)) + "\n")
        print(f"{len(used)} exceptions written")
        return 0
    if (length := len((ROOT / "README.md").read_text().split("\n"))) > README_LINES:
        errors.append(f"README.md: {length} lines; results belong in docs/results/")
    print("\n".join(errors))
    stale = {x for x in exceptions if x and not x.startswith(("#", "quoted-name"))} - used
    print("\n".join(f"fixed, delete from style_exceptions.txt: {x}" for x in sorted(stale)))
    print(f"{len(errors)} problems, {len(used & exceptions)} exceptions in use")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
