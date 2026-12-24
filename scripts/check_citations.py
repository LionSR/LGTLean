#!/usr/bin/env python3
"""Compare the citations of arXiv sources with the sources in ``Papers/``.

    python3 scripts/fetch_papers.py      # once
    python3 scripts/check_citations.py

For every Lean file, note and document the script reports

* an arXiv identifier that ``scripts/fetch_papers.py`` does not list, or a
  version other than the pinned one;
* a LaTeX label quoted directly after an arXiv identifier, or of the form
  ``eq:name``, that no source cited in the file defines, or a name with a line
  number in a Lean file that does not occur there (a letter with a subscript,
  such as ``H_B``, denotes an operator);
* a line number beyond the end of the source to which the passage refers.

It cannot tell whether a passage says what is claimed: that is read by hand.
A paper that has not been downloaded is reported once and its citations are
skipped. The exit status is 1 if there is a problem.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fetch_papers import PAPERS  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
IDENT = re.compile(r"(?:arXiv:)?\b(\d{4}\.\d{4,5}|gr-qc/\d{7})(?:v(\d+))?\b")
LABEL = re.compile(
    r"`((?:eq|thm|lem|prop|cor|def|sec|app|fig|tab|theorem|lemma|prob|ass|rem|ex): ?[^`\s]+(?: [^`\s]+)*)`")
DIRECT = re.compile(r"\)?,?\s+(?:Eq\.|eq\.|equations?|Theorem|Lemma)?\s*`([A-Za-z][\w: \-+*']*)`((?:(?:,|\s+and|,\s+and)\s+`[A-Za-z][\w: \-+*']*`)*)")
LINES = re.compile(r"\b(?:lines?|L\.)\s+(\d+)(?:\s*(?:–|--?)\s*(\d+))?")
LOCATED = re.compile(r"`([A-Za-z][\w:'*+-]*)`\s*(?:\(|,\s*)(?:lines?|L\.)\s+\d+")
OPERATOR = re.compile(r"[A-Za-z]|[A-Za-z]_\w+")


def load(papers: Path) -> dict[str, tuple[set[str], int, str]]:
    """The labels, the greatest number of lines of a file, and the text, for each paper."""
    result = {}
    for ident in PAPERS:
        files = sorted((papers / ident).rglob("*.tex"))
        if not files:
            continue
        labels: set[str] = set()
        length = 0
        contents = []
        for file in files:
            text = file.read_text(encoding="utf-8", errors="replace")
            contents.append(text)
            labels |= set(re.findall(r"label\s*\{([^}]*)\}", text))
            labels |= set(re.findall(r"\\be[aq]*l?\{([^}]*)\}", text))
            length = max(length, text.count("\n") + 1)
        result[ident] = (labels, length, "\n".join(contents))
    return result


def check(path: Path, sources: dict[str, tuple[set[str], int, str]]) -> list[str]:
    text = path.read_text(encoding="utf-8")
    problems = []

    def report(position: int, message: str) -> None:
        line = text.count("\n", 0, position) + 1
        problems.append(f"{path.relative_to(ROOT)}:{line}: {message}")

    marks = [m for m in IDENT.finditer(text)
             if m.group(0).startswith("arXiv:") or m.group(1) in PAPERS]
    cited = {m.group(1) for m in marks}
    known = set().union(*(sources[c][0] for c in cited if c in sources)) if cited else set()
    everything = set().union(*(s[0] for s in sources.values())) if sources else set()
    for m in marks:
        ident, version = m.group(1), m.group(2)
        if ident not in PAPERS:
            report(m.start(), f"{ident} is not listed in scripts/fetch_papers.py")
        elif version and int(version) != PAPERS[ident]:
            report(m.start(), f"{ident}v{version}, but version {PAPERS[ident]} is pinned")
    if cited <= sources.keys():
        for m in LABEL.finditer(text):
            label = m.group(1)
            if label not in known:
                where = "in another source" if label in everything else "in no source"
                report(m.start(), f"label {label} not in a source cited here ({where})")
        for m in LOCATED.finditer(text) if path.suffix == ".lean" else ():
            name = m.group(1)
            if not OPERATOR.fullmatch(name) and not any(name in sources[c][2] for c in cited):
                report(m.start(), f"{name} does not occur in a source cited here")
    for k, m in enumerate(marks):
        if m.group(1) not in sources:
            continue
        end = marks[k + 1].start() if k + 1 < len(marks) else len(text)
        direct = DIRECT.match(text, m.end())
        if direct:
            for label in [direct.group(1), *re.findall(r"`([^`]+)`", direct.group(2))]:
                if not OPERATOR.fullmatch(label) and label not in sources[m.group(1)][0]:
                    report(m.start(), f"{label} is not a label of {m.group(1)}")
        stop = min(end, m.end() + 400)
        while stop < end and text[stop] not in " \n":
            stop += 1
        passage = text[m.end():stop]
        passage = re.split(r"\n\s*\n|-/", passage)[0]
        length = sources[m.group(1)][1]
        for n in LINES.finditer(passage):
            last = int(n.group(2) or n.group(1))
            if last > length or int(n.group(1)) > last:
                report(m.end() + n.start(), f"{n.group(0)} of {m.group(1)}, which has {length} lines")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--papers", type=Path, default=ROOT / "Papers")
    arguments = parser.parse_args()
    sources = load(arguments.papers)
    for ident in PAPERS:
        if ident not in sources:
            print(f"{ident} is not downloaded; its citations are skipped")
    files = [ROOT / "README.md", *sorted((ROOT / "LGTLean").rglob("*.lean")),
             *sorted(p for p in (ROOT / "docs").rglob("*") if p.suffix in {".md", ".tex"})]
    problems = [p for file in files for p in check(file, sources)]
    print("\n".join(problems))
    print(f"{len(files)} files, {len(sources)} sources, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
