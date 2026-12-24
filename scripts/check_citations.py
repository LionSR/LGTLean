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
With ``--warnings`` it also lists citations that are likely to be imprecise,
which are counted but are not problems:

* a range that begins or ends in the middle of a displayed equation or a
  figure and goes beyond it;
* a single line that is empty or only begins or ends an environment.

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


DISPLAY = r"(?:equation|align|alignat|eqnarray|gather|multline|displaymath|subequations|figure|table)"
BEGIN = re.compile(r"\\begin\{" + DISPLAY + r"\*?\}|\\be(?:a|q|qa|qn|al)?(?![A-Za-z])|^\s*\\\[")
END = re.compile(r"\\end\{" + DISPLAY + r"\*?\}|\\ee(?:a|q|qa|qn|al)?(?![A-Za-z])|\\\]\s*[.,;]?\s*$")
FRAME = re.compile(r"\\(?:begin|end|label|nonumber|be|ee|bea|eea|beq|eeq)(?![A-Za-z])(?:\{[^}]*\}|\[[^]]*\])*|%.*|[\s.,;\[\]\\{}]")


def displays(lines: list[str]) -> list[tuple[int, int]]:
    """The first and last lines, counted from 1, of the outermost displays and figures."""
    result, depth, first = [], 0, 0
    for k, line in enumerate(lines, 1):
        if re.search(r"\\(?:new|renew|provide)command|\\def\\", line):
            continue
        for _ in BEGIN.finditer(line):
            first = k if depth == 0 else first
            depth += 1
        for _ in END.finditer(line):
            depth = max(depth - 1, 0)
            if depth == 0 and first:
                result.append((first, k))
                first = 0
    return result


def imprecise(first: int, last: int, lines: list[str], shown: list[tuple[int, int]]) -> str | None:
    """Why the lines ``first``--``last`` of a source are unlikely to be the passage meant."""
    def frame(a: int, b: int) -> bool:
        return all(not FRAME.sub("", line) for line in lines[a - 1:b])

    if first == last:
        return "which has no content" if frame(first, first) and "label" not in lines[first - 1] else None
    for a, b in shown:
        if a < first <= b < last and not frame(a, first - 1):
            return f"which begins within the display of lines {a}–{b}"
        if first < a <= last < b and not frame(last + 1, b):
            return f"which ends within the display of lines {a}–{b}"
    return None


def load(papers: Path) -> dict[str, tuple[set[str], int, str, list]]:
    """The labels, the greatest number of lines of a file, the text, and the displays of each file."""
    result = {}
    for ident in PAPERS:
        files = sorted((papers / ident).rglob("*.tex"))
        if not files:
            continue
        labels: set[str] = set()
        length = 0
        contents = []
        shown = []
        for file in files:
            text = file.read_text(encoding="utf-8", errors="replace")
            contents.append(text)
            shown.append((text.split("\n"), displays(text.split("\n"))))
            labels |= set(re.findall(r"label\s*\{([^}]*)\}", text))
            labels |= set(re.findall(r"\\be[aq]*l?\{([^}]*)\}", text))
            length = max(length, text.count("\n") + 1)
        result[ident] = (labels, length, "\n".join(contents), shown)
    return result


def check(path: Path, sources: dict[str, tuple[set[str], int, str, list]],
          warnings: list[str]) -> list[str]:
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
            elif len(sources[m.group(1)][3]) == 1:
                reason = imprecise(int(n.group(1)), last, *sources[m.group(1)][3][0])
                if reason:
                    line = text.count("\n", 0, m.end() + n.start()) + 1
                    warnings.append(f"{path.relative_to(ROOT)}:{line}: warning: "
                                    f"{' '.join(n.group(0).split())} of {m.group(1)}, {reason}")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--papers", type=Path, default=ROOT / "Papers")
    parser.add_argument("--warnings", action="store_true", help="list the imprecise citations")
    arguments = parser.parse_args()
    sources = load(arguments.papers)
    for ident in PAPERS:
        if ident not in sources:
            print(f"{ident} is not downloaded; its citations are skipped")
    files = [ROOT / "README.md", *sorted((ROOT / "LGTLean").rglob("*.lean")),
             *sorted(p for p in (ROOT / "docs").rglob("*") if p.suffix in {".md", ".tex"})]
    warnings: list[str] = []
    problems = [p for file in files for p in check(file, sources, warnings)]
    print("\n".join(problems + warnings if arguments.warnings else problems))
    print(f"{len(files)} files, {len(sources)} sources, {len(problems)} problems, "
          f"{len(warnings)} warnings")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
