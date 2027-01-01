#!/usr/bin/env python3
"""Check the paper-gap protocol of ``CLAUDE.md`` and ``docs/paper-gaps/README.md``.

* Every note carries one ``\\gapnote{kind}{status}`` with a known kind and status.
* Every note is listed in ``docs/paper-gaps/README.md`` with the same kind and status, and every
  listed note exists.
* Every note is cited by a Lean file, and every cited note exists.
* Every marker (Unfaithful, Scope restriction, Local fix, Corrected (false-source)) in a Lean
  docstring stands in a section of that docstring which gives the path of a note.

    python3 scripts/check_paper_gaps.py
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NOTES = ROOT / "docs" / "paper-gaps"
KINDS = {"clarification", "local-correction", "scope-restriction", "unfaithful", "false-source",
         "open-gap"}
STATUSES = {"open", "wip", "resolved", "historical"}
MARKER = re.compile(r"\*\*(?:Unfaithful|Scope restriction|Local fix|Corrected \(false-source|False source)"
                    r"[^*]*\*\*")
ENTRY = re.compile(r"^- `([\w.-]+\.tex)`\s*\(([^)]*)\)", re.M)
CITED = re.compile(r"docs/paper-gaps/\s*([\w-]+\.tex)")


def main() -> int:
    errors: list[str] = []
    notes = {p.name: p for p in NOTES.glob("*.tex") if p.name != "command.tex"}
    index = {m[1]: " ".join(m[2].split())
             for m in ENTRY.finditer((NOTES / "README.md").read_text())}

    for name, path in sorted(notes.items()):
        verdicts = re.findall(r"^\\gapnote\{([^}]*)\}\{([^}]*)\}", path.read_text(), re.M)
        if len(verdicts) != 1 or verdicts[0][0] not in KINDS or verdicts[0][1] not in STATUSES:
            errors.append(f"{name}: needs exactly one valid \\gapnote, found {verdicts}")
            continue
        kind, status = verdicts[0]
        if name not in index:
            errors.append(f"{name}: not listed in docs/paper-gaps/README.md")
        else:
            listed = index[name].replace("local correction", "local-correction").replace(
                "scope restriction", "scope-restriction").replace("false source", "false-source")
            if listed != f"{kind}, {status}":
                errors.append(f"{name}: verdict ({kind}, {status}), README says ({index[name]})")
    errors += [f"README.md lists {name}, which does not exist" for name in index if name not in notes]

    cited: set[str] = set()
    for path in sorted((ROOT / "LGTLean").rglob("*.lean")):
        text = path.read_text()
        rel = path.relative_to(ROOT)
        found = set(CITED.findall(text))
        cited |= found
        errors += [f"{rel}: cites {name}, which does not exist" for name in found - notes.keys()]
        for doc in re.finditer(r"/-[!-].*?-/", text, re.S):
            for marker in MARKER.finditer(doc[0]):
                begin = doc[0].rfind("\n## ", 0, marker.start()) + 1
                end = doc[0].find("\n## ", marker.end())
                if not CITED.search(doc[0][begin:end if end >= 0 else None]):
                    line = text.count("\n", 0, doc.start() + marker.start()) + 1
                    errors.append(f"{rel}:{line}: marker without a note: {' '.join(marker[0].split())}")
    errors += [f"{name}: cited by no Lean file" for name in sorted(notes.keys() - cited)]

    for error in errors:
        print(error)
    print(f"{len(notes)} notes, {len(errors)} problems")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
