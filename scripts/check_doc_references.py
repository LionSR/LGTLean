#!/usr/bin/env python3
"""Check the declarations and files that the documentation and the docstrings name.

    lake env lean --run scripts/declarations.lean LGTLean QICLean TNLean > declarations.tsv
    python3 scripts/check_doc_references.py declarations.tsv

Every quoted name that begins with a root namespace of the library (`LGT.Foo.bar`) must be a
declaration or a namespace of LGTLean or of a library it uses, and every quoted path `Dir/File.lean` must be a file. Braces abbreviate
several names, as in `Gauge/{Link,Matter}.lean`. Files of QICLean, TNLean and Mathlib are looked up in
`.lake/packages/`. Sections with "in QICLean" in the heading are not checked. Without an argument only the paths are checked.

In Lean files every quoted `LGT.foo` in a comment, and every quoted module `LGTLean.Foo`, must exist. Files
with the entry `quoted-name` in `scripts/style_exceptions.txt` are left out.
"""

from __future__ import annotations

import itertools
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = [ROOT / "README.md", ROOT / "CLAUDE.md", ROOT / "AGENTS.md", ROOT / "mission.yaml",
        *sorted((ROOT / "docs").rglob("*.md")), *sorted((ROOT / "comparator").glob("*.md"))]
PACKAGES = ROOT / ".lake" / "packages"
BASES = [ROOT, ROOT / "LGTLean", *(PACKAGES / x for x in (
    "qiclean", "qiclean/QICLean", "TNLean", "TNLean/TNLean", "TNLean/TNLean/PEPS/AreaLaw",
    "TNLean/TNLean/PEPS/Approximation", "mathlib"))]
NAME = re.compile(r"`(?!LGT\.tex`)((?:LGT|ManyBody)\.[^`\s]*)`")
COMMENT = re.compile(r"/-.*?-/", re.S)
MODULE = re.compile(r"`LGTLean([./][\w./]+)`")
EXCEPTIONS = ROOT / "scripts" / "style_exceptions.txt"
DECLARED = re.compile(r"\b(?:theorem|lemma|def|abbrev|structure|class|inductive|instance) (?:[\w'!?]+\.)*([\w'!?]+)")
PATH = re.compile(r"`((?:LGTLean/)?[A-Z][\w{},/*]*\.lean)`")


def expand(text: str) -> list[str]:
    """Expand `a/{b,c}.lean` to `a/b.lean`, `a/c.lean`."""
    parts = re.split(r"\{([^{}]*)\}", text)
    choices = [p.split(",") if i % 2 else [p] for i, p in enumerate(parts)]
    return ["".join(c) for c in itertools.product(*choices)]


def main() -> int:
    declared: set[str] | None = None
    unimported: set[str] = set()
    if len(sys.argv) > 1:
        declared = {line.split("\t", 1)[0] for line in Path(sys.argv[1]).read_text().splitlines()}
        for name in list(declared):
            while "." in name:
                name = name.rsplit(".", 1)[0]
                declared.add(name)
        # modules of QICLean and TNLean that LGTLean does not import are not in the list
        for source in [*PACKAGES.glob("qiclean/QICLean/**/*.lean"), *PACKAGES.glob("TNLean/TNLean/**/*.lean")]:
            unimported.update(DECLARED.findall(source.read_text(encoding="utf-8")))
    errors = []
    for doc in DOCS:
        heading = ""
        for number, line in enumerate(doc.read_text().splitlines(), 1):
            if line.startswith("#"):
                heading = line
            where = f"{doc.relative_to(ROOT)}:{number}"
            for quoted in PATH.findall(line):
                for path in expand(quoted):
                    if path.count("/") and not any(any(b.glob(path)) for b in BASES):
                        errors.append(f"{where}: no file {path}")
            if declared is not None and "in QICLean" not in heading:
                for quoted in NAME.findall(line):
                    for name in expand(quoted):
                        if name.rstrip(".*") in declared:
                            continue
                        if name.startswith("LGT.") or name.rsplit(".", 1)[-1] not in unimported:
                            errors.append(f"{where}: no declaration {name}")
    exempt = {x.split(" ", 1)[1] for x in EXCEPTIONS.read_text().splitlines()
              if x.startswith("quoted-name ")}
    for source in sorted((ROOT / "LGTLean").rglob("*.lean")):
        name = str(source.relative_to(ROOT))
        text = source.read_text(encoding="utf-8")
        for comment in COMMENT.finditer(text):
            missing = []
            for m in MODULE.finditer(comment[0]):
                path = m[1].strip("/.") if m[1].endswith((".lean", ".md")) else m[1].strip("/.").replace(".", "/")
                target = ROOT / "LGTLean" / path
                if not target.exists() and not target.with_suffix(".lean").exists():
                    missing.append((m, "file"))
            for m in NAME.finditer(comment[0]) if declared is not None else ():
                if m[1] not in declared and (m[1].startswith("LGT.")
                                             or m[1].rsplit(".", 1)[-1] not in unimported):
                    missing.append((m, "declaration"))
            for m, kind in missing:
                if name not in exempt:
                    line = text.count("\n", 0, comment.start() + m.start()) + 1
                    errors.append(f"{name}:{line}: no {kind} {m[0]}")
    print("\n".join(errors))
    print(f"{len(DOCS)} documents, {len(errors)} problems")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
