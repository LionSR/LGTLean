#!/usr/bin/env python3
"""Check the LGTLean architectural layer boundaries, TNLean isolation, and LGTLean.lean sync.

Enforces:
1. Only the documented layer directories exist under LGTLean/ (no rogue top-level dirs or loose files).
2. Every file under LGTLean/Models/ lives inside a model subdirectory (no loose .lean files).
3. All intra-library imports point weakly downward in the layer order:
     TauCeti (0) -> Net (1) -> Gauge (2) -> Rep (3) -> Realization (4)
     -> Reduction (5) -> Models (6) -> States (7) -> Examples (8).
   TauCeti may only import Mathlib or LGTLean.TauCeti.
4. No module below States (rank < 7) imports TNLean (directly or, by rule 3, transitively).
5. LGTLean.lean imports every LGTLean/**/*.lean module with no orphans, duplicates, or stale entries.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "LGTLean"
ROOT_FILE = ROOT / "LGTLean.lean"

LAYER_RANK: dict[str, int] = {
    "TauCeti": 0,
    "Net": 1,
    "Gauge": 2,
    "Rep": 3,
    "Realization": 4,
    "Reduction": 5,
    "Models": 6,
    "States": 7,
    "Examples": 8,
}

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.']+)")


def module_name(path: pathlib.Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def layer_of_module(mod: str) -> str | None:
    parts = mod.split(".")
    if len(parts) >= 2 and parts[0] == "LGTLean":
        return parts[1]
    return None


def main() -> int:
    errors: list[str] = []

    # 1. Top-level directory check under LGTLean/
    for entry in sorted(SRC_DIR.iterdir()):
        if entry.name.startswith("."):
            continue
        if entry.is_file():
            if entry.suffix == ".lean":
                errors.append(f"rogue top-level Lean file: {entry.relative_to(ROOT)}")
        elif entry.is_dir():
            if entry.name not in LAYER_RANK:
                errors.append(f"rogue top-level directory: {entry.relative_to(ROOT)}")

    # 2. No loose .lean files directly under LGTLean/Models/
    models_dir = SRC_DIR / "Models"
    if models_dir.is_dir():
        for entry in sorted(models_dir.iterdir()):
            if entry.is_file() and entry.suffix == ".lean":
                errors.append(f"loose Lean file in Models/: {entry.relative_to(ROOT)}")

    lean_files = sorted(SRC_DIR.rglob("*.lean"))
    disk_modules = {module_name(p) for p in lean_files}

    # 3 & 4. Import direction and TNLean boundary checks
    for path in lean_files:
        rel = path.relative_to(ROOT)
        src_layer = rel.parts[1] if len(rel.parts) >= 3 else None
        if src_layer not in LAYER_RANK:
            continue
        src_rank = LAYER_RANK[src_layer]

        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = IMPORT_RE.match(line)
            if not m:
                continue
            imp = m.group(1)
            if src_layer == "TauCeti":
                if not (imp == "Mathlib" or imp.startswith("Mathlib.") or imp.startswith("LGTLean.TauCeti.")):
                    errors.append(f"{rel}:{lineno}: TauCeti may not import {imp}")
                continue
            if (imp == "TNLean" or imp.startswith("TNLean.")) and src_rank < LAYER_RANK["States"]:
                errors.append(f"{rel}:{lineno}: layer {src_layer} may not import {imp}")
                continue
            dst_layer = layer_of_module(imp)
            if dst_layer is not None:
                if dst_layer not in LAYER_RANK:
                    errors.append(f"{rel}:{lineno}: import from unknown layer {imp}")
                elif LAYER_RANK[dst_layer] > src_rank:
                    errors.append(
                        f"{rel}:{lineno}: upward layer import {src_layer} ({src_rank}) -> {imp} ({dst_layer}, {LAYER_RANK[dst_layer]})"
                    )

    # 5. LGTLean.lean sync check
    root_imports: list[str] = []
    seen: set[str] = set()
    for lineno, line in enumerate(ROOT_FILE.read_text(encoding="utf-8").splitlines(), 1):
        m = IMPORT_RE.match(line)
        if not m:
            continue
        imp = m.group(1)
        if imp in seen:
            errors.append(f"LGTLean.lean:{lineno}: duplicate import {imp}")
        seen.add(imp)
        root_imports.append(imp)

    root_set = set(root_imports)
    for missing in sorted(disk_modules - root_set):
        errors.append(f"orphan module not imported in LGTLean.lean: {missing}")
    for stale in sorted(root_set - disk_modules):
        if stale.startswith("LGTLean."):
            errors.append(f"stale import in LGTLean.lean (no file): {stale}")

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        print(f"check_import_layers: {len(errors)} problem(s) across {len(lean_files)} modules", file=sys.stderr)
        return 1

    print(f"check_import_layers: {len(lean_files)} modules, 0 problems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
