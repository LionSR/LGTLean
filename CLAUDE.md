# CLAUDE.md

This file provides guidance to AI coding assistants working with code in this repository.

## Project Overview

LGTLean is a Lean 4 formalization of lattice gauge theory in the Hamiltonian
formulation: Kogut–Susskind models on finite lattices, Gauss laws and
gauge-invariant subspaces, the exact reductions that eliminate the gauge field
or the matter field, and gauge-invariant tensor network states. It depends on
[TNLean](https://github.com/LionSR/TNLean) and, through TNLean's manifest, on
[QICLean](https://github.com/LionSR/QICLean) and Mathlib.

**Scope.** Finite lattices; gauge groups that are finite, or compact with link
spaces in the flux or representation basis, where operators act on finitely
supported wave functions and the untruncated theory is algebra. Truncations
come after the untruncated statements, as compressions of them. Since 2026-12-23
the scope also includes the analytic theory of the untruncated Hamiltonian on `L²`
of the gauge group, infinite volume, the Euclidean formulation and the continuum
limit (Stages 11–15). See `docs/plan.md` for the architecture, the staged plan and
its sources, and `docs/mass_gap.md` for the gap theorems. The mass gap of the
four-dimensional continuum theory is open: never present a conditional or
strong-coupling statement as a proof of it.

## Build Commands and Mathlib Cache Policy

**Canonical cache rule:** never rebuild Mathlib from source in a fresh, cloned,
or cache-cleared worktree. Fetch and verify the prebuilt cache before any build.

```bash
lake exe cache get
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lake build
lake build LGTComparator
lake build LGTLean.Path.To.File

# Architecture, paper-gap, citation, and integrity checks
python3 scripts/check_import_layers.py
python3 scripts/check_paper_gaps.py
python3 scripts/check_citations.py
python3 scripts/check_style.py
rg -n "sorry|admit|native_decide|unsafeCast|^\s*axiom\b" LGTLean LGTLean.lean comparator/*/Solution.lean || true
```

Standalone numerical and exact-arithmetic check scripts live in `scripts/numerics/`.

QICLean and TNLean have no prebuilt cache: the modules of those libraries that
LGTLean imports are compiled on the first build. Keep the import closure of
the layers below `States` small.

## Lean Toolchain & Dependencies

- **Lean** and **Mathlib**: those of TNLean at the revision pinned in
  `lakefile.toml`. `lean-toolchain` is copied byte for byte from that revision.
- **TNLean** is the only `require`. QICLean, Mathlib and the rest are inherited
  from TNLean's manifest. Move the TNLean pin, `lean-toolchain` and
  `lake-manifest.json` in one commit, after TNLean has moved.
- Lean options are those of TNLean: `relaxedAutoImplicit = false`,
  `pp.unicode.fun = true`, `weak.linter.mathlibStandardSet = true`,
  `maxSynthPendingDepth = 3`.

## Architecture

| Layer | Directory | Content | May import |
|-------|-----------|---------|------------|
| **Tau Ceti copies** | `LGTLean/TauCeti/` | Files copied from Tau Ceti until LGTLean can require it (the Clebsch–Gordan coefficients of `SU(2)`); see `LGTLean/TauCeti/README.md` | Mathlib, each other |
| **Net** | `LGTLean/Net/` | Nets of local algebras (`ManyBody.LocalNet`), interactions on them, commuting site algebras (`ManyBody.SiteAlgebras`), the net of matrix algebras | Mathlib, QICLean |
| **Gauge** | `LGTLean/Gauge/` | Lattices, link and matter structures, the gauge group and its action, Wilson lines, the Kogut–Susskind interaction, gauge invariance | Net |
| **Rep** | `LGTLean/Rep/` | Representations of the observable algebra, the gauge-invariant subspace, sectors, intertwiners | Gauge |
| **Realization** | `LGTLean/Realization/` | Concrete link and matter algebras: finite groups, the flux basis of an abelian group, the representation basis of `SU(2)`, spins and hard-core bosons | Rep |
| **Reduction** | `LGTLean/Reduction/` | Elimination of the gauge field and of the matter field, dualities, truncations | Realization |
| **Models** | `LGTLean/Models/` | One directory for each model (no loose files directly under `Models/`) | Reduction |
| **States** | `LGTLean/States/` | Gauge-invariant matrix product states and projected entangled pair states, the gauging map | all of the above, TNLean |
| **Examples** | `LGTLean/Examples/` | Concrete instantiations, cross-model theorems, counterexamples, and paper-specific applications | all of the above |

Imports point downward (enforced by `scripts/check_import_layers.py` in CI). Nothing below `States` imports TNLean. The design, the
conventions (orientation, left and right translations, Gauss law) and the
staged plan are in `docs/plan.md`; its Status section says what is done and
what is next, and is updated in the same commit as the work.

Rules taken over from TNLean's `docs/many_body_circuit_architecture.md`:

- **A declaration lives in the lowest layer whose objects suffice to state it.**
  A declaration that mentions no gauge theory belongs in QICLean; state it
  here only while its interface is unsettled, and list the file in
  `docs/upstream.md` unless it is in `Net/`. Docstrings do not say that a file
  is to move: they are about the mathematics.
- **One definition for each object.** A finite-dimensional model is an instance
  of the general definition and unfolds to it; it does not get a second
  definition with lemmas translating between the two.
  `ManyBody.Interaction.netEquiv` is the one temporary exception, and is
  deleted when `ManyBody.LocalNet` moves to QICLean.
- **Statements are as general as their layer.** The gauge group is an arbitrary
  group and the graph an arbitrary finite graph wherever the proof allows.
  Norms, gaps and propagation bounds are stated for the matrix net only.

### Key Types and Definitions

- `ManyBody.LocalNet 𝕜 V 𝒜` — a subalgebra of `𝒜` for every finite region of
  `V`, monotone, with disjoint regions commuting
- `𝔄.Interaction S` — terms `term i ∈ 𝔄.region (S i)`; `Φ.hamiltonian` their
  sum; `Φ.termCentralizer` the operators commuting with every term
- `ManyBody.SiteAlgebras 𝕜 S 𝒜` — pairwise commuting site subalgebras;
  `σ.toLocalNet` the net they generate
- `ManyBody.matrixNet X` — the supported operators of a finite system

## Conventions & Style Guides

Shared conventions (Mathlib style, naming, documentation, PR review, proof
integrity, prose style) live in the `lean-conventions` skill of
texra-ai/texra-lean-skills, installed through `.claude/settings.json`. Where
this file is silent, TNLean's `CLAUDE.md` and `docs/` apply.

- **PR titles**: `type(scope): description`, with types `feat`, `fix`,
  `refactor`, `doc`, `style`, `ci`, `chore` and the scope a shortened module
  path without the `LGTLean/` prefix.
- **Naming**: definitions `camelCase`, predicates `IsPrefix`, theorems
  underscore-separated, files `CamelCase.lean`.
- **Proof integrity blockers**: `sorry`, `admit`, `native_decide`,
  `unsafeCast`, `axiom`, circular reasoning.
- **Paper references**: cite the source passage in docstrings by arXiv number
  and equation, theorem or line range. Never cite from memory: open the source,
  or confirm the bibliographic data and the statement by a search, and give a
  theorem or section number only if it was seen. What cannot be checked is
  described without a reference. Every cited arXiv source is listed in
  `scripts/fetch_papers.py` and `Papers/NOTICE.md`; after fetching the sources
  run `python3 scripts/check_citations.py`, which compares labels, versions and
  line numbers with them, before a commit that changes a citation.
- **No Lean test fixtures**: no test libraries and no per-theorem
  `#print axioms` or `#guard_msgs` files.

## Workflow

### Mathlib and library scouting

Before writing a proof, look for the statement in Mathlib, then in QICLean
(`.lake/packages/qiclean/QICLean/`) and TNLean (`.lake/packages/TNLean/TNLean/`).
Both carry a proof automation ledger in their `CLAUDE.md`. Relevant existing
material includes the quantum double and toric code under
`TNLean/PEPS/Examples/`, local Gauss operators of a finite group in
`QICLean/Representation/GaussOperator.lean`, common fixed subspaces in
`QICLean/Algebra/Module/CommonFixedSubmodule.lean`, and the Schur–Weyl modules
under `QICLean/Representation/SchurWeyl/`.

After adding several modules, compare the built library with itself and with its
dependencies. The program is in QICLean, checked out next to this repository, and
needs about 14 GB of memory:

```bash
lake env lean --run ../QICLean/scripts/redundant.lean LGTLean
```

It lists statements and definitions that occur more than once, statements that
QICLean or TNLean already prove, and private declarations without use. Keep the
proof in the lowest layer, make it public there, and delete the others.

### Documents

- `README.md` is an introduction. It holds no list of results.
- A new result goes into the page of its subject under `docs/results/`, in the
  format described in `docs/results/README.md`. A theorem that generalizes an
  entry replaces the entry. No dates, pull requests or branches: git has them.
- A longer account of one result is a note in `docs/notes/`. A claim of the
  literature that is proved or refuted goes into `docs/conjectures/`.

### General rules

- Prefer minimal diffs.
- Do not leave unrelated new sorrys.
- Before changing a theorem statement, first try to complete the proof using
  existing lemmas.
- If a result looks wrong or suspiciously general, check the source.

### Faithfulness rule

**A theorem is "formalized" only when its Lean signature has no hypothesis
absent from the cited source's statement.** A theorem with stricter hypotheses
is a different theorem and is not presented as the source's.

Two cases recur in this library.

- **Truncations and finite groups in place of a compact group.** A statement
  proved for `ℤ_N`, for a finite subgroup, or for a flux or representation
  cutoff, where the source states it for `U(1)` or `SU(N)`, is a scope
  restriction. It carries a `**Scope restriction (...):**` marker on the
  module docstring or the defining declaration and a note under
  `docs/paper-gaps/`. The source statement counts as formalized only on the
  untruncated link space.
- **Conventions.** Sources differ in the orientation of links, left against
  right multiplication, the sign of the Gauss law and the staggering signs.
  The library fixes one convention (`docs/plan.md`, section 2.4); a source using another is
  matched by a stated identification, not by a second definition.

The markers `**Unfaithful:**`, `**Scope restriction (...):**`,
`**Local fix (...):**` and the paper-realignment mode are those of TNLean's
`CLAUDE.md`, with paper-gap notes kept in this repository's `docs/paper-gaps/`.
