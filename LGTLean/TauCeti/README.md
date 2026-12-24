# Files copied from Tau Ceti

This directory holds copies of files from
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0), taken at commit
`c1b405a572ca8a5533de0e2396d51c61330b9871`. Each copy keeps its upstream path below
`LGTLean/TauCeti/`, its declaration names (namespace `TauCeti`), its copyright header,
and a source notice that lists the changes.

## Why a copy

Tau Ceti builds on Lean `v4.37.0-rc1` at that commit and pins its own Mathlib. LGTLean
inherits Lean `v4.37.0-rc2` and Mathlib from TNLean, and Lake allows one Mathlib per
dependency tree. LGTLean can therefore not `require` Tau Ceti until both pin the same
Mathlib revision.

## What is copied

The Clebsch–Gordan coefficients of `SU(2)` (`RepresentationTheory/SU2/ClebschGordan/`):

- Racah's formula (`Basic`) and the triangle conditions (`Triad`);
- the recursions (`Recursion`) and both orthogonality relations (`Orthogonality`);
- the orthonormal coupled basis (`Coupling`);
- special values, including the coupling with spin ½ (`SpecialValues`);
- the symmetries (`Symmetry`), and the 3j and 6j symbols (`ThreeJ`, `SixJ`).

Two helper files come with them, `Algebra/BigOperators/Finset/Range` and
`Data/Nat/Choose/Sum`. They hold only the three lemmas that these files use and Mathlib
does not have: the dimension count `Σ_k (m + n - 2k + 1) = (m + 1)(n + 1)` with the sum of
an arithmetic progression behind it, and the upper-index Vandermonde convolution.

Tau Ceti's Wigner matrix elements (`RepresentationTheory/SU2/MatrixElement.lean`) are
not copied. Their import closure inside Tau Ceti is about 700 files.

## Rules

- Do not edit the copies beyond what is needed to compile them against LGTLean's
  Mathlib, except to leave out helper lemmas that nothing here uses. Record every change in
  the file's source notice.
- Statements about gauge theory do not go here. They import these files from
  `LGTLean/Realization/`.
- Delete this directory once LGTLean requires Tau Ceti. Consumers then change
  `import LGTLean.TauCeti.X` to `import TauCeti.X`. The declaration names are
  unchanged.
