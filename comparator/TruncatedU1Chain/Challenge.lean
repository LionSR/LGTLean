/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The physical dimension of a truncated `U(1)` chain

The lattice Schwinger model on a periodic chain of `n` cells. Each cell has an electron site and a
positron site, so that there are `2n` sites and `2n` links. The electric field of a link is
truncated to `d` consecutive values and is not periodic. The Gauss law, in the integers, is
`o = i - ν⁻` at an electron site and `o = i + ν⁺` at a positron site, with the incoming field `i`,
the outgoing field `o` and the occupation `ν^± ∈ {0, 1}`.

Source: arXiv:2602.22121, Section `sec: dim of schwinger` and Appendix
`app: higher dimensional counting`. The source proves the case `d = 2`. For `d = 3` it expects,
from a numerical check, that the theory is "dimensionally incompatible with stabilizer codes". For
a general `d` it says: "we conjecture that the qudit physical subspace dimension is also not a
perfect power".
-/

namespace LGTComparator.TruncatedU1Chain

/-- The configurations of a chain of `n` cells with `d` field values. -/
structure Config (d n : ℕ) where
  /-- The field on the link that enters the electron site of a cell. -/
  fieldIn : Fin n → Fin d
  /-- The field on the link from the electron site to the positron site of a cell. -/
  fieldMid : Fin n → Fin d
  /-- The occupation of the electron site. -/
  electron : Fin n → Fin 2
  /-- The occupation of the positron site. -/
  positron : Fin n → Fin 2

/-- **The Gauss operator of the electron site** of a cell: the diagonal operator with the values
`o - i + ν⁻`, where `i` is the field that enters the site and `o` the field that leaves it. -/
noncomputable def electronGauss {d n : ℕ} (i : Fin n) : Module.End ℂ (Config d n → ℂ) :=
  LinearMap.mulLeft ℂ fun x : Config d n ↦
    (((x.fieldMid i : ℕ) : ℤ) - ((x.fieldIn i : ℕ) : ℤ) + ((x.electron i : ℕ) : ℤ) : ℤ)

/-- **The Gauss operator of the positron site** of the cell `i`: the diagonal operator with the
values `o - i - ν⁺`. The link that leaves this site enters the electron site of the cell `i + 1`,
which is the first cell if `i` is the last one. -/
noncomputable def positronGauss {d n : ℕ} [NeZero n] (i : Fin n) :
    Module.End ℂ (Config d n → ℂ) :=
  LinearMap.mulLeft ℂ fun x : Config d n ↦
    (((x.fieldIn (i + 1) : ℕ) : ℤ) - ((x.fieldMid i : ℕ) : ℤ) - ((x.positron i : ℕ) : ℤ) : ℤ)

/-- **The physical space**: the states that every Gauss operator annihilates. -/
noncomputable def physicalSpace (d n : ℕ) [NeZero n] : Submodule ℂ (Config d n → ℂ) :=
  ⨅ i, LinearMap.ker (electronGauss i) ⊓ LinearMap.ker (positronGauss i)

/-- For `d = 3` the dimension is never a power of `3`, the dimension of the code space of a
stabilizer code on qutrits. -/
theorem finrank_physicalSpace_ne_three_pow (n : ℕ) [NeZero n] (k : ℕ) :
    Module.finrank ℂ (physicalSpace 3 n) ≠ 3 ^ k := by
  sorry

/-- For `d = 3` the dimension is never a power of `2`, the dimension of the code space of a
stabilizer code on qubits. -/
theorem finrank_physicalSpace_ne_two_pow (n : ℕ) [NeZero n] (k : ℕ) :
    Module.finrank ℂ (physicalSpace 3 n) ≠ 2 ^ k := by
  sorry

/-- **A counterexample to the conjecture for a general `d`**: for `d = 5` and two cells the
dimension is `5²`. -/
theorem finrank_physicalSpace_five_two : Module.finrank ℂ (physicalSpace 5 2) = 5 ^ 2 := by
  sorry

end LGTComparator.TruncatedU1Chain
