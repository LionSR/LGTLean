/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PhysicalDimension.TruncatedU1Chain

/-!
# The physical dimension of a truncated `U(1)` chain: proof

The definitions and the statements repeat those of `Challenge.lean`. The physical space is the space
`LGT.truncatedU1Physical` of the library after a relabelling of the configurations
(`finrank_physicalSpace_succ`), where the number of cells is written `n + 1`.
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

/-- The configurations of the library. -/
def configEquiv (d n : ℕ) : LGT.TruncatedU1Config d n ≃ Config d (n + 1) where
  toFun x := ⟨x.1, fun i ↦ (x.2 i).1, fun i ↦ (x.2 i).2.1, fun i ↦ (x.2 i).2.2⟩
  invFun x := (x.fieldIn, fun i ↦ (x.fieldMid i, x.electron i, x.positron i))
  left_inv _ := rfl
  right_inv _ := rfl

theorem physicalSpace_eq_comap (d n : ℕ) : physicalSpace d (n + 1) =
    (LGT.truncatedU1Physical d n).comap
      (LinearEquiv.funCongrLeft ℂ ℂ (configEquiv d n)).toLinearMap := by
  ext ψ
  simp only [physicalSpace, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker,
    Submodule.mem_comap]
  refine ⟨fun h i x ↦ ?_, fun h i ↦ ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩⟩
  · exact ⟨congrFun (h i).1 (configEquiv d n x), congrFun (h i).2 (configEquiv d n x)⟩
  · exact (h i ((configEquiv d n).symm x)).1
  · exact (h i ((configEquiv d n).symm x)).2

theorem finrank_physicalSpace_succ (d n : ℕ) : Module.finrank ℂ (physicalSpace d (n + 1)) =
    Module.finrank ℂ (LGT.truncatedU1Physical d n) := by
  rw [physicalSpace_eq_comap]
  exact ((LinearEquiv.funCongrLeft ℂ ℂ (configEquiv d n)).ofSubmodule' _).finrank_eq

/-- For `d = 3` the dimension is never a power of `3`, the dimension of the code space of a
stabilizer code on qutrits. -/
theorem finrank_physicalSpace_ne_three_pow (n : ℕ) [NeZero n] (k : ℕ) :
    Module.finrank ℂ (physicalSpace 3 n) ≠ 3 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact finrank_physicalSpace_succ 3 m ▸ LGT.finrank_truncatedU1Physical_ne_three_pow m k

/-- For `d = 3` the dimension is never a power of `2`, the dimension of the code space of a
stabilizer code on qubits. -/
theorem finrank_physicalSpace_ne_two_pow (n : ℕ) [NeZero n] (k : ℕ) :
    Module.finrank ℂ (physicalSpace 3 n) ≠ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact finrank_physicalSpace_succ 3 m ▸ LGT.finrank_truncatedU1Physical_ne_two_pow m k

/-- **A counterexample to the conjecture for a general `d`**: for `d = 5` and two cells the
dimension is `5²`. -/
theorem finrank_physicalSpace_five_two : Module.finrank ℂ (physicalSpace 5 2) = 5 ^ 2 := by
  exact (finrank_physicalSpace_succ 5 1).trans LGT.finrank_truncatedU1Physical_five

end LGTComparator.TruncatedU1Chain
