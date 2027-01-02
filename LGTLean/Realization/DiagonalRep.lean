/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Representations by diagonal matrices of phases, and the charges of `U(1)`

Let `χ_i : G → U(1)` be finitely many characters of a group `G`. The representation
`LGT.diagonalRep χ` multiplies the basis vector `i` by `χ_i(g)`; its matrices are unitary. For
`G = U(1)` and integers `q_i`, the characters `z ↦ z^{q_i}` give the representation
`LGT.CircleIrreps.chargeRep q` of modes with the charges `q_i`, which is continuous. The file also
fixes the normalized Haar measure of `U(1)`.

## Main definitions

* `LGT.diagonalRep`, `LGT.CircleIrreps.chargeRep`, `LGT.CircleIrreps.haarCircle`
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

section DiagonalRep

variable {G : Type*} [Group G]

/-- The representation by the diagonal matrices with the entries `χ_i(g)`, for characters
`χ_i : G → U(1)`. -/
def diagonalRep {l : Type*} [Fintype l] [DecidableEq l] (χ : l → G →* Circle) :
    G →* Matrix l l ℂ where
  toFun g := diagonal fun i ↦ (χ i g : ℂ)
  map_one' := by simp
  map_mul' g h := by simp

theorem diagonalRep_apply {l : Type*} [Fintype l] [DecidableEq l] (χ : l → G →* Circle) (g : G) :
    diagonalRep χ g = diagonal fun i ↦ (χ i g : ℂ) :=
  rfl

/-- The matrices of `diagonalRep χ` are unitary. -/
theorem diagonalRep_mem_unitaryGroup {l : Type*} [Fintype l] [DecidableEq l]
    (χ : l → G →* Circle) (g : G) : diagonalRep χ g ∈ unitaryGroup l ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonalRep_apply, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp [Complex.mul_conj]

end DiagonalRep

namespace CircleIrreps

/-- The normalized Haar measure of `U(1)`. -/
def haarCircle : Measure Circle :=
  Measure.haarMeasure ⊤

instance : IsProbabilityMeasure haarCircle := ⟨by
  have h := Measure.haarMeasure_self (G := Circle) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

instance : haarCircle.IsMulLeftInvariant := by
  unfold haarCircle
  infer_instance

/-- **The representation of modes with integer charges**: `z ∈ U(1)` multiplies the mode `i` by
`z^{q_i}`. -/
def chargeRep {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ) : Circle →* Matrix l l ℂ :=
  diagonalRep fun i ↦ zpowGroupHom (q i)

theorem continuous_chargeRep {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ) :
    Continuous (chargeRep q) :=
  Continuous.matrix_diagonal (continuous_pi fun i ↦ continuous_subtypeVal.comp
    (continuous_zpow (q i)))

theorem chargeRep_mem_unitaryGroup {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ)
    (z : Circle) : chargeRep q z ∈ unitaryGroup l ℂ :=
  diagonalRep_mem_unitaryGroup _ z

end CircleIrreps

end LGT

end
