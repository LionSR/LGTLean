/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link

/-!
# The parity of a link from a central element

The elimination of fermionic matter of Zohar and Cirac needs on every link an operator `P` with
`P² = 1` that anticommutes with the link variable and commutes with the left and right
transformations (`PU`, `PE`). It exists whenever the gauge group has a central element `z` of
order two with `D(z) = -1` in the representation of the link variable: `P` is the left
translation by `z`. This covers `U(N)` (`z = -1`), `SU(2N)` (`z = -1`, of determinant one), and
`ℤ_{2N}` (`z` the element of order two, with character `-1`), the groups of the source, and it
needs no invertibility of the link variable, so it holds for truncated links as well.

Source: Zohar and Cirac, arXiv:1805.05347, line 144 (`PU`), line 151 (`PE`) and appendix A,
lines 466–514.

## Main results

* `LGT.GaugeLink.left_mul_U_of_eq_neg_one`, `LGT.GaugeLink.left_mul_Urev_of_eq_neg_one` —
  `P U_{ab} = -U_{ab} P` and `P U†_{ab} = -U†_{ab} P` for `P = Θᴸ_z`.
* `LGT.GaugeLink.left_mul_self_of_sq_eq_one` — `P² = 1`.
* `LGT.GaugeLink.commute_left_of_mem_center`, `LGT.GaugeLink.commute_left_right` — `P` commutes
  with all left and right transformations.
-/

namespace LGT

namespace GaugeLink

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (ℓ : GaugeLink D A)

/-- **`P U = -U P`** for `P` the left translation by an element `z` with `D(z) = -1`. Source:
arXiv:1805.05347, `PU`, line 144. -/
theorem left_mul_U_of_eq_neg_one {z : G} (hz : D z = -1) (a b : n) :
    (ℓ.left z : A) * ℓ.U a b = -(ℓ.U a b * ℓ.left z) := by
  have hzi : D z⁻¹ = -1 := by
    have h := congrArg D (inv_mul_cancel z)
    rw [map_mul, map_one, hz, mul_neg, mul_one] at h
    rw [← neg_neg (D z⁻¹), h]
  have h := congrFun (congrFun (ℓ.left_U z) a) b
  rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_apply, hzi, map_neg, map_one,
    Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply] at h
  calc (ℓ.left z : A) * ℓ.U a b = (ℓ.left z : A) * ℓ.U a b * ↑(ℓ.left z)⁻¹ * ℓ.left z := by
        rw [mul_assoc _ _ (ℓ.left z : A), Units.inv_mul, mul_one]
    _ = -(ℓ.U a b * ℓ.left z) := by rw [h, neg_mul]

/-- **`P U† = -U† P`**: the reverse link variable also anticommutes with `P = Θᴸ_z` for an
element `z` with `D(z) = -1`. Source: arXiv:1805.05347, `PU`, line 144. -/
theorem left_mul_Urev_of_eq_neg_one {z : G} (hz : D z = -1) (a b : n) :
    (ℓ.left z : A) * ℓ.Urev a b = -(ℓ.Urev a b * ℓ.left z) := by
  have h := congrFun (congrFun (ℓ.left_Urev z) a) b
  rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_apply, hz, map_neg, map_one,
    Matrix.mul_neg, Matrix.mul_one, Matrix.neg_apply] at h
  calc (ℓ.left z : A) * ℓ.Urev a b = (ℓ.left z : A) * ℓ.Urev a b * ↑(ℓ.left z)⁻¹ * ℓ.left z := by
        rw [mul_assoc _ _ (ℓ.left z : A), Units.inv_mul, mul_one]
    _ = -(ℓ.Urev a b * ℓ.left z) := by rw [h, neg_mul]

/-- `P² = 1` when `z² = 1`. -/
theorem left_mul_self_of_sq_eq_one {z : G} (hz : z * z = 1) :
    (ℓ.left z : A) * ℓ.left z = 1 := by
  rw [← Units.val_mul, ← map_mul, hz, map_one, Units.val_one]

/-- `P` commutes with every left translation when `z` is central. -/
theorem commute_left_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    Commute (ℓ.left z : A) (ℓ.left g) := by
  change (ℓ.left z : A) * ℓ.left g = ℓ.left g * ℓ.left z
  rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
    (Subgroup.mem_center_iff.mp hz g).symm]

/-- `P` commutes with every right translation. -/
theorem commute_left_right (z g : G) : Commute (ℓ.left z : A) (ℓ.right g) :=
  Commute.units_val (ℓ.left_right_commute z g)

end GaugeLink

end LGT
