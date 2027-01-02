/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.HilbertSchmidt

/-!
# Moving a symmetry past a projection, in Hilbert–Schmidt norm

Let `R` be a matrix on a finite-dimensional Hilbert space, thought of as the projection onto a
subspace, and `U` a unitary commuting with `R`. For a further operator `Q` the quantity

    drift Q U R = hs ((Q U - U Q) R)

is the Hilbert–Schmidt norm `hs` of the commutator of `Q` and `U` on the range of `R`. It is
subadditive in `U` for products of two such unitaries.

Let `P` be an orthogonal projection, `U`, `V` unitaries commuting with `R`, and `A`, `B`
contractions with `‖U - A‖ ≤ a` and `‖V - B‖ ≤ a`. If the drifts of `Q` with `U` and with `V` are
at most `b`, then

    hs (U V Q R - P A P B P Q R) ≤ 3 hs ((1 - P) Q R) + 3 b + 2 a hs (Q R).

Thus, if `P` rejects only a small part of `Q R`, the product of the symmetries can be replaced by
the product of the compressed approximations. The three terms come from the three insertions of
`P`; each insertion after a symmetry costs the rejected part before it, plus a drift.

## Main definitions

* `ManyBody.Crossing.drift`.

## Main results

* `ManyBody.Crossing.drift_mul`, `ManyBody.Crossing.reject_le`, `ManyBody.Crossing.double_approx`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}

/-- The Hilbert–Schmidt norm of `(Q U - U Q) R`. -/
def drift (Q U R : Matrix n n ℂ) : ℝ := hs ((Q * U - U * Q) * R)

/-- For unitaries `U`, `V` with `V` commuting with `R`, the drift of `Q` with `U V` is at most the
sum of the drifts with `U` and with `V`. -/
theorem drift_mul (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (h : Commute R V) (Q : Matrix n n ℂ) : drift Q (U * V) R ≤ drift Q U R + drift Q V R := by
  have e : (Q * (U * V) - U * V * Q) * R =
      (Q * U - U * Q) * R * V + U * ((Q * V - V * Q) * R) := by
    rw [Matrix.mul_assoc _ R V, h.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [drift, e]
  exact (hs_add _ _).trans_eq (by rw [hs_mul_unitary hV, hs_unitary_mul hU]; rfl)

/-- For an orthogonal projection `P` and a unitary `U` commuting with `R`,
`hs ((1 - P) U Q R) ≤ hs ((1 - P) Q R) + drift Q U R`. -/
theorem reject_le (hP : IsStarProjection P) (hU : U ∈ unitary (Matrix n n ℂ))
    (h : Commute R U) (Q : Matrix n n ℂ) :
    hs ((1 - P) * (U * (Q * R))) ≤ hs ((1 - P) * (Q * R)) + drift Q U R := by
  have he : (1 - P) * (U * (Q * R)) =
      (1 - P) * (Q * R) * U + (1 - P) * ((U * Q - Q * U) * R) := by
    rw [Matrix.mul_assoc _ (Q * R) U, Matrix.mul_assoc Q R U, h.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [he]
  refine (hs_add _ _).trans (add_le_add (hs_mul_unitary hU _).le ?_)
  refine (hs_contract hP.one_sub.norm_le _).trans_eq ?_
  rw [drift, Matrix.sub_mul, Matrix.sub_mul, hs_sub_rev]

private theorem change_input (h : ‖A‖ ≤ 1) (X Y : Matrix n n ℂ) :
    hs (A * X - A * Y) ≤ hs (X - Y) := by
  rw [← Matrix.mul_sub]
  exact hs_contract h _

private theorem apply_approx (hP : IsStarProjection P)
    (hA : ‖A‖ ≤ 1) (he : ‖U - A‖ ≤ a) (X Y : Matrix n n ℂ) :
    hs (U * X - P * (A * Y)) ≤
      hs ((1 - P) * (U * X)) + (a * hs X + hs (X - Y)) := by
  refine (hs_triangle _ (P * (U * X)) _).trans (add_le_add ?_ ?_)
  · rw [Matrix.sub_mul, Matrix.one_mul]
  · rw [← Matrix.mul_sub]
    refine (hs_contract hP.norm_le _).trans ((hs_triangle _ (A * X) _).trans ?_)
    rw [← Matrix.sub_mul]
    exact add_le_add (hs_mul_of_le he X) (change_input hA X Y)

/-- Let `P` be an orthogonal projection, `U`, `V` unitaries commuting with `R`, and `A`, `B`
contractions with `‖U - A‖, ‖V - B‖ ≤ a`. If `drift Q U R ≤ b` and `drift Q V R ≤ b`, then
`hs (U V Q R - P A P B P Q R) ≤ 3 hs ((1 - P) Q R) + 3 b + 2 a hs (Q R)`. -/
theorem double_approx (hP : IsStarProjection P)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (hu : Commute R U) (hv : Commute R V)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (he : ‖U - A‖ ≤ a) (hf : ‖V - B‖ ≤ a)
    (h1 : drift Q U R ≤ b) (h2 : drift Q V R ≤ b) :
    hs (U * V * (Q * R) - (P * A * P * B * P) * (Q * R)) ≤
      3 * hs ((1 - P) * (Q * R)) + 3 * b + 2 * a * hs (Q * R) := by
  have h3 := reject_le hP (mul_mem hU hV) (hu.mul_right hv) Q
  have h4 := apply_approx hP hA he (V * (Q * R)) (P * (B * (P * (Q * R))))
  have h5 := apply_approx hP hB hf (Q * R) (P * (Q * R))
  rw [hs_unitary_mul hV, ← Matrix.mul_assoc U V] at h4
  rw [show Q * R - P * (Q * R) = (1 - P) * (Q * R) by
    rw [Matrix.sub_mul, Matrix.one_mul]] at h5
  rw [Matrix.mul_assoc _ P, Matrix.mul_assoc _ B, Matrix.mul_assoc _ P, Matrix.mul_assoc _ A]
  linarith only [h3, h4, h5, reject_le hP hV hv Q, h1, h2, drift_mul hU hV hv Q]

end ManyBody.Crossing

end
