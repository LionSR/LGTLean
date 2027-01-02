/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Leakage

/-!
# A projection that commutes two noncommuting symmetries loses norm

Let `R` be a matrix on a finite-dimensional Hilbert space, for example the projection onto a
subspace, and let `U`, `V` be unitaries commuting with `R` such that

    U V = z V U    with |1 - z| ≥ 1.

Let `P` be an orthogonal projection, and suppose that `U`, `V` are within `1/32` of contractions
`A`, `B` whose compressions `P A P` and `P B P` commute. This situation is the structure
`Witness R P U V`. It arises for two string operators crossing in a region whose state `P` fixes.

Let `Q` be another operator, in the applications a product of earlier projections. If
`hs (Q R) ≤ b`, in Hilbert–Schmidt norm, and the commutators satisfy `hs ([Q, U] R) ≤ b / 64` and
`hs ([Q, V] R) ≤ b / 64`, then

    hs (P Q R) ≤ (127/128) b.

Indeed `hs (Q R) ≤ hs ((U V - V U) Q R)` by the phase relation. If `P` nearly fixed `Q R`, then
`U V` and `V U` could be replaced there by the products of the compressions, which are equal, so
the right side would be small.

## Main definitions

* `ManyBody.Crossing.Witness`: the hypotheses on `R`, `P`, `U`, `V`.
* `ManyBody.Crossing.survival`: the constant `127/128`.

## Main results

* `ManyBody.Crossing.Witness.rejection`: a lower bound on the part rejected by `P`.
* `ManyBody.Crossing.Witness.contract`: the displayed bound on `P Q R`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}

/-- Two unitaries `U`, `V` that commute with `R`, commute with each other up to a factor `z` with
`|1 - z| ≥ 1`, and are within `1/32` of contractions whose compressions by `P` commute. -/
structure Witness (R P U V : Matrix n n ℂ) : Prop where
  /-- `U` is unitary. -/
  left : U ∈ unitary (Matrix n n ℂ)
  /-- `V` is unitary. -/
  right : V ∈ unitary (Matrix n n ℂ)
  /-- `U` commutes with `R`. -/
  stable_left : Commute R U
  /-- `V` commutes with `R`. -/
  stable_right : Commute R V
  /-- `U V = z V U` with `|1 - z| ≥ 1`. -/
  phase : ∃ z : ℂ, 1 ≤ ‖1 - z‖ ∧ U * V = z • (V * U)
  /-- There are contractions `A`, `B` with `‖U - A‖, ‖V - B‖ ≤ 1/32` such that `P A P` and `P B P`
  commute. -/
  approx : ∃ A B : Matrix n n ℂ, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
    ‖U - A‖ ≤ 1 / 32 ∧ ‖V - B‖ ≤ 1 / 32 ∧ Commute (P * A * P) (P * B * P)

/-- `hs X ≤ hs (U V X - V U X)` for every matrix `X`. -/
theorem Witness.separation (w : Witness R P U V) (X : Matrix n n ℂ) :
    hs X ≤ hs (U * V * X - V * U * X) := by
  obtain ⟨z, hz, he⟩ := w.phase
  have hs' (Y : Matrix n n ℂ) : Y - z • Y = (1 - z) • Y := by rw [sub_smul, one_smul]
  rw [hs_sub_rev, he, Matrix.smul_mul, hs', hs_smul, hs_unitary_mul (mul_mem w.right w.left)]
  exact le_mul_of_one_le_left (hs_nonneg _) hz

/-- If `P` is an orthogonal projection and the drifts of `Q` with `U` and `V` on `R` are at most
`b`, then `(7/8) hs (Q R) ≤ 6 hs ((1 - P) Q R) + 6 b`. -/
theorem Witness.rejection (w : Witness R P U V) (hP : IsStarProjection P)
    (h1 : drift Q U R ≤ b) (h2 : drift Q V R ≤ b) :
    7 / 8 * hs (Q * R) ≤ 6 * hs ((1 - P) * (Q * R)) + 6 * b := by
  obtain ⟨A, B, hA, hB, he, hf, hc⟩ := w.approx
  have hc' : P * A * P * B * P = P * B * P * A * P := by
    have eq := hc.eq
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hP.isIdempotentElem.eq] at eq
    exact eq
  have hl := double_approx hP w.left w.right w.stable_left w.stable_right hA hB he hf h1 h2
  have hr := double_approx hP w.right w.left w.stable_right w.stable_left hB hA hf he h2 h1
  rw [← hc', hs_sub_rev] at hr
  have h := (w.separation (Q * R)).trans ((hs_triangle _ _ _).trans (add_le_add hl hr))
  linarith only [h]

/-- The factor `127/128` by which one projection reduces the bound on the Hilbert–Schmidt norm. -/
def survival : ℝ := 127 / 128

theorem survival_pos : 0 < survival := by norm_num [survival]

theorem survival_lt_one : survival < 1 := by norm_num [survival]

private theorem survival_bound {u v p : ℝ} (hu : 0 ≤ u) (hb : u ≤ b)
    (he : p ^ 2 + v ^ 2 = u ^ 2) (h : 7 / 8 * u ≤ 6 * v + 6 * (b / 64)) :
    p ≤ survival * b := by
  have hb0 := hu.trans hb
  have hpu : p ≤ u := by nlinarith [sq_nonneg v]
  unfold survival
  by_contra! hgt
  have hp' := pow_le_pow_left₀ (by positivity) hgt.le 2
  have hu' := pow_le_pow_left₀ hu hb 2
  have hv : v ≤ b / 8 := by nlinarith only [hp', hu', he, sq_nonneg b, hb0]
  linarith only [h, hv, hgt, hpu, hb0]

/-- **One projection reduces the norm by a fixed factor.** Let `P` be an orthogonal projection and
`Witness R P U V`. If `hs (Q R) ≤ b` and the drifts of `Q` with `U` and with `V` on `R` are at
most `b / 64`, then `hs (P Q R) ≤ (127/128) b`. -/
theorem Witness.contract (w : Witness R P U V) (hP : IsStarProjection P)
    (h : hs (Q * R) ≤ b) (h1 : drift Q U R ≤ b / 64) (h2 : drift Q V R ≤ b / 64) :
    hs (P * Q * R) ≤ survival * b := by
  rw [Matrix.mul_assoc]
  exact survival_bound (hs_nonneg _) h (hs_pythagoras hP _)
    (w.rejection hP h1 h2)

end ManyBody.Crossing

end
