/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# The smallest support of an operator that is not scalar on a subspace

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let `W` be a subspace of the Hilbert space.
`ScalarCompression W O ε` means that there is a number `z` with `|⟨x, O y⟩ - z ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖`
for all `x, y ∈ W`. If this holds for all operators on a region, then the region carries no
information about the state in `W`, up to the error `ε`.

The detection distance `detectionDistance X W ε` is the smallest number of sites `|S|` such that
some contraction `O` supported in `S` violates `ScalarCompression W O ε`. It is the code distance of
`W` at the accuracy `ε`, for the detection of errors.

* If every contraction supported in `S` satisfies `ScalarCompression W O (C |S|)`, and some
  contraction on `k` sites violates the condition with `ε`, then the distance `d` satisfies
  `ε < C d` and `d ≤ k`.
* If `v, w ∈ W` are orthogonal unit vectors with `‖O v - w‖ ≤ δ` and `ε + δ < 1`, then `O` violates
  the condition with `ε`.

## Main definitions

* `ManyBody.SpectralFlow.failureSizes`: the possible numbers `|S|`.
* `ManyBody.SpectralFlow.detectionDistance`: the smallest of them.

## Main results

* `ManyBody.SpectralFlow.not_scalarCompression_of_transition`,
  `ManyBody.SpectralFlow.detectionDistance_bounds`: the two statements.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

/-- Let `v, w ∈ W` be orthogonal unit vectors with `‖O v - w‖ ≤ δ`. If `ε + δ < 1`, then `O` does
not satisfy `ScalarCompression W O ε`. -/
theorem not_scalarCompression_of_transition {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (EuclideanSpace ℂ n)} {O : Matrix n n ℂ}
    {v w : EuclideanSpace ℂ n} (hv : v ∈ W) (hw : w ∈ W)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) (ho : ⟪w, v⟫_ℂ = 0)
    {δ ε : ℝ} (he : ‖toEuclideanLin O v - w‖ ≤ δ) (h : ε + δ < 1) :
    ¬ScalarCompression W O ε := by
  rintro ⟨z, hz⟩
  have h1 := hz w hw v hv
  rw [ho, mul_zero, sub_zero, hw1, hv1, mul_one, mul_one] at h1
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) w (toEuclideanLin O v - w)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg w))
  rw [hw1, one_mul, inner_sub_right] at h2
  have h3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [sub_sub_cancel, inner_self_eq_norm_sq_to_K, hw1] at h3
  norm_num at h3
  exact h.not_ge h3

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε C : ℝ}

/-- The numbers `|S|` of sites for which some operator `O` with `‖O‖ ≤ 1` supported in `S` does not
satisfy `ScalarCompression W O ε`. -/
def failureSizes (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (ε : ℝ) : Set ℕ :=
  {k | ∃ S : Finset V, S.card = k ∧ ∃ O ∈ supportedOperators X S, ‖O‖ ≤ 1 ∧
    ¬ScalarCompression W O ε}

/-- The smallest number of sites that support an operator `O` with `‖O‖ ≤ 1` not satisfying
`ScalarCompression W O ε`. By convention it is zero if there is no such operator. -/
def detectionDistance (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (ε : ℝ) : ℕ :=
  sInf (failureSizes X W ε)

/-- Suppose that every contraction `O` supported in `S` satisfies `ScalarCompression W O (C |S|)`,
for every `S`, and that some contraction on `k` sites violates the condition with the error `ε`.
Then the detection distance `d` satisfies `ε < C d` and `d ≤ k`. -/
theorem detectionDistance_bounds
    (hl : ∀ S : Finset V, ∀ O ∈ supportedOperators X S, ‖O‖ ≤ 1 →
      ScalarCompression W O (C * S.card))
    {k : ℕ} (hk : k ∈ failureSizes X W ε) :
    ε < C * detectionDistance X W ε ∧ detectionDistance X W ε ≤ k := by
  refine ⟨?_, Nat.sInf_le hk⟩
  have h : detectionDistance X W ε ∈ failureSizes X W ε := Nat.sInf_mem ⟨k, hk⟩
  obtain ⟨S, hs, O, hO, hn, hfail⟩ := h
  rw [← hs]
  exact lt_of_not_ge fun hle ↦ hfail ((hl S O hO hn).mono hle)

end ManyBody.SpectralFlow

end
