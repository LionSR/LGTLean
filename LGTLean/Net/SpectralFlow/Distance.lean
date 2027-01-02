/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# Distance at prescribed accuracy

We count the smallest support of a contraction whose compression is more than `ε` from every
scalar in operator norm. This is a detection criterion on observables. In particular it does
not require a choice of noise channel or recovery operation. These definitions belong with
the matrix net in QICLean when the correctability interface settles.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

/-- A nearly perfect transition between orthogonal vectors obstructs scalar compression. -/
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

/-- Sizes of supports admitting an observable of norm at most one that fails the test. -/
def failureSizes (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (ε : ℝ) : Set ℕ :=
  {k | ∃ S : Finset V, S.card = k ∧ ∃ O ∈ supportedOperators X S, ‖O‖ ≤ 1 ∧
    ¬ScalarCompression W O ε}

/-- The smallest failing support size, or zero if no observable fails. The two-sided
distance theorem supplies a failing observable, ruling out the empty-set convention. -/
def detectionDistance (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (ε : ℝ) : ℕ :=
  sInf (failureSizes X W ε)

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
