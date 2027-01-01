/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Tests

/-!
# Relative control of commutators with the earlier tests

When moving a symmetry past a product, order the tests so that the
smallest commutator occurs on the right. Bound that term immediately.
In the other term keep this test on the input. Each later commutator
then acts on an input which has already passed some of the tests.

This gives a multiplicative estimate even though the individual
commutators are measured in absolute operator norm.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

namespace Tests

variable {ι n : Type*} [Fintype n] [DecidableEq n]
  {R U V : Matrix n n ℂ} {I J S : Finset ι}
  {p : Tests ι n}

private theorem drift_split [DecidableEq ι] {i : ι} (hi : i ∈ J) (hi' : i ∉ S)
    (p : Tests ι n) (U R : Matrix n n ℂ) :
    drift (p.joint J) U (p.joint S * R) ≤
      ‖p.P i * U - U * p.P i‖ * hs (p.joint S * R) +
        drift (p.joint (J.erase i)) U (p.joint (insert i S) * R) := by
  let A := p.joint (J.erase i)
  have he : (p.joint J * U - U * p.joint J) * (p.joint S * R) =
      A * ((p.P i * U - U * p.P i) * (p.joint S * R)) +
      (A * U - U * A) * (p.joint (insert i S) * R) := by
    rw [joint_erase_right p hi, joint_insert p hi']
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, A]
    abel
  rw [drift, he]
  exact (hs_add _ _).trans (add_le_add_left
    ((hs_contract (p.joint_proj _).norm_le _).trans (hs_mul_le _ _)) _)

private theorem drift_budget (k s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 4 : ℝ) ^ (k + 1) / 64 * (survival ^ s * a) +
        (1 - (1 / 2 : ℝ) ^ k) * (survival ^ (k + 1 + s) * a) / 64 ≤
      (1 - (1 / 2 : ℝ) ^ (k + 1)) * (survival ^ (k + 1 + s) * a) / 64 := by
  have h : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 2 * survival) ^ (k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num [survival]) _
  have := survival_pos
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 64)) (by positivity)) _).trans_eq ?_
  rw [mul_pow, pow_add survival]
  ring

private theorem drift_aux (h : p.Decays U I)
    (hprev : ∀ S ⊆ I, hs (p.joint S * R) ≤ survival ^ S.card * hs R)
    (hJ : J ⊆ I) (hS : S ⊆ I) (hd : Disjoint J S) :
    drift (p.joint J) U (p.joint S * R) ≤
      (1 - (1 / 2 : ℝ) ^ J.card) * (survival ^ (J.card + S.card) * hs R) / 64 := by
  classical
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hj
    · simp [joint_empty, drift, hs_zero]
    obtain ⟨i, hi, he⟩ := h J hJ hj
    have hi' : i ∉ S := disjoint_left.1 hd hi
    have h0 : Disjoint (J.erase i) (insert i S) :=
      disjoint_insert_right.2 ⟨notMem_erase _ _, hd.mono_left (erase_subset ..)⟩
    have h1 := ih (J.erase i) (erase_ssubset hi) ((erase_subset ..).trans hJ)
      (insert_subset (hJ hi) hS) h0
    have h2 : J.card = (J.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [card_insert_of_notMem hi', show (J.erase i).card + (S.card + 1) =
      (J.erase i).card + 1 + S.card by omega] at h1
    refine (drift_split hi hi' p U R).trans ((add_le_add (mul_le_mul he (hprev S hS)
      (hs_nonneg _) (by positivity)) h1).trans ?_)
    rw [h2]
    exact drift_budget _ _ (hs_nonneg _)

/-- Commutator bound at the scale of the inductive norm estimate. -/
theorem Decays.drift_le (h : p.Decays U I)
    (hprev : ∀ S ⊆ I, hs (p.joint S * R) ≤ survival ^ S.card * hs R) :
    drift (p.joint I) U R ≤ survival ^ I.card * hs R / 64 := by
  have h1 := drift_aux h hprev Subset.rfl (empty_subset I) (disjoint_empty_right _)
  rw [joint_empty, Matrix.one_mul, card_empty, add_zero] at h1
  have := survival_pos
  refine h1.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (hs_nonneg _)) (sub_le_self _ (by positivity))) (by norm_num))

end Tests

end ManyBody.Crossing

end
