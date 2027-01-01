/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterExploration
import LGTLean.Net.RandomCluster
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of random-cluster means in the couplings

The random clusters `LGT.RandomCluster.weight K a D` for subgroups `K e`, `D` of a finite abelian
group, with the odds `a e > 0`.

* `LGT.RandomCluster.isMonotoneWeight_weight`: the weight is monotone in the sense of
  `LGT.DecisionTree.IsMonotoneWeight`.
* `LGT.RandomCluster.hasDerivAt_mean`: **if the odds depend on `t`, the derivative of the mean of
  `f` is `Σ_e (a_e'/a_e) Cov(f, 1{e ∈ O})`.**
* `LGT.RandomCluster.exists_deriv_mean_ge`: for an increasing event that is determined by the
  clusters of each of the sets `b k`, `k ∈ K₀`, let `θ` be its probability, let `M` bound the sums
  over `k` of the probabilities that `e` is joined to `b k`, and let `a_e'/a_e ≥ c`. Then
  `θ' ≥ c (|K₀|/M) θ (1 - θ)`.

The last statement is the step in the proof of Theorem `thm:RCM` of H. Duminil-Copin, A. Raoufi,
V. Tassion, arXiv:1705.03104v2, without the choice of a box. The constant contains `a_e'/a_e` only,
so it does not change if the odds of some elements tend to zero and those of others to infinity, as
in the limit of small time steps.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  (K : E → Subgroup 𝒢) (D : Subgroup 𝒢)

variable {K D} in
theorem weight_pos {a : E → ℝ} (ha : ∀ e, 0 < a e) (O : Finset E) : 0 < weight K a D O :=
  mul_pos (prod_pos fun e _ ↦ ha e) (Nat.cast_pos.2 Nat.card_pos)

/-- **The weights of random clusters are monotone.** -/
theorem isMonotoneWeight_weight {a : E → ℝ} (ha : ∀ e, 0 < a e) :
    IsMonotoneWeight (weight K a D) :=
  .of_lattice (weight_pos ha) (weight_mul_weight_le (fun e ↦ (ha e).le) le_rfl)

/-- **The derivative of a mean** in the couplings. -/
theorem hasDerivAt_mean {a : E → ℝ → ℝ} {a' : E → ℝ} {t : ℝ} (ha : ∀ e, 0 < a e t)
    (hd : ∀ e, HasDerivAt (a e) (a' e) t) (f : Finset E → ℝ) :
    HasDerivAt (fun s ↦ mean (weight K (fun e ↦ a e s) D) f)
      (∑ e, a' e / a e t *
        cov (weight K (fun e ↦ a e t) D) f fun O ↦ if e ∈ O then 1 else 0) t := by
  set μ := weight K (fun e ↦ a e t) D with hμ
  have hpos : ∀ O, 0 < μ O := weight_pos ha
  -- the derivative of one weight
  have h1 : ∀ O, HasDerivAt (fun s ↦ weight K (fun e ↦ a e s) D O)
      (μ O * ∑ e, a' e / a e t * if e ∈ O then 1 else 0) t := fun O ↦ by
    have h2 := (HasDerivAt.fun_finsetProd (u := O) fun e _ ↦ hd e).mul_const
      (Nat.card (comp K D O) : ℝ)
    refine h2.congr_deriv ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, smul_eq_mul]
    rw [hμ, weight, mul_right_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun e he ↦ ?_
    rw [← mul_prod_erase O (fun e ↦ a e t) he]
    have := (ha e).ne'
    field_simp
  have h2 : ∀ F : Finset E → ℝ, HasDerivAt (fun s ↦ ∑ O, F O * weight K (fun e ↦ a e s) D O)
      (∑ e, a' e / a e t * ∑ O, F O * (if e ∈ O then 1 else 0) * μ O) t := fun F ↦ by
    refine (HasDerivAt.fun_sum fun O _ ↦ (h1 O).const_mul (F O)).congr_deriv ?_
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ ↦ sum_congr rfl fun O _ ↦ by ring
  have h3 := h2 fun _ ↦ 1
  simp only [one_mul] at h3
  have h4 : ∑ O, μ O ≠ 0 := (sum_pos (fun O _ ↦ hpos O) univ_nonempty).ne'
  refine ((h2 f).div h3 h4).congr_deriv ?_
  have key : ∀ (r A B : E → ℝ) (F Z : ℝ), Z ≠ 0 → ((∑ e, r e * A e) * Z - F * ∑ e, r e * B e) /
      Z ^ 2 = ∑ e, r e * (A e / Z - F / Z * (B e / Z)) := fun r A B F Z hZ ↦ by
    rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun e _ ↦ ?_
    field_simp
  exact key _ _ _ _ _ h4

theorem mean_mem_Icc {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) {f : Finset E → ℝ} (h0 : ∀ O, 0 ≤ f O)
    (h1 : ∀ O, f O ≤ 1) : mean μ f ∈ Set.Icc 0 1 := by
  rw [← cond_empty]
  exact cond_mem_Icc hμ (subset_refl ∅) h0 h1

open scoped Classical in
/-- **The differential inequality.** See the module docstring. `D₀` is the set of the elements that
the exploration may ask for, and `A` the event. -/
theorem exists_deriv_mean_ge {V : Type*} {S : E → Finset V} {a : E → ℝ → ℝ} {a' : E → ℝ} {t c : ℝ}
    (ha : ∀ e, 0 < a e t) (hd : ∀ e, HasDerivAt (a e) (a' e) t) (hc : 0 ≤ c)
    (hac : ∀ e, c ≤ a' e / a e t) {A : Finset E → Prop} (hA : ∀ O O', O ⊆ O' → A O → A O')
    {ι : Type*} (K₀ : Finset ι) (b : ι → Finset V) (D₀ : Finset E) {M : ℝ} (hM0 : 0 < M)
    (hAb : ∀ k ∈ K₀, ∀ O O', cluster S (O ∩ D₀) (b k) = cluster S (O' ∩ D₀) (b k) → (A O ↔ A O'))
    (hM : ∀ e ∈ D₀, ∑ k ∈ K₀, mean (weight K (fun e ↦ a e t) D)
      (fun O ↦ if ∃ v ∈ S e, Reach S O (b k) v then 1 else 0) ≤ M) :
    ∃ θ' : ℝ, HasDerivAt (fun s ↦ mean (weight K (fun e ↦ a e s) D) fun O ↦ if A O then 1 else 0)
        θ' t ∧
      c * (K₀.card / M) * (mean (weight K (fun e ↦ a e t) D) (fun O ↦ if A O then 1 else 0) *
        (1 - mean (weight K (fun e ↦ a e t) D) fun O ↦ if A O then 1 else 0)) ≤ θ' := by
  set μ := weight K (fun e ↦ a e t) D with hμ
  set f : Finset E → ℝ := fun O ↦ if A O then 1 else 0 with hf
  have H : IsMonotoneWeight μ := isMonotoneWeight_weight K D ha
  have hmono : Monotone f := fun O O' hO ↦ by
    simp only [hf]
    split_ifs with h2 h3
    exacts [le_rfl, (h3 (hA O O' hO h2)).elim, zero_le_one, le_rfl]
  have h0 : ∀ O, 0 ≤ f O := fun O ↦ by simp only [hf]; split_ifs <;> norm_num
  have h1 : ∀ O, f O ≤ 1 := fun O ↦ by simp only [hf]; split_ifs <;> norm_num
  refine ⟨_, hasDerivAt_mean K D ha hd f, ?_⟩
  have h2 := card_mul_variance_le H hmono h0 h1 K₀ b (fun k hk O O' h ↦ by
    simp only [hf, hAb k hk O O' h]) hM
  have h3 : cov μ f f = mean μ f * (1 - mean μ f) := by
    have h4 : (fun O ↦ f O * f O) = f := funext fun O ↦ by simp only [hf]; split_ifs <;> norm_num
    rw [cov, h4]
    ring
  have hcov := fun e ↦ cov_nonneg H hmono (monotone_mem e)
  rw [h3] at h2
  calc _ = c * (K₀.card * (mean μ f * (1 - mean μ f)) / M) := by ring
    _ ≤ c * ∑ e ∈ D₀, cov μ f fun O ↦ if e ∈ O then 1 else 0 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' hM0).2 h2) hc
    _ ≤ c * ∑ e, cov μ f fun O ↦ if e ∈ O then 1 else 0 :=
        mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hcov) hc
    _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hac e) (hcov e)

end LGT.RandomCluster

end
