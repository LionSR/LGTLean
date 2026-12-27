/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import LGTLean.Net.ShellComparison

/-!
# Exponential decay of the influence of the boundary from one scale

Let `p ≤ p'` be two sets of probabilities for the random clusters of
`LGTLean/Net/SpinClusters.lean`, and `q(i) = P'(i open) - P(i open)`. Around an element `i` let
`K 0 ⊆ K 1 ⊆ …` be boxes and `Q j ⊆ K (j + 1) \ K j` shells.

* `LGT.SpinClusters.mean_sub_mean_le_of_increment` — if `G(O') - G(O) ≤ B(O')` for all `O ⊆ O'`,
  then `mean' G - mean G ≤ mean' B`. This replaces a monotone coupling of the two laws. *Reason:*
  `U(O') = min_{O ⊆ O'} G(O)` is decreasing and `G - B ≤ U ≤ G`.
* `LGT.SpinClusters.mean_sub_mean_le_of_shells` — **let `p = p'` in `K n`, let the conditional
  means of `F` given the elements outside `K 0` increase by at most `ℓ` in the outside elements, let
  the conditional mean given the elements outside `K j` be determined by a good configuration of the
  shell `Q j`, and let `Q j` be not good with the conditional probability at most `ε j`, whatever
  the elements outside `K (j + 1)` are. Then**

  `mean' F - mean F ≤ ℓ (∑_{j < n} (∏_{i < j} ε i) ∑_{i ∈ Q j} q(i) + ∏_{i < n} ε i)`.

  An element of the shell `Q j` is in the bound with the probability that all shells inside `Q j`
  are not good. *Proof:* induction on `n`, from the inside outwards.
* `LGT.le_exp_of_shells` — the resulting system of linear inequalities for `q` has only
  exponentially small solutions, when `ℓ` is small compared with a constant that depends on the
  shells only.
* `LGT.SpinClusters.openProb_sub_le_exp` — **the two results together: the influence of the boundary
  decays exponentially in the distance, if it is small in the boxes `K 0` of one fixed size.**

The good configurations are a hypothesis here. This file mentions no gauge theory; it belongs in
QICLean.
-/

open Finset LGT.Ising Filter Topology

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-! ### The linear system -/

/-- **A system of linear inequalities with exponentially small solutions.** `d` is the distance from
the boundary, `r j` bounds the distance of the shell `Q i j` from `i`, and `a j` is the weight of
the shell. -/
theorem le_exp_of_shells {ι : Type*} [Fintype ι] {q c d : ι → ℝ} {a r W : ℕ → ℝ}
    {n : ι → ℕ} {Q : ι → ℕ → Finset ι} {φ θ D C : ℝ} {N : ℕ} (hφ : 0 ≤ φ) (hθ : 0 ≤ θ)
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ j, 0 ≤ a j) (hW : ∀ j, 0 ≤ W j) (hd : ∀ i, 0 ≤ d i)
    (hqc : ∀ i, q i ≤ c i) (hn : ∀ i, n i ≤ N)
    (hq : ∀ i, D ≤ d i → q i ≤ c i * φ * (∑ j ∈ range (n i), a j * ∑ k ∈ Q i j, q k + a (n i)))
    (hr : ∀ i, D ≤ d i → ∀ j < n i, ∀ k ∈ Q i j, d i - r j ≤ d k)
    (hQW : ∀ i, D ≤ d i → ∀ j < n i, ∑ k ∈ Q i j, c k ≤ W j)
    (hlast : ∀ i, D ≤ d i → a (n i) ≤ C * Real.exp (-(θ * d i)))
    (hsmall : φ * ∑ j ∈ range N, a j * (W j * Real.exp (θ * r j)) ≤ 1 / 2) (i : ι) :
    q i ≤ max (Real.exp (θ * D)) (2 * φ * C) * c i * Real.exp (-(θ * d i)) := by
  set A := max (Real.exp (θ * D)) (2 * φ * C) with hA
  have hA0 : 0 < A := lt_max_of_lt_left (Real.exp_pos _)
  -- one step
  have step : ∀ M, 0 ≤ M → (∀ i, q i ≤ M * c i * Real.exp (-(θ * d i))) →
      ∀ i, q i ≤ (A / 2 + max (A / 2) (M / 2)) * c i * Real.exp (-(θ * d i)) := fun M hM h i ↦ by
    have he := Real.exp_pos (-(θ * d i))
    have hci := hc i
    by_cases hi : D ≤ d i
    · have h1 : ∑ j ∈ range (n i), a j * ∑ k ∈ Q i j, q k ≤
          (∑ j ∈ range N, a j * (W j * Real.exp (θ * r j))) * (M * Real.exp (-(θ * d i))) := by
        rw [sum_mul]
        refine (sum_le_sum fun j hj ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (hn i)) fun j _ _ ↦ by have := ha j; have := hW j; positivity)
        have hj' := mem_range.1 hj
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (ha j)
        calc ∑ k ∈ Q i j, q k
            ≤ ∑ k ∈ Q i j, c k * (M * (Real.exp (θ * r j) * Real.exp (-(θ * d i)))) := by
              refine sum_le_sum fun k hk ↦ (h k).trans ?_
              rw [mul_comm M, mul_assoc]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (hc k)
              rw [← Real.exp_add]
              have := mul_le_mul_of_nonneg_left (hr i hi j hj' k hk) hθ
              exact Real.exp_le_exp.2 (by linarith)
          _ ≤ W j * (M * (Real.exp (θ * r j) * Real.exp (-(θ * d i)))) := by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (hQW i hi j hj') (by positivity)
          _ = _ := by ring
      have h2 : 2 * φ * C ≤ A := le_max_right _ _
      calc q i ≤ c i * φ * (∑ j ∈ range (n i), a j * ∑ k ∈ Q i j, q k + a (n i)) := hq i hi
        _ ≤ c i * φ * ((∑ j ∈ range N, a j * (W j * Real.exp (θ * r j))) *
              (M * Real.exp (-(θ * d i))) + C * Real.exp (-(θ * d i))) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 (hlast i hi)) (by positivity)
        _ = (φ * (∑ j ∈ range N, a j * (W j * Real.exp (θ * r j))) * M + φ * C) *
              (c i * Real.exp (-(θ * d i))) := by ring
        _ ≤ (1 / 2 * M + A / 2) * (c i * Real.exp (-(θ * d i))) := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ (by linarith)) (by positivity)
            exact mul_le_mul_of_nonneg_right hsmall hM
        _ ≤ (A / 2 + max (A / 2) (M / 2)) * (c i * Real.exp (-(θ * d i))) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right (A / 2) (M / 2)])
              (by positivity)
        _ = _ := by ring
    · have h1 : 1 ≤ A * Real.exp (-(θ * d i)) := by
        calc (1 : ℝ) = Real.exp (θ * D) * Real.exp (-(θ * D)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ A * Real.exp (-(θ * d i)) := mul_le_mul (le_max_left _ _)
              (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_le.1 hi).le hθ)))
              (Real.exp_pos _).le hA0.le
      calc q i ≤ c i := hqc i
        _ ≤ c i * (A * Real.exp (-(θ * d i))) := le_mul_of_one_le_right hci h1
        _ ≤ c i * ((A / 2 + max (A / 2) (M / 2)) * Real.exp (-(θ * d i))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ he.le) hci
            linarith [le_max_left (A / 2) (M / 2)]
        _ = _ := by ring
  -- the iteration
  set M₀ := Real.exp (θ * ∑ k, d k) with hM₀
  have key : ∀ m : ℕ, ∀ i, q i ≤ (A + M₀ * (1 / 2) ^ m) * c i * Real.exp (-(θ * d i)) := by
    intro m
    induction m with
    | zero =>
      intro i
      have h1 : 1 ≤ M₀ * Real.exp (-(θ * d i)) := by
        rw [hM₀, ← Real.exp_add, ← Real.exp_zero]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left
          (single_le_sum (f := d) (fun k _ ↦ hd k) (mem_univ i)) hθ
        linarith
      have h2 : 1 ≤ (A + M₀ * (1 / 2) ^ 0) * Real.exp (-(θ * d i)) := by
        have := mul_pos hA0 (Real.exp_pos (-(θ * d i)))
        rw [pow_zero, mul_one, add_mul]
        linarith
      calc q i ≤ c i := hqc i
        _ ≤ c i * _ := le_mul_of_one_le_right (hc i) h2
        _ = _ := by ring
    | succ m ih =>
      intro i
      have h0 : 0 < M₀ * (1 / 2) ^ m := by positivity
      refine (step _ (by positivity) ih i).trans (le_of_eq ?_)
      rw [max_eq_right (by linarith), pow_succ]
      ring
  have h1 : Tendsto (fun m : ℕ ↦ (A + M₀ * (1 / 2 : ℝ) ^ m) * c i * Real.exp (-(θ * d i))) atTop
      (𝓝 ((A + M₀ * 0) * c i * Real.exp (-(θ * d i)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M₀).const_add
      A).mul_const _ |>.mul_const _
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 fun m ↦ key m i

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p p' p₀ : E → ℝ}

/-! ### Increments in place of a coupling -/

/-- **Increments in place of a coupling.** See the module docstring. -/
theorem mean_sub_mean_le_of_increment (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (h : ∀ e, p e ≤ p' e) {G B : Finset E → ℝ} (hG : ∀ O O', O ⊆ O' → G O' - G O ≤ B O') :
    mean f p' G - mean f p G ≤ mean f p' B := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  set U : Finset E → ℝ := fun O ↦ O.powerset.inf' ⟨∅, empty_mem_powerset O⟩ G with hU
  have h1 : ∀ O, U O ≤ G O := fun O ↦ inf'_le _ (mem_powerset_self O)
  have h2 : ∀ O, G O ≤ U O + B O := fun O ↦ by
    obtain ⟨O', hO', h3⟩ := exists_mem_eq_inf' ⟨∅, empty_mem_powerset O⟩ G
    have h4 := hG O' O (mem_powerset.1 hO')
    have h5 : U O = G O' := h3
    linarith
  have h3 : Monotone fun O ↦ -1 * U O := fun O O' hO ↦ by
    have h4 : U O' ≤ U O := inf'_mono G (powerset_mono.2 hO) _
    beta_reduce
    linarith
  have h4 := mean_le_mean (f := f) hp hp1 h h3
  rw [mean_const_mul, mean_const_mul] at h4
  have h5 := mean_mono (f := f) hp hp1' h1
  have h6 := mean_mono (f := f) hp' hp1 h2
  rw [mean_add] at h6
  linarith

theorem openProb_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e) (i : E) :
    openProb f p i ≤ openProb f p' i :=
  mean_le_mean hp hp1 h fun O O' hO ↦ by
    by_cases h1 : i ∈ O
    · rw [ite_eq_left h1, ite_eq_left (hO h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [zero_le_one, le_rfl]

/-! ### The shells -/

open scoped Classical in
/-- One more shell: a bound for all probabilities that agree with `p₀` in `K` gives a bound for
those that agree with `p₀` in a larger set `K'` that contains the shell `Q` around `K`. `H p` is
the first part of the bound, a mean of the function `Φ`. -/
private theorem shell_step {K K' Q : Finset E} (hK : K ⊆ K') (hQK : Disjoint Q K)
    {F Φ : Finset E → ℝ} {b ε : ℝ} (hb : 0 ≤ b) {good : Set (Finset E)} (hΦ : Monotone Φ)
    (ih : ∀ p p' : E → ℝ, (∀ e, 0 ≤ p e) → (∀ e, p' e ≤ 1) → (∀ e, p e ≤ p' e) →
      (∀ e ∈ K, p e = p₀ e) → (∀ e ∈ K, p' e = p₀ e) →
      mean f p' F - mean f p F ≤ mean f p' Φ - mean f p Φ + b)
    (hgood : ∀ η η', η ∩ Q ∈ good → η ∩ Q = η' ∩ Q →
      mean f (outerValues K p₀ η) F = mean f (outerValues K p₀ η') F)
    (hbad : ∀ η, mean f (outerValues K' p₀ η) (fun O ↦ if O ∩ Q ∈ good then 0 else 1) ≤ ε)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hpK : ∀ e ∈ K', p e = p₀ e) (hpK' : ∀ e ∈ K', p' e = p₀ e) :
    mean f p' F - mean f p F ≤ mean f p' Φ - mean f p Φ +
      b * (∑ i ∈ Q, (openProb f p' i - openProb f p i) + ε) := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  have hQ : ∀ O : Finset E, (O \ K) ∩ Q = O ∩ Q := fun O ↦ by
    ext e
    simp only [mem_inter, Finset.mem_sdiff]
    exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, disjoint_left.1 hQK h1.2⟩, h1.2⟩⟩
  have hcard : ∀ O : Finset E, ∑ i ∈ Q, (if i ∈ O then 1 else 0 : ℝ) = ((O ∩ Q).card : ℝ) :=
    fun O ↦ by rw [sum_ite_mem, sum_const, inter_comm, nsmul_eq_mul, mul_one]
  -- conditional means
  set X : (Finset E → ℝ) → Finset E → ℝ := fun F O ↦ mean f (outerValues K p (O \ K)) F with hX
  have e1 : ∀ F, mean f p F = mean f p (X F) := fun F ↦ mean_eq_outer K hp hp1' F
  have e2 : ∀ F, mean f p' F = mean f p' (X F) := fun F ↦ by
    have h1 : ∀ e ∈ K, p e = p' e := fun e he ↦ (hpK e (hK he)).trans (hpK' e (hK he)).symm
    rw [mean_eq_outer K hp' hp1 F]
    simp only [hX, outerValues_congr K h1]
  have hin : ∀ η, ∀ e ∈ K, outerValues K p η e = p₀ e := fun η e he ↦ by
    simp only [outerValues, he, ite_true]
    exact hpK e (hK he)
  set G : Finset E → ℝ := fun O ↦ X F O + (-1 * X Φ O + -b * ∑ i ∈ Q, if i ∈ O then 1 else 0)
    with hG
  have hinc : ∀ O O', O ⊆ O' → G O' - G O ≤ b * if O' ∩ Q ∈ good then 0 else 1 := by
    intro O O' hO
    have hO1 : O \ K ⊆ O' \ K := sdiff_subset_sdiff hO le_rfl
    have h1 := ih _ _ (outerValues_nonneg K hp (O \ K)) (outerValues_le_one K hp1' (O' \ K))
      (outerValues_mono K hO1) (hin _) (hin _)
    have h2 : X Φ O ≤ X Φ O' := mean_le_mean (outerValues_nonneg K hp _)
      (outerValues_le_one K hp1' _) (outerValues_mono K hO1) hΦ
    change X F O' - X F O ≤ X Φ O' - X Φ O + b at h1
    simp only [hG, hcard]
    by_cases h3 : O ∩ Q = O' ∩ Q
    · rw [h3]
      split_ifs with h4
      · have h5 : X F O' = X F O := by
          have h6 := hgood (O' \ K) (O \ K) (by rw [hQ]; exact h4) (by rw [hQ, hQ, h3])
          have h7 : ∀ e ∈ K, p e = p₀ e := fun e he ↦ hpK e (hK he)
          simp only [hX, outerValues_congr K h7]
          exact h6
        rw [h5]
        linarith
      · linarith
    · have h4 : (O ∩ Q).card < (O' ∩ Q).card :=
        card_lt_card ((inter_subset_inter_right hO).ssubset_of_ne h3)
      have h5 : ((O ∩ Q).card : ℝ) + 1 ≤ (O' ∩ Q).card := by exact_mod_cast h4
      have h6 := mul_le_mul_of_nonneg_left h5 hb
      have h7 : 0 ≤ b * (if O' ∩ Q ∈ good then 0 else 1 : ℝ) :=
        mul_nonneg hb (by split_ifs; exacts [le_rfl, zero_le_one])
      linarith
  have h1 := mean_sub_mean_le_of_increment (f := f) hp hp1 h hinc
  have h2 : mean f p' (fun O ↦ if O ∩ Q ∈ good then 0 else 1) ≤ ε := by
    rw [mean_eq_outer K' hp' hp1]
    refine (mean_mono hp' hp1 fun O ↦ ?_).trans (mean_const hp' hp1 ε).le
    rw [outerValues_congr K' hpK']
    exact hbad _
  rw [mean_const_mul] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hb)
  simp only [hG] at h3
  rw [mean_add, mean_add, mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
    mean_const_mul, mean_sum, mean_sum, ← e1, ← e1, ← e2, ← e2] at h3
  rw [sum_sub_distrib]
  simp only [openProb]
  linarith

open scoped Classical in
/-- **The comparison through many shells.** See the module docstring. -/
theorem mean_sub_mean_le_of_shells {K Q : ℕ → Finset E} {F : Finset E → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j)
    {good : ℕ → Set (Finset E)} {n : ℕ}
    (hosc : ∀ η η', η ⊆ η' →
      mean f (outerValues (K 0) p₀ η') F - mean f (outerValues (K 0) p₀ η) F ≤ ℓ)
    (hK : ∀ j < n, K j ⊆ K (j + 1)) (hQK : ∀ j < n, Disjoint (Q j) (K j))
    (hgood : ∀ j < n, ∀ η η', η ∩ Q j ∈ good j → η ∩ Q j = η' ∩ Q j →
      mean f (outerValues (K j) p₀ η) F = mean f (outerValues (K j) p₀ η') F)
    (hbad : ∀ j < n, ∀ η, mean f (outerValues (K (j + 1)) p₀ η)
      (fun O ↦ if O ∩ Q j ∈ good j then 0 else 1) ≤ ε j)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hpK : ∀ e ∈ K n, p e = p₀ e) (hpK' : ∀ e ∈ K n, p' e = p₀ e) :
    mean f p' F - mean f p F ≤ ℓ * (∑ j ∈ range n, (∏ i ∈ range j, ε i) *
      ∑ i ∈ Q j, (openProb f p' i - openProb f p i) + ∏ i ∈ range n, ε i) := by
  -- the first part of the bound as a mean
  set Φ : ℕ → Finset E → ℝ := fun n O ↦ ∑ j ∈ range n,
    (ℓ * ∏ i ∈ range j, ε i) * ∑ i ∈ Q j, if i ∈ O then 1 else 0 with hΦ
  have hw : ∀ j, 0 ≤ ℓ * ∏ i ∈ range j, ε i := fun j ↦
    mul_nonneg hℓ (prod_nonneg fun i _ ↦ hε i)
  have hmean : ∀ (n : ℕ) (q : E → ℝ), mean f q (Φ n) =
      ∑ j ∈ range n, (ℓ * ∏ i ∈ range j, ε i) * ∑ i ∈ Q j, openProb f q i := fun n q ↦ by
    simp only [hΦ]
    rw [mean_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mean_const_mul, mean_sum]
    rfl
  have hmono : ∀ n, Monotone (Φ n) := fun n O O' hO ↦ by
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (hw j)
    by_cases h1 : i ∈ O
    · rw [ite_eq_left h1, ite_eq_left (hO h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [zero_le_one, le_rfl]
  have key : ∀ k ≤ n, ∀ p p' : E → ℝ, (∀ e, 0 ≤ p e) → (∀ e, p' e ≤ 1) → (∀ e, p e ≤ p' e) →
      (∀ e ∈ K k, p e = p₀ e) → (∀ e ∈ K k, p' e = p₀ e) →
      mean f p' F - mean f p F ≤
        mean f p' (Φ k) - mean f p (Φ k) + ℓ * ∏ i ∈ range k, ε i := by
    intro k
    induction k with
    | zero =>
      intro _ p p' hp hp1 h hpK hpK'
      have hp1' := fun e ↦ (h e).trans (hp1 e)
      have hp' := fun e ↦ (hp e).trans (h e)
      have h1 := mean_sub_mean_le_of_increment (f := f) hp hp1 h
        (G := fun O ↦ mean f (outerValues (K 0) p₀ (O \ K 0)) F) (B := fun _ ↦ ℓ)
        fun O O' hO ↦ hosc _ _ (sdiff_subset_sdiff hO le_rfl)
      rw [mean_const hp' hp1] at h1
      rw [mean_eq_outer (K 0) hp hp1' F, mean_eq_outer (K 0) hp' hp1 F, hmean, hmean]
      simp only [outerValues_congr (K 0) hpK, outerValues_congr (K 0) hpK', range_zero, sum_empty,
        prod_empty]
      linarith
    | succ k ih =>
      intro hk p p' hp hp1 h hpK hpK'
      have h1 := shell_step (f := f) (hK k hk) (hQK k hk) (hw k) (hmono k) (ih (by omega))
        (hgood k hk) (hbad k hk) hp hp1 h hpK hpK'
      refine h1.trans (le_of_eq ?_)
      simp only [hmean]
      rw [sum_range_succ, sum_range_succ, prod_range_succ, sum_sub_distrib]
      ring
  refine (key n le_rfl p p' hp hp1 h hpK hpK').trans (le_of_eq ?_)
  rw [hmean, hmean, ← sum_sub_distrib, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_sub_distrib]
  ring

open scoped Classical in
/-- **Exponential decay from one scale.** `d` is the distance from the boundary. An element `i` with
`D ≤ d i` has the boxes `K i j` and the shells `Q i j`, `j < n i`, inside the set where `p = p'`.

* `hosc`: in the box `K i 0` the influence of the boundary on `i` is at most `c i * φ`;
* `hgood`, `hbad`: the good configurations of a shell decouple the inside, and a shell is not good
  with the conditional probability at most `ε j`;
* `hr`, `hQW`, `hlast`, `hsmall`: the shells have the radii `r j`, the constants `c` add up to at
  most `W j` in a shell, and `φ` is small compared with the resulting constant. -/
theorem openProb_sub_le_exp (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {c d : E → ℝ} {ε r W : ℕ → ℝ} {n : E → ℕ} {K Q : E → ℕ → Finset E}
    {good : E → ℕ → Set (Finset E)} {φ θ D C : ℝ} {N : ℕ} (hφ : 0 ≤ φ) (hθ : 0 ≤ θ)
    (hc : ∀ i, 0 ≤ c i) (hε : ∀ j, 0 ≤ ε j) (hW : ∀ j, 0 ≤ W j) (hd : ∀ i, 0 ≤ d i)
    (hn : ∀ i, n i ≤ N) (hqc : ∀ i, openProb f p' i - openProb f p i ≤ c i)
    (hpK : ∀ i, D ≤ d i → ∀ e ∈ K i (n i), p' e = p e)
    (hosc : ∀ i, D ≤ d i → ∀ η η', η ⊆ η' →
      openProb f (outerValues (K i 0) p η') i - openProb f (outerValues (K i 0) p η) i ≤ c i * φ)
    (hK : ∀ i, D ≤ d i → ∀ j < n i, K i j ⊆ K i (j + 1))
    (hQK : ∀ i, D ≤ d i → ∀ j < n i, Disjoint (Q i j) (K i j))
    (hgood : ∀ i, D ≤ d i → ∀ j < n i, ∀ η η', η ∩ Q i j ∈ good i j → η ∩ Q i j = η' ∩ Q i j →
      openProb f (outerValues (K i j) p η) i = openProb f (outerValues (K i j) p η') i)
    (hbad : ∀ i, D ≤ d i → ∀ j < n i, ∀ η, mean f (outerValues (K i (j + 1)) p η)
      (fun O ↦ if O ∩ Q i j ∈ good i j then 0 else 1) ≤ ε j)
    (hr : ∀ i, D ≤ d i → ∀ j < n i, ∀ k ∈ Q i j, d i - r j ≤ d k)
    (hQW : ∀ i, D ≤ d i → ∀ j < n i, ∑ k ∈ Q i j, c k ≤ W j)
    (hlast : ∀ i, D ≤ d i → ∏ j ∈ range (n i), ε j ≤ C * Real.exp (-(θ * d i)))
    (hsmall : φ * ∑ j ∈ range N, (∏ i ∈ range j, ε i) * (W j * Real.exp (θ * r j)) ≤ 1 / 2)
    (i : E) :
    openProb f p' i - openProb f p i ≤
      max (Real.exp (θ * D)) (2 * φ * C) * c i * Real.exp (-(θ * d i)) :=
  le_exp_of_shells (q := fun i ↦ openProb f p' i - openProb f p i)
    (a := fun j ↦ ∏ i ∈ range j, ε i) (Q := Q) hφ hθ hc
    (fun _ ↦ prod_nonneg fun i _ ↦ hε i) hW hd hqc hn
    (fun i hi ↦ mean_sub_mean_le_of_shells
      (mul_nonneg (hc i) hφ) hε (hosc i hi) (hK i hi) (hQK i hi) (hgood i hi) (hbad i hi)
      hp hp1 h (fun _ _ ↦ rfl) (hpK i hi)) hr hQW hlast hsmall i

end FactorClusters

namespace SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p p' p₀ : E → ℝ}

/-! ### Spins -/

/-- **Increments in place of a coupling.** See the module docstring. -/
theorem mean_sub_mean_le_of_increment (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (h : ∀ e, p e ≤ p' e) {G B : Finset E → ℝ} (hG : ∀ O O', O ⊆ O' → G O' - G O ≤ B O') :
    mean S p' G - mean S p G ≤ mean S p' B :=
  FactorClusters.mean_sub_mean_le_of_increment (f := rankFactor S) hp hp1 h hG

theorem openProb_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e) (i : E) :
    openProb S p i ≤ openProb S p' i :=
  FactorClusters.openProb_le (f := rankFactor S) hp hp1 h i

open scoped Classical in
/-- **The comparison through many shells.** See the module docstring. -/
theorem mean_sub_mean_le_of_shells {K Q : ℕ → Finset E} {F : Finset E → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j)
    {good : ℕ → Set (Finset E)} {n : ℕ}
    (hosc : ∀ η η', η ⊆ η' →
      mean S (outerValues (K 0) p₀ η') F - mean S (outerValues (K 0) p₀ η) F ≤ ℓ)
    (hK : ∀ j < n, K j ⊆ K (j + 1)) (hQK : ∀ j < n, Disjoint (Q j) (K j))
    (hgood : ∀ j < n, ∀ η η', η ∩ Q j ∈ good j → η ∩ Q j = η' ∩ Q j →
      mean S (outerValues (K j) p₀ η) F = mean S (outerValues (K j) p₀ η') F)
    (hbad : ∀ j < n, ∀ η, mean S (outerValues (K (j + 1)) p₀ η)
      (fun O ↦ if O ∩ Q j ∈ good j then 0 else 1) ≤ ε j)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hpK : ∀ e ∈ K n, p e = p₀ e) (hpK' : ∀ e ∈ K n, p' e = p₀ e) :
    mean S p' F - mean S p F ≤ ℓ * (∑ j ∈ range n, (∏ i ∈ range j, ε i) *
      ∑ i ∈ Q j, (openProb S p' i - openProb S p i) + ∏ i ∈ range n, ε i) :=
  FactorClusters.mean_sub_mean_le_of_shells (f := rankFactor S)
    hℓ hε hosc hK hQK hgood hbad hp hp1 h hpK hpK'

open scoped Classical in
/-- **Exponential decay from one scale.** `d` is the distance from the boundary. An element `i` with
`D ≤ d i` has the boxes `K i j` and the shells `Q i j`, `j < n i`, inside the set where `p = p'`.

* `hosc`: in the box `K i 0` the influence of the boundary on `i` is at most `c i * φ`;
* `hgood`, `hbad`: the good configurations of a shell decouple the inside, and a shell is not good
  with the conditional probability at most `ε j`;
* `hr`, `hQW`, `hlast`, `hsmall`: the shells have the radii `r j`, the constants `c` add up to at
  most `W j` in a shell, and `φ` is small compared with the resulting constant. -/
theorem openProb_sub_le_exp (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {c d : E → ℝ} {ε r W : ℕ → ℝ} {n : E → ℕ} {K Q : E → ℕ → Finset E}
    {good : E → ℕ → Set (Finset E)} {φ θ D C : ℝ} {N : ℕ} (hφ : 0 ≤ φ) (hθ : 0 ≤ θ)
    (hc : ∀ i, 0 ≤ c i) (hε : ∀ j, 0 ≤ ε j) (hW : ∀ j, 0 ≤ W j) (hd : ∀ i, 0 ≤ d i)
    (hn : ∀ i, n i ≤ N) (hqc : ∀ i, openProb S p' i - openProb S p i ≤ c i)
    (hpK : ∀ i, D ≤ d i → ∀ e ∈ K i (n i), p' e = p e)
    (hosc : ∀ i, D ≤ d i → ∀ η η', η ⊆ η' →
      openProb S (outerValues (K i 0) p η') i - openProb S (outerValues (K i 0) p η) i ≤ c i * φ)
    (hK : ∀ i, D ≤ d i → ∀ j < n i, K i j ⊆ K i (j + 1))
    (hQK : ∀ i, D ≤ d i → ∀ j < n i, Disjoint (Q i j) (K i j))
    (hgood : ∀ i, D ≤ d i → ∀ j < n i, ∀ η η', η ∩ Q i j ∈ good i j → η ∩ Q i j = η' ∩ Q i j →
      openProb S (outerValues (K i j) p η) i = openProb S (outerValues (K i j) p η') i)
    (hbad : ∀ i, D ≤ d i → ∀ j < n i, ∀ η, mean S (outerValues (K i (j + 1)) p η)
      (fun O ↦ if O ∩ Q i j ∈ good i j then 0 else 1) ≤ ε j)
    (hr : ∀ i, D ≤ d i → ∀ j < n i, ∀ k ∈ Q i j, d i - r j ≤ d k)
    (hQW : ∀ i, D ≤ d i → ∀ j < n i, ∑ k ∈ Q i j, c k ≤ W j)
    (hlast : ∀ i, D ≤ d i → ∏ j ∈ range (n i), ε j ≤ C * Real.exp (-(θ * d i)))
    (hsmall : φ * ∑ j ∈ range N, (∏ i ∈ range j, ε i) * (W j * Real.exp (θ * r j)) ≤ 1 / 2)
    (i : E) :
    openProb S p' i - openProb S p i ≤
      max (Real.exp (θ * D)) (2 * φ * C) * c i * Real.exp (-(θ * d i)) :=
  FactorClusters.openProb_sub_le_exp (f := rankFactor S)
    hp hp1 h hφ hθ hc hε hW hd hn hqc hpK hosc hK hQK hgood
    hbad hr hQW hlast hsmall i

end SpinClusters

end LGT

end
