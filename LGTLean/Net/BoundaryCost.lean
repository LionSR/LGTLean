/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LadderExcess
import LGTLean.Net.SignedIsing

/-!
# The free energy of fixed spins, for couplings that depend on the links

The Ising model on a finite graph in random clusters, with the couplings `a_e = s c_e`, `c_e ≥ 0`.
Let `Z` be the partition function, `Z_B` that with the spins `+1` on a set `B`, and `X(β_e)` the
effect of the fixed spins on the correlation of the ends of the link `e` (`LGT.Ising.excess`).

* **The mean value** (`LGT.Ising.exists_sum_weighted_excess_le`). Between `s₁` and `s₂` there is `s`
  with `Σ_e c_e/(2 (1 + s c_e)) X(β_e) ≤ log(Z/Z_B)/(s₂ - s₁)`, the right side at `s₁`.
* **The cost** (`LGT.Ising.spinSum_top_le`). Let `R` be a set of vertices and `F` one of links such
  that all spins on `B` are `+1` if those on `R` are and the ends of all links of `F` have equal
  spins. Then `Z ≤ 2^{|R|} Π_{f ∈ F} 2/(1 + t_f) Z_B`, `t_f = a_f/(2 + a_f)`.

For strong links the factor `2/(1 + t_f)` is close to one. In a system with a discretized time the
cost of fixed spins on a line in time is therefore of the order of its length and not of the number
of time steps. For equal couplings compare `LGT.Ising.exists_sum_excess_le`.

*Proof.* For the first statement `Σ_e c_e (1 + ⟨β_e⟩)/(2 (1 + s c_e))` is the derivative of the
logarithm of the partition function. The second one is the second inequality of Griffiths for the
functions `(1 + σ_r)/2` and `(1 + β_f)/2`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {a c : E → ℝ}

/-! ### The derivative of the free energy -/

theorem spinSum_congr_mul {D : Subgroup (V → ℤˣ)} {f g : (V → ℤˣ) → ℝ} (r : ℝ)
    (h : ∀ σ, f σ = r * g σ) : spinSum src dst a D f = r * spinSum src dst a D g := by
  rw [spinSum, spinSum, mul_sum]
  exact sum_congr rfl fun σ _ ↦ by rw [h, mul_assoc]

theorem spinSum_add {D : Subgroup (V → ℤˣ)} (f g : (V → ℤˣ) → ℝ) :
    spinSum src dst a D (fun σ ↦ f σ + g σ) = spinSum src dst a D f + spinSum src dst a D g := by
  simp only [spinSum, add_mul, sum_add_distrib]

open scoped Classical in
theorem hasDerivAt_spinSum (hc : ∀ e, 0 ≤ c e) (D : Subgroup (V → ℤˣ)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s ↦ spinSum src dst (fun e ↦ s * c e) D fun _ ↦ 1)
      (∑ e, c e / (1 + s * c e) * spinSum src dst (fun e ↦ s * c e) D fun σ ↦
        if σ ∈ equalEnds src dst e then 1 else 0) s := by
  have h1 : ∀ σ : V → ℤˣ, HasDerivAt (fun s ↦ ∏ e, (1 + s * c e *
      if σ ∈ equalEnds src dst e then (1 : ℝ) else 0)) (∑ e, c e / (1 + s * c e) *
        ((if σ ∈ equalEnds src dst e then 1 else 0) * ∏ e, (1 + s * c e *
          if σ ∈ equalEnds src dst e then (1 : ℝ) else 0))) s := fun σ ↦ by
    have h2 : ∀ e ∈ (univ : Finset E), HasDerivAt (fun s ↦ 1 + s * c e *
        if σ ∈ equalEnds src dst e then (1 : ℝ) else 0)
          (c e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) s := fun e _ ↦ by
      have h3 := (((hasDerivAt_id s).mul_const (c e)).mul_const
        (if σ ∈ equalEnds src dst e then (1 : ℝ) else 0)).const_add 1
      simpa using h3
    convert HasDerivAt.fun_finsetProd h2 using 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [smul_eq_mul, ← mul_prod_erase univ _ (mem_univ e)]
    have h4 : 1 + s * c e ≠ 0 := by have := mul_nonneg hs (hc e); positivity
    have h5 : 1 + c e * s ≠ 0 := by rwa [mul_comm (c e)]
    split_ifs
    · field_simp
    · simp
  have h2 := HasDerivAt.fun_sum (u := univ.filter fun σ : V → ℤˣ ↦ σ ∈ D) fun σ _ ↦ h1 σ
  simp only [spinSum, one_mul]
  convert h2 using 1
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ by rw [mul_sum]

theorem hasDerivAt_log_spinSum (hc : ∀ e, 0 ≤ c e) (D : Subgroup (V → ℤˣ)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s ↦ Real.log (spinSum src dst (fun e ↦ s * c e) D fun _ ↦ 1))
      (∑ e, c e / (2 * (1 + s * c e)) *
        (1 + clusterMean src dst (fun e ↦ s * c e) D (bondHom src dst e))) s := by
  classical
  have ha : ∀ e, 0 ≤ s * c e := fun e ↦ mul_nonneg hs (hc e)
  have hZ := spinSum_one_pos (src := src) (dst := dst) (D := D) ha
  convert (hasDerivAt_spinSum hc D hs).log hZ.ne' using 1
  rw [sum_div]
  refine sum_congr rfl fun e _ ↦ ?_
  have h1 : ∀ σ : V → ℤˣ, ((bondHom src dst e σ : ℤ) : ℝ) =
      2 * (if σ ∈ equalEnds src dst e then 1 else 0) + -1 * 1 := fun σ ↦ by
    rw [equalEnds_eq_ker, MonoidHom.mem_ker]
    rcases Int.units_eq_one_or (bondHom src dst e σ) with h | h <;> rw [h] <;> norm_num
  have h2 : spinSum src dst (fun e ↦ s * c e) D (fun σ ↦ ((bondHom src dst e σ : ℤ) : ℝ)) =
      2 * spinSum src dst (fun e ↦ s * c e) D (fun σ ↦
        if σ ∈ equalEnds src dst e then 1 else 0) +
          -1 * spinSum src dst (fun e ↦ s * c e) D fun _ ↦ 1 := by
    simp only [h1]
    rw [spinSum_add, spinSum_congr_mul 2 fun _ ↦ rfl, spinSum_congr_mul (-1) fun _ ↦ rfl]
  have h3 : 1 + s * c e ≠ 0 := by have := ha e; positivity
  rw [clusterMean_eq_spinSum, h2]
  field_simp
  ring

/-- **At some coupling between two given ones the fixed spins have a small effect.** -/
theorem exists_sum_weighted_excess_le (hc : ∀ e, 0 ≤ c e) (B : Finset V) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) {Λ : ℝ}
    (hΛ : spinSum src dst (fun e ↦ s₁ * c e) ⊤ (fun _ ↦ 1) ≤
      Real.exp Λ * spinSum src dst (fun e ↦ s₁ * c e) (plus B) fun _ ↦ 1) :
    ∃ s ∈ Set.Ioo s₁ s₂, ∑ e : E, c e / (2 * (1 + s * c e)) *
      excess src dst (fun e ↦ s * c e) (plus B) ⊤ (bondHom src dst e) ≤ Λ / (s₂ - s₁) := by
  set Z : Subgroup (V → ℤˣ) → ℝ → ℝ := fun D s ↦ spinSum src dst (fun e ↦ s * c e) D fun _ ↦ 1
    with hZ
  set g : ℝ → ℝ := fun s ↦ Real.log (Z (plus B) s) - Real.log (Z ⊤ s) with hg
  set g' : ℝ → ℝ := fun s ↦ ∑ e : E, c e / (2 * (1 + s * c e)) *
    excess src dst (fun e ↦ s * c e) (plus B) ⊤ (bondHom src dst e) with hg'
  have hd : ∀ s, 0 ≤ s → HasDerivAt g (g' s) s := fun s h ↦ by
    have h1 := (hasDerivAt_log_spinSum (src := src) (dst := dst) hc (plus B) h).sub
      (hasDerivAt_log_spinSum (src := src) (dst := dst) hc ⊤ h)
    convert h1 using 1
    rw [hg', ← sum_sub_distrib]
    exact sum_congr rfl fun e _ ↦ by rw [excess]; ring
  obtain ⟨s, hsI, h1⟩ := exists_hasDerivAt_eq_slope g g' hs
    (fun s h ↦ (hd s (hs₁.le.trans h.1)).continuousAt.continuousWithinAt)
    fun s h ↦ hd s (hs₁.le.trans h.1.le)
  refine ⟨s, hsI, ?_⟩
  change g' s ≤ _
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hs₂ : 0 ≤ s₂ := by linarith
  have ha : ∀ s, 0 ≤ s → ∀ e, 0 ≤ s * c e := fun s h e ↦ mul_nonneg h (hc e)
  have hpos : ∀ s, 0 ≤ s → ∀ D, 0 < Z D s := fun s h D ↦ spinSum_one_pos (ha s h)
  have h2 : g s₂ ≤ 0 := by
    refine sub_nonpos.2 (Real.log_le_log (hpos s₂ hs₂ _) ?_)
    classical
    refine sum_le_sum_of_subset_of_nonneg (fun σ _ ↦ by simp) fun σ _ _ ↦ ?_
    refine mul_nonneg zero_le_one (prod_nonneg fun e _ ↦ ?_)
    have := ha s₂ hs₂ e
    split_ifs <;> linarith
  have h3 : -g s₁ ≤ Λ := by
    have h4 := Real.log_le_log (hpos s₁ hs₁.le _) hΛ
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos s₁ hs₁.le _).ne', Real.log_exp] at h4
    change Real.log (Z ⊤ s₁) ≤ Λ + Real.log (Z (plus B) s₁) at h4
    rw [hg]
    dsimp only
    linarith
  linarith

/-! ### The cost of fixed spins -/

variable {t : E → ℝ}

/-- The weights with the couplings `a_e` and `t_e`. -/
theorem spinSum_top_eq (ha : ∀ e, a e * (1 - t e) = 2 * t e) (f : (V → ℤˣ) → ℝ) :
    (∏ e, (1 - t e)) * spinSum src dst a ⊤ f = ∑ σ, f σ * Ising.weight src dst t σ := by
  classical
  rw [spinSum, mul_sum]
  refine sum_congr (by ext; simp) fun σ _ ↦ ?_
  rw [Ising.weight_apply, mul_left_comm, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun e _ ↦ ?_)
  have h1 := ha e
  have hb : bond src dst e σ = if σ ∈ equalEnds src dst e then 1 else -1 := by
    rw [bond_apply, mem_equalEnds]
    split_ifs with h
    · rw [h, unit_sq]
    · rcases Int.units_eq_one_or (σ (src e)) with h2 | h2 <;>
        rcases Int.units_eq_one_or (σ (dst e)) with h3 | h3 <;> simp [h2, h3] at h ⊢
  rw [hb]
  split_ifs
  · linarith
  · ring

/-- The correlation of the ends of a link is at least its coupling. -/
theorem le_mean_bond (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (f : E) :
    t f ≤ mean src dst t (bond src dst f) := by
  classical
  rw [mean_eq, le_div_iff₀ (sum_weight_pos ht ht1)]
  set u : E → ℝ := Function.update t f 0 with hu
  have hu0 : ∀ e, 0 ≤ u e := fun e ↦ by
    by_cases h : e = f
    · rw [hu, h, Function.update_self]
    · rw [hu, Function.update_of_ne h]
      exact ht e
  have hw : ∀ σ, Ising.weight src dst t σ =
      (1 + t f * bond src dst f σ) * Ising.weight src dst u σ := fun σ ↦ by
    rw [weight_apply, weight_apply, ← mul_prod_erase univ _ (mem_univ f),
      ← mul_prod_erase univ (fun e ↦ 1 + u e * bond src dst e σ) (mem_univ f)]
    have h1 : u f = 0 := Function.update_self ..
    rw [h1, zero_mul, add_zero, one_mul]
    refine congrArg _ (prod_congr rfl fun e he ↦ ?_)
    rw [hu, Function.update_of_ne (mem_erase.1 he).1]
  have hsq : ∀ σ : V → ℤˣ, bond src dst f σ * bond src dst f σ = 1 := fun σ ↦ by
    rcases spin_eq (symmDiff {src f} {dst f}) σ with h | h <;> rw [bond, h] <;> norm_num
  have h1 : 0 ≤ ∑ σ, bond src dst f σ * Ising.weight src dst u σ :=
    sum_mul_coupledWeight_nonneg hu0 (isPositive_spin _)
  have h2 : ∑ σ, bond src dst f σ * Ising.weight src dst t σ =
      t f * ∑ σ, Ising.weight src dst t σ +
        (1 - t f ^ 2) * ∑ σ, bond src dst f σ * Ising.weight src dst u σ := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [hw]
    linear_combination (t f * Ising.weight src dst u σ) * hsq σ
  rw [h2]
  have h3 : 0 ≤ 1 - t f ^ 2 := by nlinarith [ht f, ht1 f]
  linarith [mul_nonneg h3 h1]

theorem prod_mean_le {ι : Type*} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (I : Finset ι)
    {g : ι → (V → ℤˣ) → ℝ} (hg : ∀ i ∈ I, IsPositive (g i)) {m : ι → ℝ} (hm0 : ∀ i ∈ I, 0 ≤ m i)
    (hm : ∀ i ∈ I, m i ≤ mean src dst t (g i)) :
    ∏ i ∈ I, m i ≤ mean src dst t fun σ ↦ ∏ i ∈ I, g i σ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mean_eq, one_mul]
    exact (div_self (sum_weight_pos ht ht1).ne').ge
  | insert i I hi ih =>
    simp only [prod_insert hi]
    have h1 := ih (fun j hj ↦ hg j (mem_insert_of_mem hj)) (fun j hj ↦ hm0 j (mem_insert_of_mem hj))
      fun j hj ↦ hm j (mem_insert_of_mem hj)
    have h2 := coupledMean_mul_coupledMean_le (S := fun e ↦ symmDiff {src e} {dst e}) ht ht1
      (hg i (mem_insert_self i I)) (IsPositive.prod I fun j hj ↦ hg j (mem_insert_of_mem hj))
    have h3 := hm i (mem_insert_self i I)
    refine (mul_le_mul h3 h1 (prod_nonneg fun j hj ↦ hm0 j (mem_insert_of_mem hj))
      ((hm0 i (mem_insert_self i I)).trans h3)).trans ?_
    exact h2

/-- **The cost of fixed spins.** -/
theorem spinSum_top_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (ha : ∀ e, a e * (1 - t e) = 2 * t e) {B R : Finset V} {F : Finset E}
    (hB : ∀ σ : V → ℤˣ, (∀ r ∈ R, σ r = 1) → (∀ f ∈ F, σ (src f) = σ (dst f)) → ∀ b ∈ B, σ b = 1) :
    spinSum src dst a ⊤ (fun _ ↦ 1) ≤ 2 ^ #R * (∏ f ∈ F, 2 / (1 + t f)) *
      spinSum src dst a (plus B) fun _ ↦ 1 := by
  classical
  have ht1' : ∀ e, t e ≤ 1 := fun e ↦ (ht1 e).le
  have hP : 0 < ∏ e, (1 - t e) := prod_pos fun e _ ↦ sub_pos.2 (ht1 e)
  have ha0 : ∀ e, 0 ≤ a e := fun e ↦ by
    have h1 := sub_pos.2 (ht1 e)
    have h2 := ha e
    by_contra! h
    nlinarith [ht e, mul_neg_of_neg_of_pos h h1]
  set g : V ⊕ E → (V → ℤˣ) → ℝ := Sum.elim (fun r σ ↦ 1 / 2 + 1 / 2 * spin {r} σ)
    fun f σ ↦ 1 / 2 + 1 / 2 * bond src dst f σ with hg
  set I : Finset (V ⊕ E) := R.disjSum F with hI
  have hgpos : ∀ i ∈ I, IsPositive (g i) := fun i _ ↦ by
    rcases i with r | f
    · exact (IsPositive.const (by norm_num)).add ((isPositive_spin _).smul (by norm_num))
    · exact (IsPositive.const (by norm_num)).add ((isPositive_spin _).smul (by norm_num))
  have hZ := sum_weight_pos (src := src) (dst := dst) ht ht1'
  have hmean : ∀ f : (V → ℤˣ) → ℝ, mean src dst t (fun σ ↦ 1 / 2 + 1 / 2 * f σ) =
      1 / 2 + 1 / 2 * mean src dst t f := fun f ↦ by
    rw [mean_eq, mean_eq]
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [add_div, mul_div_assoc, mul_div_assoc, div_self hZ.ne', mul_one]
  set m : V ⊕ E → ℝ := Sum.elim (fun _ ↦ 1 / 2) fun f ↦ (1 + t f) / 2 with hm
  have hm0 : ∀ i, 0 < m i := by
    rintro (r | f)
    · exact one_half_pos
    · have := ht f
      change 0 < (1 + t f) / 2
      positivity
  have h1 := prod_mean_le (src := src) (dst := dst) ht ht1' I hgpos (fun i _ ↦ (hm0 i).le)
    fun i _ ↦ by
      rcases i with r | f
      · change 1 / 2 ≤ mean src dst t fun σ ↦ 1 / 2 + 1 / 2 * spin {r} σ
        rw [hmean]
        have h2 := mean_nonneg (src := src) (dst := dst) ht ht1' (isPositive_spin {r})
        linarith
      · change (1 + t f) / 2 ≤ mean src dst t fun σ ↦ 1 / 2 + 1 / 2 * bond src dst f σ
        rw [hmean]
        linarith [le_mean_bond (src := src) (dst := dst) ht ht1' f]
  rw [mean_eq, le_div_iff₀ hZ] at h1
  -- the product vanishes unless the spins on `B` are fixed
  have hval : ∀ σ : V → ℤˣ, (∏ i ∈ I, g i σ) ≤ if σ ∈ plus B then 1 else 0 := fun σ ↦ by
    have h01 : ∀ i, 0 ≤ g i σ ∧ g i σ ≤ 1 := by
      rintro (r | f)
      · change 0 ≤ 1 / 2 + 1 / 2 * spin {r} σ ∧ 1 / 2 + 1 / 2 * spin {r} σ ≤ 1
        rcases spin_eq {r} σ with h | h <;> rw [h] <;> norm_num
      · change 0 ≤ 1 / 2 + 1 / 2 * bond src dst f σ ∧ 1 / 2 + 1 / 2 * bond src dst f σ ≤ 1
        rw [bond]
        rcases spin_eq (symmDiff {src f} {dst f}) σ with h | h <;> rw [h] <;> norm_num
    split_ifs with h
    · exact prod_le_one₀ (fun i _ ↦ (h01 i).1) fun i _ ↦ (h01 i).2
    · refine le_of_eq ?_
      by_contra h2
      have h3 : ∀ i ∈ I, g i σ ≠ 0 := fun i hi h4 ↦ h2 (prod_eq_zero hi h4)
      refine h (hB σ (fun r hr ↦ ?_) fun f hf ↦ ?_)
      · refine (Int.units_eq_one_or _).resolve_right fun h4 ↦
          h3 (.inl r) (inl_mem_disjSum.2 hr) ?_
        change 1 / 2 + 1 / 2 * spin {r} σ = 0
        rw [spin, prod_singleton, h4]
        norm_num
      · by_contra h4
        refine h3 (.inr f) (inr_mem_disjSum.2 hf) ?_
        change 1 / 2 + 1 / 2 * bond src dst f σ = 0
        rw [bond_apply]
        rcases Int.units_eq_one_or (σ (src f)) with h5 | h5 <;>
          rcases Int.units_eq_one_or (σ (dst f)) with h6 | h6 <;> rw [h5, h6] at h4 ⊢ <;>
            first | exact absurd rfl h4 | norm_num
  have hw0 := weight_nonneg (src := src) (dst := dst) ht ht1'
  have h2 : ∑ σ, (∏ i ∈ I, g i σ) * Ising.weight src dst t σ ≤
      (∏ e, (1 - t e)) * spinSum src dst a (plus B) fun _ ↦ 1 := by
    have h3 : spinSum src dst a (plus B) (fun _ ↦ 1) =
        spinSum src dst a ⊤ fun σ ↦ if σ ∈ plus B then 1 else 0 := by
      rw [spinSum, spinSum, sum_filter, sum_filter]
      refine sum_congr rfl fun σ _ ↦ ?_
      by_cases h : σ ∈ plus B <;> simp [h]
    rw [h3, spinSum_top_eq ha]
    exact sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right (hval σ) (hw0 σ)
  have h3 := h1.trans h2
  have h4 : ∑ σ, Ising.weight src dst t σ =
      (∏ e, (1 - t e)) * spinSum src dst a ⊤ fun _ ↦ 1 := by
    rw [spinSum_top_eq ha]
    simp
  have h5 : (∏ i ∈ I, m i) * (2 ^ #R * ∏ f ∈ F, 2 / (1 + t f)) = 1 := by
    rw [hI, prod_disjSum]
    change (∏ _r ∈ R, (1 / 2 : ℝ)) * (∏ f ∈ F, (1 + t f) / 2) * _ = 1
    have h6 : (∏ f ∈ F, (1 + t f) / 2) * ∏ f ∈ F, 2 / (1 + t f) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun f _ ↦ ?_
      have := ht f
      field_simp
    have h7 : (∏ _r ∈ R, (1 / 2 : ℝ)) * 2 ^ #R = 1 := by
      rw [prod_const, ← mul_pow]
      norm_num
    calc _ = ((∏ _r ∈ R, (1 / 2 : ℝ)) * 2 ^ #R) *
          ((∏ f ∈ F, (1 + t f) / 2) * ∏ f ∈ F, 2 / (1 + t f)) := by ring
      _ = 1 := by rw [h6, h7, one_mul]
  have hpos : 0 ≤ 2 ^ #R * ∏ f ∈ F, 2 / (1 + t f) := mul_nonneg (by positivity)
    (prod_nonneg fun f _ ↦ div_nonneg zero_le_two (by linarith [ht f]))
  rw [h4, mul_left_comm] at h3
  have h6 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h3 hP) hpos
  calc _ = ((∏ i ∈ I, m i) * (2 ^ #R * ∏ f ∈ F, 2 / (1 + t f))) *
        spinSum src dst a ⊤ (fun _ ↦ 1) := by rw [h5, one_mul]
    _ = 2 ^ #R * (∏ f ∈ F, 2 / (1 + t f)) *
        ((∏ i ∈ I, m i) * spinSum src dst a ⊤ fun _ ↦ 1) := by ring
    _ ≤ _ := h6

end LGT.Ising

end
