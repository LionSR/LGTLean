/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A differential inequality for a family of sequences, uniformly in the family

Let `θ m n t`, `n = 0, 1, …`, be numbers in `[0, 1]` that decrease with `n` and depend on a
parameter `t ∈ [t₀, t₁]`, with `θ m 0 = 1` and

`∂_t θ m n ≥ c (n / Σ_{k<n} θ m k) θ m n` for `n ≥ 1`,

with a number `c > 0` that does not depend on `m`.

`LGT.UniformSharpness.eventually_ge`: **if at `t₀` for every `n ≥ 1`, for all large `m`,
`θ m n t₀ ≥ C / n^p`, then at `t₁` for every `n` and `ε > 0`, for all large `m`,
`θ m n t₁ ≥ c (t₁ - t₀) - ε`.** How large `m` has to be may depend on `n`.
`LGT.UniformSharpness.exists_forall_ge` is the same for one sequence, of which only the first `N`
numbers are used, `N` a function of the constants.

For one sequence in place of a family this is the second part of Lemma `lem:technical` of
H. Duminil-Copin, A. Raoufi, V. Tassion, arXiv:1705.03104v2, lines 608–651, where the hypothesis is
that the sequence does not decay fast. Here a polynomial lower bound at `t₀` is assumed, and all
bounds are for a finite `n`. So the lemma can be used for models with small time steps, where the
limit of small steps is taken before that of large boxes.

*Proof.* Let `t₀ < t₂ < t₁`. If `S = Σ_{k<n} θ m k t₂` were much smaller than `n / log n`, the
inequality on `[t₀, t₂]` would make `θ m n t₀` smaller than every power of `n`. On `[t₂, t₁]` the
derivative of `Σ_{i ≤ n} θ m i / i` is therefore at least about `c log n`, and this sum is at most
`O(1) + θ m n₀ log n` for every fixed `n₀`.

This file mentions no gauge theory and no clusters; it belongs in QICLean or Mathlib.
-/

open Finset Filter Set

noncomputable section

namespace LGT.UniformSharpness

/-- A function whose derivative is at least `κ` times the function grows at least exponentially. -/
theorem mul_exp_le {f : ℝ → ℝ} {t₀ t₂ κ : ℝ} (h : t₀ ≤ t₂)
    (hd : ∀ t ∈ Icc t₀ t₂, ∃ f', HasDerivAt f f' t ∧ κ * f t ≤ f') :
    f t₀ * Real.exp (κ * (t₂ - t₀)) ≤ f t₂ := by
  choose! f' hf' using hd
  have h1 : ∀ t ∈ Icc t₀ t₂, HasDerivAt (fun t ↦ f t * Real.exp (-(κ * t)))
      ((f' t - κ * f t) * Real.exp (-(κ * t))) t := fun t ht ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(κ * t))) (Real.exp (-(κ * t)) * -κ) t := by
      have h3 := ((hasDerivAt_id t).const_mul κ).neg.exp
      simpa using h3
    exact ((hf' t ht).1.mul h2).congr_deriv (by ring)
  have h2 : MonotoneOn (fun t ↦ f t * Real.exp (-(κ * t))) (Icc t₀ t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(h1 t (interior_subset ht)).deriv]
    exact mul_nonneg (sub_nonneg.2 (hf' t (interior_subset ht)).2) (Real.exp_pos _).le
  have h3 := h2 (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  beta_reduce at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (κ * t₂)).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one] at h4
  rwa [show κ * (t₂ - t₀) = -(κ * t₀) + κ * t₂ by ring]

/-- `Σ_{1 ≤ i ≤ n} f i / (f 0 + … + f (i - 1)) ≥ log (f 0 + … + f n)`, if `f 0 = 1`. -/
theorem log_sum_le (n : ℕ) {f : ℕ → ℝ} (h0 : ∀ i ≤ n, 0 ≤ f i) (h1 : f 0 = 1) :
    Real.log (∑ k ∈ range (n + 1), f k) ≤
      ∑ i ∈ range n, f (i + 1) / ∑ k ∈ range (i + 1), f k := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    have ih := ih fun i hi ↦ h0 i (hi.trans n.le_succ)
    have hn := h0 (n + 1) le_rfl
    have h2 : 0 < ∑ k ∈ range (n + 1), f k :=
      sum_pos' (fun k hk ↦ h0 k (mem_range.1 hk).le)
        ⟨0, mem_range.2 n.succ_pos, by rw [h1]; exact one_pos⟩
    rw [sum_range_succ (fun i ↦ f (i + 1) / ∑ k ∈ range (i + 1), f k), sum_range_succ f (n + 1)]
    set s := ∑ k ∈ range (n + 1), f k
    have h3 : Real.log (s + f (n + 1)) = Real.log s + Real.log (1 + f (n + 1) / s) := by
      rw [← Real.log_mul h2.ne' (by have := div_nonneg hn h2.le; linarith)]
      congr 1
      field_simp
    have h4 := Real.log_le_sub_one_of_pos
      (show 0 < 1 + f (n + 1) / s by have := div_nonneg hn h2.le; linarith)
    linarith

variable {f : ℕ → ℝ → ℝ} {t₀ t₁ t₂ c : ℝ}

/-- **One sequence and one `n`.** -/
theorem mul_log_le (h02 : t₀ < t₂) (h21 : t₂ ≤ t₁) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (h0 : ∀ k ≤ n, ∀ t ∈ Icc t₀ t₁, 0 ≤ f k t)
    (h1 : ∀ k ≤ n, ∀ t ∈ Icc t₀ t₁, f k t ≤ 1) (hf0 : ∀ t ∈ Icc t₀ t₁, f 0 t = 1)
    (hanti : ∀ t ∈ Icc t₀ t₁, ∀ k k', k ≤ k' → k' ≤ n → f k' t ≤ f k t)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t ∈ Icc t₀ t₁, ∃ f', HasDerivAt (f i) f' t ∧
      c * (i / ∑ k ∈ range i, f k t) * f i t ≤ f') {B : ℝ} (hB : 0 < B)
    (hfn : Real.exp (-B) ≤ f n t₀) {n₀ : ℕ} (hn₀ : n₀ ≤ n) :
    c * (t₁ - t₂) * Real.log (c * (t₂ - t₀) * n / B) ≤
      (1 + Real.log n₀) + f n₀ t₁ * (1 + Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, h02.le.trans h21⟩
  have m1 : t₁ ∈ Icc t₀ t₁ := ⟨h02.le.trans h21, le_rfl⟩
  have m2 : t₂ ∈ Icc t₀ t₁ := ⟨h02.le, h21⟩
  have hspos : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t ∈ Icc t₀ t₁, 0 < ∑ k ∈ range i, f k t :=
    fun i hn hin t ht ↦ sum_pos' (fun k hk ↦ h0 k ((mem_range.1 hk).le.trans hin) t ht)
      ⟨0, mem_range.2 hn, by rw [hf0 t ht]; exact one_pos⟩
  -- the functions increase
  have hmono : ∀ i ≤ n, MonotoneOn (f i) (Icc t₀ t₁) := fun i hin ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact fun s hs t ht _ ↦ by rw [hf0 s hs, hf0 t ht]
    · choose! f' hf' using hd i hi hin
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hf' t ht).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf' t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' := interior_subset ht
      rw [(hf' t ht').1.deriv]
      exact (mul_nonneg (mul_nonneg hc.le (div_nonneg (Nat.cast_nonneg i)
        (hspos i hi hin t ht').le)) (h0 i hin t ht')).trans (hf' t ht').2
  -- the sum at `t₂` is large
  set S := ∑ k ∈ range n, f k t₂ with hS
  have hS0 : 0 < S := hspos n hn le_rfl t₂ m2
  have h3 := mul_exp_le (f := f n) (κ := c * (n / S)) h02.le fun t ht ↦ by
    have ht' : t ∈ Icc t₀ t₁ := ⟨ht.1, ht.2.trans h21⟩
    obtain ⟨f', hf', h3⟩ := hd n hn le_rfl t ht'
    refine ⟨f', hf', le_trans ?_ h3⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (h0 n le_rfl t ht')
    exact div_le_div_of_nonneg_left hn0.le (hspos n hn le_rfl t ht')
      (sum_le_sum fun k hk ↦ hmono k (mem_range.1 hk).le ht' m2 ht.2)
  have h4 : c * (t₂ - t₀) * n / B ≤ S := by
    have h5 := ((mul_le_mul_of_nonneg_right hfn (Real.exp_pos _).le).trans h3).trans
      (h1 n le_rfl t₂ m2)
    rw [← Real.exp_add, Real.exp_le_one_iff] at h5
    rw [div_le_iff₀ hB]
    have h6 : c * (n / S) * (t₂ - t₀) ≤ B := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hS0.le
    have h8 : c * (n / S) * (t₂ - t₀) * S = c * (t₂ - t₀) * n := by field_simp
    linarith
  have hlog : Real.log (c * (t₂ - t₀) * n / B) ≤ Real.log S :=
    Real.log_le_log (by have := sub_pos.2 h02; positivity) h4
  -- the weighted sum
  set T : ℝ → ℝ := fun t ↦ ∑ i ∈ range n, f (i + 1) t / (i + 1) with hT
  have h5 : c * Real.log S * (t₁ - t₂) ≤ T t₁ - T t₂ := by
    have hder : ∀ t ∈ Icc t₂ t₁, ∃ T', HasDerivAt T T' t ∧ c * Real.log S ≤ T' := fun t ht ↦ by
      have ht' : t ∈ Icc t₀ t₁ := ⟨h02.le.trans ht.1, ht.2⟩
      choose! f' hf' using fun (i : ℕ) (hi : i < n) ↦ hd (i + 1) (Nat.le_add_left 1 i) hi t ht'
      refine ⟨_, HasDerivAt.fun_sum fun i hi ↦
        (hf' i (mem_range.1 hi)).1.div_const ((i : ℝ) + 1), ?_⟩
      have h6 := log_sum_le n (f := fun i ↦ f i t) (fun i hi ↦ h0 i hi t ht') (hf0 t ht')
      have h7 : Real.log S ≤ Real.log (∑ k ∈ range (n + 1), f k t) := by
        refine Real.log_le_log hS0 ((sum_le_sum fun k hk ↦
          hmono k (mem_range.1 hk).le m2 ht' ht.1).trans ?_)
        rw [sum_range_succ]
        linarith [h0 n le_rfl t ht']
      refine (mul_le_mul_of_nonneg_left (h7.trans h6) hc.le).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i hin ↦ ?_
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hi]
      refine (le_of_eq ?_).trans (hf' i (mem_range.1 hin)).2
      push_cast
      ring
    choose! T' hT' using hder
    have h6 : MonotoneOn (fun t ↦ T t - c * Real.log S * t) (Icc t₂ t₁) := by
      have h7 : ∀ t ∈ Icc t₂ t₁, HasDerivAt (fun t ↦ T t - c * Real.log S * t)
          (T' t - c * Real.log S) t := fun t ht ↦ by
        have h8 := (hT' t ht).1.sub ((hasDerivAt_id t).const_mul (c * Real.log S))
        rwa [mul_one] at h8
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (h7 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (h7 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [(h7 t (interior_subset ht)).deriv]
      exact sub_nonneg.2 (hT' t (interior_subset ht)).2
    have h7 := h6 (left_mem_Icc.2 h21) (right_mem_Icc.2 h21) h21
    beta_reduce at h7
    linarith
  -- from above
  have hharm : ∀ n : ℕ, ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := fun n ↦ by
    have h6 := harmonic_le_one_add_log n
    rw [harmonic] at h6
    push_cast at h6
    exact h6
  have h6 : T t₁ ≤ (1 + Real.log n₀) + f n₀ t₁ * (1 + Real.log n) := by
    have h7 : ∀ i ∈ range n, f (i + 1) t₁ / (i + 1) ≤
        (if i < n₀ then ((i : ℝ) + 1)⁻¹ else 0) + f n₀ t₁ * ((i : ℝ) + 1)⁻¹ := fun i hin ↦ by
      have hin := mem_range.1 hin
      have hi : (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := by positivity
      rw [div_eq_mul_inv]
      split_ifs with h8
      · have := mul_le_mul_of_nonneg_right (h1 (i + 1) hin t₁ m1) hi.le
        have := mul_nonneg (h0 n₀ hn₀ t₁ m1) hi.le
        linarith
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_right (hanti t₁ m1 _ _ (by omega : n₀ ≤ i + 1) hin) hi.le
    refine (sum_le_sum h7).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hharm n) (h0 n₀ hn₀ t₁ m1))
    refine le_trans ?_ (hharm n₀)
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_range.2 (mem_filter.1 hi).2)
      fun i _ _ ↦ by positivity
  have h7 : 0 ≤ T t₂ := sum_nonneg fun i hi ↦
    div_nonneg (h0 _ (mem_range.1 hi) t₂ m2) (by positivity)
  have h8 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le (sub_nonneg.2 h21))
  linarith

/-- **The lower bound with one number `N`.** For given `c`, `C`, `p`, `n₀` and `ε` there is `N` such
that the inequality for `n ≤ N` and the lower bound `C / N^p` for `f N t₀` are enough for the lower
bound `c (t₁ - t₀) - ε` for `f n₀ t₁`. -/
theorem exists_forall_ge {C : ℝ} (h01 : t₀ < t₁) (hc : 0 < c) (hC : 0 < C) (p n₀ : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ n₀ ≤ N ∧ ∀ f : ℕ → ℝ → ℝ,
      (∀ k ≤ N, ∀ t ∈ Icc t₀ t₁, 0 ≤ f k t) → (∀ k ≤ N, ∀ t ∈ Icc t₀ t₁, f k t ≤ 1) →
      (∀ t ∈ Icc t₀ t₁, f 0 t = 1) →
      (∀ t ∈ Icc t₀ t₁, ∀ k k', k ≤ k' → k' ≤ N → f k' t ≤ f k t) →
      (∀ i : ℕ, 1 ≤ i → i ≤ N → ∀ t ∈ Icc t₀ t₁, ∃ f', HasDerivAt (f i) f' t ∧
        c * (i / ∑ k ∈ range i, f k t) * f i t ≤ f') →
      C / (N : ℝ) ^ p ≤ f N t₀ → c * (t₁ - t₀) - ε ≤ f n₀ t₁ := by
  -- the point between
  obtain ⟨t₂, h02, h21, hδ⟩ : ∃ t₂, t₀ < t₂ ∧ t₂ ≤ t₁ ∧ c * (t₂ - t₀) ≤ ε / 2 := by
    refine ⟨min t₁ (t₀ + ε / (2 * c)), lt_min h01 (by linarith [div_pos hε (mul_pos two_pos hc)]),
      min_le_left _ _, ?_⟩
    have h2 := min_le_right t₁ (t₀ + ε / (2 * c))
    have h3 : c * (ε / (2 * c)) = ε / 2 := by field_simp
    calc _ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = _ := h3
  set B : ℝ := p + 1 + |Real.log C| with hB
  have hB0 : 0 < B := by positivity
  set a := Real.log (c * (t₂ - t₀) / B) with ha
  have hcd : 0 < c * (t₂ - t₀) / B := div_pos (mul_pos hc (sub_pos.2 h02)) hB0
  -- a large `n`
  have hlim : Tendsto (fun x : ℝ ↦ (c * (t₁ - t₂) * (x + a - Real.log (1 + x)) -
      (1 + Real.log n₀)) / (1 + x)) atTop (nhds (c * (t₁ - t₂))) := by
    have h2 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have h3 : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / (1 + x)) atTop (nhds 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h2
    have h4 : Tendsto (fun x : ℝ ↦ (c * (t₁ - t₂) * (a - 1) - (1 + Real.log n₀)) / (1 + x)) atTop
        (nhds 0) := h2.const_div_atTop _
    have h5 := ((h3.const_mul (c * (t₁ - t₂))).const_sub (c * (t₁ - t₂))).add h4
    rw [mul_zero, sub_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have : (1 : ℝ) + x ≠ 0 := by positivity
    field_simp
    ring
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨hn, hn1⟩, hnn⟩ := ((((hlim.comp hlogn).eventually_const_le
    (show c * (t₁ - t₂) - ε / 2 < c * (t₁ - t₂) by linarith)).and (eventually_ge_atTop 1)).and
      (eventually_ge_atTop n₀)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  refine ⟨n, hn1, hnn, fun f h0 h1 hf0 hanti hd hm ↦ ?_⟩
  -- the bound at `t₀`
  have h2 : Real.exp (-(B * (1 + Real.log n))) ≤ f n t₀ := by
    refine le_trans ?_ hm
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
      Real.log_div hC.ne' (by positivity), Real.log_pow]
    have h3 := neg_abs_le (Real.log C)
    have h4 := mul_nonneg (abs_nonneg (Real.log C)) hx
    have h5 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [hB]
    nlinarith
  have h3 := mul_log_le h02 h21 hc hn1 h0 h1 hf0 hanti hd
    (mul_pos hB0 (by linarith : 0 < 1 + Real.log n)) h2 hnn
  have h4 : Real.log (c * (t₂ - t₀) * n / (B * (1 + Real.log n))) =
      Real.log n + a - Real.log (1 + Real.log n) := by
    rw [show c * (t₂ - t₀) * n / (B * (1 + Real.log n)) =
      c * (t₂ - t₀) / B * n / (1 + Real.log n) by field_simp,
      Real.log_div (mul_pos hcd hn0).ne' (by linarith), Real.log_mul hcd.ne' hn0.ne', ha]
    ring
  rw [h4] at h3
  simp only [Function.comp_apply] at hn
  rw [le_div_iff₀ (by linarith)] at hn
  have h5 : (c * (t₁ - t₂) - ε / 2) * (1 + Real.log n) ≤ f n₀ t₁ * (1 + Real.log n) := by linarith
  have h6 := le_of_mul_le_mul_right h5 (by linarith)
  linarith

/-- **The lower bound, uniformly in a family.** See the module docstring. -/
theorem eventually_ge {ι : Type*} {l : Filter ι} {θ : ι → ℕ → ℝ → ℝ} {C : ℝ} (h01 : t₀ < t₁)
    (hc : 0 < c) (hC : 0 < C) (p : ℕ) (h0 : ∀ m n, ∀ t ∈ Icc t₀ t₁, 0 ≤ θ m n t)
    (h1 : ∀ m n, ∀ t ∈ Icc t₀ t₁, θ m n t ≤ 1) (hθ0 : ∀ m, ∀ t ∈ Icc t₀ t₁, θ m 0 t = 1)
    (hanti : ∀ m, ∀ t ∈ Icc t₀ t₁, Antitone fun n ↦ θ m n t)
    (hd : ∀ m, ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc t₀ t₁, ∃ θ', HasDerivAt (θ m n) θ' t ∧
      c * (n / ∑ k ∈ range n, θ m k t) * θ m n t ≤ θ')
    (hfail : ∀ n : ℕ, 1 ≤ n → ∀ᶠ m in l, C / (n : ℝ) ^ p ≤ θ m n t₀) (n₀ : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in l, c * (t₁ - t₀) - ε ≤ θ m n₀ t₁ := by
  obtain ⟨N, hN, -, H⟩ := exists_forall_ge h01 hc hC p n₀ hε
  filter_upwards [hfail N hN] with m hm
  exact H (θ m) (fun k _ ↦ h0 m k) (fun k _ ↦ h1 m k) (hθ0 m)
    (fun t ht k k' hk _ ↦ hanti m t ht hk) (fun i hi _ ↦ hd m i hi) hm

end LGT.UniformSharpness

end
