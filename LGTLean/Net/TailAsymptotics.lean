/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# How the cutoff has to grow with the number of sites

The bounds of `LGTLean/Net/SimultaneousCutoff.lean` contain `N θ_n²`, with the number `N` of sites
and the bound `θ_n = ∏_{j = m}^{n} χ / d_j` on the tail of one site. If the energy grows at least
linearly, `d_j ≥ a (j + 1)`, then `θ_n ≤ K A^n / n!` (`ManyBody.prod_div_le_pow_div_factorial`), and
`N θ_n²` is small as soon as `n ≥ log N / log log N` and `N` is large
(`ManyBody.eventually_mul_sq_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology Real

noncomputable section

namespace ManyBody

/-- Tails with an energy that grows at least linearly decay like `A^n / n!`. -/
theorem prod_div_le_pow_div_factorial {χ a : ℝ} (hχ : 0 ≤ χ) (ha : 0 < a) {d : ℕ → ℝ} {m : ℕ}
    (hd : ∀ j ≥ m, a * (j + 1) ≤ d j) (n : ℕ) :
    ∏ j ∈ Finset.Ico m (n + 1), χ / d j ≤
      (m.factorial * max (χ / a) 1) * max (χ / a) 1 ^ n / n.factorial := by
  set A := max (χ / a) 1
  have hA : 1 ≤ A := le_max_right _ _
  have h1 : ∏ j ∈ Finset.Ico m (n + 1), χ / d j ≤ ∏ j ∈ Finset.Ico m (n + 1), A / (j + 1) := by
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) fun j hj ↦ ?_
    all_goals
      have h2 := hd j (Finset.mem_Ico.1 hj).1
      have h3 : 0 < a * ((j : ℝ) + 1) := by positivity
    · exact div_nonneg hχ (h3.le.trans h2)
    · refine (div_le_div_of_nonneg_left hχ h3 h2).trans ?_
      rw [← div_div]
      gcongr
      exact le_max_left _ _
  refine h1.trans ?_
  clear h1
  have h2 : (∏ j ∈ Finset.Ico m (n + 1), A / ((j : ℝ) + 1)) * n.factorial ≤ m.factorial * A * A ^ n
      := by
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [Finset.Ico_eq_empty (by omega)]
        have : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
        simp only [Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
        nlinarith
    | succ n ih =>
      have h0 : (0 : ℝ) ≤ m.factorial * A * A ^ n := by positivity
      by_cases hm : m ≤ n + 1
      · have h3 := ih
        rw [Finset.prod_Ico_succ_top hm, Nat.factorial_succ]
        push_cast
        have h4 : (∏ j ∈ Finset.Ico m (n + 1), A / ((j : ℝ) + 1)) * (A / ((n : ℝ) + 1 + 1)) *
            (((n : ℝ) + 1) * n.factorial) =
            (∏ j ∈ Finset.Ico m (n + 1), A / ((j : ℝ) + 1)) * n.factorial *
              (A * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1))) := by ring
        have h5 : A * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) ≤ A :=
          mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
        rw [h4, pow_succ]
        exact (mul_le_mul h3 h5 (by positivity) h0).trans (le_of_eq (by ring))
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, one_mul]
        have h3 : ((n + 1).factorial : ℝ) ≤ m.factorial := by
          exact_mod_cast Nat.factorial_le (by omega)
        have h4 : 1 ≤ A * A ^ (n + 1) := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hA)
        have h5 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
        nlinarith
  rwa [le_div_iff₀ (by positivity)]

/-- `n log n ≥ (2/3) log N` for `n ≥ log N / log log N` and large `N`. -/
theorem eventually_log_le_mul_log : ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, log N / log (log N) ≤ n →
    log N ≤ 3 / 2 * (n * log n) := by
  have h1 : ∀ᶠ x : ℝ in atTop, log x ≤ x / 3 := by
    have := (isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 3 by norm_num))
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [norm_of_nonneg (log_nonneg hx1), id, norm_of_nonneg (by linarith)] at hx
    linarith
  have h2 := (tendsto_log_atTop.comp tendsto_log_atTop).eventually h1
  filter_upwards [h2, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with N h3 h4 h5 n hn
  simp only [Function.comp_apply] at h3 h4
  set l := log N
  set x := log l
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < l := by linarith
  have h6 : 0 < l / x := by positivity
  have hn0 : (0 : ℝ) < n := h6.trans_le hn
  have h7 : x - log x ≤ log n := by
    rw [← log_div hl0.ne' hx0.ne']
    exact log_le_log h6 hn
  have h8 : l / x * (2 / 3 * x) ≤ n * log n :=
    mul_le_mul hn (by linarith) (by positivity) hn0.le
  have h9 : l / x * (2 / 3 * x) = 2 / 3 * l := by field_simp
  linarith

/-- **A cutoff `n ≥ log N / log log N` suffices for `N` sites**: if `0 ≤ θ_n ≤ K A^n / n!`, then for
every `ε > 0` and all sufficiently large `N` one has `N θ_n² ≤ ε` for every such `n`. -/
theorem eventually_mul_sq_le {θ : ℕ → ℝ} {K A : ℝ} (hA : 0 < A) (hθ0 : ∀ n, 0 ≤ θ n)
    (hθ : ∀ n, θ n ≤ K * A ^ n / n.factorial) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, log N / log (log N) ≤ n → N * θ n ^ 2 ≤ ε := by
  have hK : 0 ≤ K := by simpa using (hθ0 0).trans (hθ 0)
  -- the bound as a function of `n`
  have hlim : Tendsto (fun x : ℝ ↦ x * (1 / 2 * log x - 2 * (log A + 1))) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
      (tendsto_log_atTop.const_mul_atTop (by norm_num)))
  have h1 : ∀ᶠ x : ℝ in atTop,
      K ^ 2 * exp (-(x * (1 / 2 * log x - 2 * (log A + 1)))) ≤ ε := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp hlim).const_mul (K ^ 2)
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h1
  have h2 : ∀ᶠ N : ℝ in atTop, max x₀ 1 ≤ log N / log (log N) := by
    have h3 : Tendsto (fun x : ℝ ↦ x / log x) atTop atTop := by
      have := (isLittleO_log_id_atTop).tendsto_div_nhds_zero
      have h4 := Tendsto.inv_tendsto_nhdsGT_zero (f := fun x : ℝ ↦ log x / id x)
        (tendsto_nhdsWithin_iff.2 ⟨this, by
          filter_upwards [eventually_gt_atTop 1] with x hx
          exact div_pos (log_pos hx) (by change 0 < x; linarith)⟩)
      exact h4.congr fun x ↦ by simp
    exact (h3.comp tendsto_log_atTop).eventually_ge_atTop _
  filter_upwards [eventually_log_le_mul_log, h2, eventually_gt_atTop 0] with N h3 h4 hN n hn
  have hnx := h4.trans hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnx
  have hn0 : (0 : ℝ) < n := by linarith
  have h5 := hx₀ n ((le_max_left _ _).trans hnx)
  refine le_trans ?_ h5
  -- `n! ≥ (n / e)^n`
  have h6 : exp (n * log n - n) ≤ n.factorial := by
    have h7 := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
    rw [div_le_iff₀ (by positivity)] at h7
    rw [exp_sub, div_le_iff₀ (exp_pos _), mul_comm (n : ℝ), ← rpow_def_of_pos hn0, rpow_natCast,
      mul_comm]
    exact h7
  have h7 : θ n ≤ K * exp (n * log A - (n * log n - n)) := by
    refine (hθ n).trans ?_
    rw [exp_sub, mul_div_assoc, mul_comm (n : ℝ), ← rpow_def_of_pos hA, rpow_natCast]
    gcongr
  have h8 : N = exp (log N) := (exp_log hN).symm
  calc N * θ n ^ 2 ≤ exp (3 / 2 * (n * log n)) * (K * exp (n * log A - (n * log n - n))) ^ 2 := by
        have h9 := hθ0 n
        gcongr
        conv_lhs => rw [h8]
        exact exp_le_exp.2 (h3 n hn)
    _ = _ := by
      rw [mul_pow, ← exp_natCast_mul, mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring

/-- **The error of a simultaneous cutoff, uniformly in the system.** Let the energy of the tails be
`E₀ + d j` with `d` growing at least linearly, and let `x = μ - E₀ ∈ [0, Δ]` be the excitation
energy. For every `ε > 0` there is an `m` such that for all sufficiently large numbers `N` of sites
and all cutoffs `n ≥ log N / log log N`, with `θ_n = ∏_{m ≤ j < n} χ / (d_j - x)`, the weight
`N θ_{n+1}²` outside the cutoff and the error
`N (x θ_{n+1}² + 2 χ θ_n θ_{n+1}) / (1 - N θ_{n+1}²)` of the eigenvalue are at most `ε`. -/
theorem exists_eventually_cutoffError_le {χ Δ a : ℝ} (hχ : 0 ≤ χ) (hΔ : 0 ≤ Δ) (ha : 0 < a)
    {d : ℕ → ℝ} (hd : ∀ᶠ j : ℕ in atTop, a * (j + 1) + Δ ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (∀ j ≥ m, Δ < d j) ∧ ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, log N / log (log N) ≤ n →
      ∀ x, 0 ≤ x → x ≤ Δ →
        let θ := fun n : ℕ ↦ ∏ j ∈ Finset.Ico m n, χ / (d j - x)
        N * θ (n + 1) ^ 2 < 1 ∧ N * θ (n + 1) ^ 2 ≤ ε ∧
          N * (x * θ (n + 1) ^ 2 + 2 * χ * θ n * θ (n + 1)) / (1 - N * θ (n + 1) ^ 2) ≤ ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hd
  have hdpos : ∀ j ≥ m, 0 < d j - Δ := fun j hj ↦ by
    have h1 := hm j hj
    have h2 : 0 < a * ((j : ℝ) + 1) := by positivity
    linarith
  refine ⟨m, fun j hj ↦ sub_pos.1 (hdpos j hj), ?_⟩
  -- the bounds with the largest excitation energy
  set A := max (χ / a) 1
  have hA : 1 ≤ A := le_max_right _ _
  set K : ℝ := m.factorial * A
  have hK : 0 < K := by positivity
  set τ : ℕ → ℝ := fun n ↦ K * (2 * A) ^ n / n.factorial with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n ↦ by positivity
  have hθ : ∀ n x, 0 ≤ x → x ≤ Δ → 0 ≤ ∏ j ∈ Finset.Ico m n, χ / (d j - x) ∧
      ∏ j ∈ Finset.Ico m n, χ / (d j - x) ≤ ∏ j ∈ Finset.Ico m n, χ / (d j - Δ) := by
    intro n x _ hx
    have h1 : ∀ j ∈ Finset.Ico m n, 0 ≤ χ / (d j - x) := fun j hj ↦
      div_nonneg hχ ((hdpos j (Finset.mem_Ico.1 hj).1).le.trans (by linarith))
    refine ⟨Finset.prod_nonneg h1, Finset.prod_le_prod₀ h1 fun j hj ↦ ?_⟩
    exact div_le_div_of_nonneg_left hχ (hdpos j (Finset.mem_Ico.1 hj).1) (by linarith)
  have hstep : ∀ n, ∏ j ∈ Finset.Ico m (n + 1), χ / (d j - Δ) ≤ K * A ^ n / n.factorial :=
    fun n ↦ prod_div_le_pow_div_factorial hχ ha (fun j hj ↦ by linarith [hm j hj]) n
  have h1 : ∀ n, ∏ j ∈ Finset.Ico m (n + 1), χ / (d j - Δ) ≤ τ n := fun n ↦ by
    refine (hstep n).trans ?_
    simp only [hτ]
    gcongr
    linarith
  have h2 : ∀ n, ∏ j ∈ Finset.Ico m n, χ / (d j - Δ) ≤ τ n := fun n ↦ by
    cases n with
    | zero =>
      simp only [hτ, Finset.Ico_eq_empty (Nat.not_lt_zero m), Finset.prod_empty, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast m.factorial_pos) hA
    | succ n =>
      refine (hstep n).trans ?_
      simp only [hτ]
      rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
      have h3 : ((n : ℝ) + 1) ≤ 2 ^ (n + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h4 : A ^ n ≤ A ^ (n + 1) := pow_le_pow_right₀ hA (Nat.le_succ n)
      push_cast
      calc K * A ^ n * (((n : ℝ) + 1) * n.factorial)
          = K * n.factorial * (((n : ℝ) + 1) * A ^ n) := by ring
        _ ≤ K * n.factorial * (2 ^ (n + 1) * A ^ (n + 1)) := by gcongr
        _ = K * (2 * A) ^ (n + 1) * n.factorial := by rw [mul_pow]; ring
  -- the size of `N τ_n²`
  set ε' := min (1 / 2) (min ε (ε / (2 * (Δ + 2 * χ + 1))))
  have hε' : 0 < ε' := by positivity
  filter_upwards [eventually_mul_sq_le (θ := τ) (K := K) (A := 2 * A) (by positivity) hτ0
    (fun _ ↦ le_rfl) hε', eventually_ge_atTop 0] with N hN hN0 n hn x hx0 hx
  intro θ
  have h3 : N * τ n ^ 2 ≤ ε' := hN n hn
  obtain ⟨h4, h5⟩ := hθ n x hx0 hx
  obtain ⟨h6, h7⟩ := hθ (n + 1) x hx0 hx
  have h8 : θ n ≤ τ n := h5.trans (h2 n)
  have h9 : θ (n + 1) ≤ τ n := h7.trans (h1 n)
  have h10 : N * θ (n + 1) ^ 2 ≤ ε' := le_trans (by gcongr) h3
  have h11 : N * (θ n * θ (n + 1)) ≤ ε' := le_trans (by rw [sq]; gcongr) h3
  have h12 : ε' ≤ 1 / 2 := min_le_left _ _
  have h13 : ε' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have h14 : ε' ≤ ε / (2 * (Δ + 2 * χ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith, h10.trans h13, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  rw [le_div_iff₀ (by positivity)] at h14
  have h15 : 0 ≤ N * θ (n + 1) ^ 2 := by positivity
  have h16 : x * (N * θ (n + 1) ^ 2) ≤ Δ * ε' := by gcongr
  have h17 : 2 * χ * (N * (θ n * θ (n + 1))) ≤ 2 * χ * ε' := by gcongr
  have h18 : ε * (N * θ (n + 1) ^ 2) ≤ ε * (1 / 2) := by gcongr; linarith
  nlinarith

end ManyBody

end
