/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TailAsymptotics

/-!
# The cost of a simultaneous cutoff for quadratic electric energies

Suppose that the coupling to a tail is bounded by `χ`, and that from some
fixed shell onwards the energy cost grows at least quadratically, uniformly
on a fixed excitation interval. The error in the ordered eigenvalues and the
squared error in the spectral window involve the square of a product whose
factors are at most `(A/(j+1))²`. We retain all four powers of the factorial.

For `N` sites and tolerance `ε`, a sufficient cutoff has leading term
`log (N/ε) / (4 log log (N/ε))`. The estimates below apply also when `N`
is fixed and `ε` tends to zero. See arXiv:2611.14188v3, `sections/tail.tex`,
lines 47–63, for the recurrence motivating the bounds. The estimates in this
file are consequences of the product and require no hypotheses on the group.
-/

open Filter Topology Real

noncomputable section

namespace ManyBody

/-- A product of factors bounded by `(A/(j+1))²` has a squared factorial in
its denominator. The product is one if the upper index precedes `m`. -/
theorem prod_le_sq_div_factorial {m : ℕ} {f : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hf : ∀ j ≥ m, 0 ≤ f j ∧ f j ≤ (A / (j + 1)) ^ 2) (n : ℕ) :
    ∏ j ∈ Finset.Ico m n, f j ≤ (m.factorial * A ^ n / n.factorial) ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.Ico_eq_empty (Nat.not_lt_zero m), Finset.prod_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact one_le_pow₀ (by exact_mod_cast m.factorial_pos)
  | succ n ih =>
    by_cases h : m ≤ n
    · rw [Finset.prod_Ico_succ_top h]
      refine (mul_le_mul ih (hf n h).2 (hf n h).1 (sq_nonneg _)).trans (le_of_eq ?_)
      rw [← mul_pow, Nat.factorial_succ, pow_succ A]
      push_cast
      rw [div_mul_div_comm, mul_comm (n.factorial : ℝ), mul_assoc]
    · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
      refine one_le_pow₀ ((one_le_div (by positivity)).2 ?_)
      have ht : ((n + 1).factorial : ℝ) ≤ m.factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact ht.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA))

/-- The factor four comes from squaring a bound for an amplitude which
already contains the inverse square of a factorial. -/
theorem mul_pow_four_div_factorial_le_one {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (h : log R ≤ 4 * n * (log n - 1 - log A)) :
    R * (A ^ n / n.factorial) ^ 4 ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfac : exp (n * log n - n) ≤ n.factorial := by
    have hh := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    rw [div_le_iff₀ (by positivity)] at hh
    rw [exp_sub, div_le_iff₀ (exp_pos _), mul_comm (n : ℝ), ← rpow_def_of_pos hn',
      rpow_natCast, mul_comm]
    exact hh
  have hpow : A ^ n / n.factorial ≤ exp (n * log A - (n * log n - n)) := by
    rw [exp_sub, mul_comm (n : ℝ), ← rpow_def_of_pos hA, rpow_natCast]
    gcongr
  calc
    _ ≤ exp (log R) * exp (n * log A - (n * log n - n)) ^ 4 := by
      rw [exp_log hR]
      gcongr
    _ ≤ 1 := by
      rw [← exp_natCast_mul, ← exp_add, exp_le_one_iff]
      push_cast
      linarith

/-- An explicit sufficient condition. Put `x = log R` and `y = log x`.
The denominator in the condition on `n` is `4 (y - log y - K)`, with
`K = 1 + log 4 + log A + log C` independent of `R`. -/
theorem log_mul_le_four_mul_of_log_sub_log {R C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hx : 0 < log R) (hy : 1 ≤ log (log R)) {n : ℕ}
    (hn : log R ≤ 4 * n * (log (log R) - log (log (log R)) -
      (1 + log 4 + log A + log C))) :
    log (R * C) ≤ 4 * n * (log n - 1 - log A) := by
  let y := log (log R)
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hc := log_nonneg hC
  have h₁ : log R / (4 * y) ≤ n := by
    rw [div_le_iff₀ (by positivity), mul_left_comm (n : ℝ), ← mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left (by
      change y - log y - _ ≤ y
      linarith [log_nonneg hy, log_nonneg hA, log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
        (by positivity))
  have h₂ := log_le_log (div_pos hx (by positivity)) h₁
  rw [log_div hx.ne' (by positivity), log_mul (by norm_num) hy₀.ne'] at h₂
  have hn' : 0 < n := by exact_mod_cast ((div_pos hx (by positivity)).trans_le h₁)
  have h₃ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  rw [log_mul (fun h ↦ by simp [h] at hx) (by linarith : C ≠ 0)]
  have h₄ : log (log R) - log (log (log R)) - (1 + log 4 + log A + log C) ≤
      log n - 1 - log A - log C := by
    dsimp [y] at h₂
    linarith
  linarith [hn.trans (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 4 * (n : ℝ))),
    mul_le_mul_of_nonneg_right h₃ hc]

/-- Every constant strictly larger than `1/4` works in front of
`log R / log log R` for all sufficiently large `R`. -/
theorem eventually_log_mul_le_four_mul {C A c : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hc : 1 / 4 < c) : ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, c * log R / log (log R) ≤ n →
      log (R * C) ≤ 4 * n * (log n - 1 - log A) := by
  let δ := (1 - 1 / (4 * c)) / 2
  have hc₀ : 0 < c := by linarith
  have hδ : 0 < δ := by
    have : 1 / (4 * c) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    unfold δ
    linarith
  have hy := tendsto_log_atTop.comp tendsto_log_atTop
  have h₁ := hy.eventually (isLittleO_log_id_atTop.bound hδ)
  have h₂ := (hy.const_mul_atTop hδ).eventually_ge_atTop (1 + log 4 + log A + log C)
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hy.eventually_ge_atTop 1,
    h₁, h₂] with R hx hy' h₃ h₄ n hn
  simp only [Function.comp_apply, id_eq] at hy' h₃ h₄
  have hy₀ : 0 < log (log R) := by linarith
  rw [norm_of_nonneg (log_nonneg hy'), norm_of_nonneg hy₀.le] at h₃
  apply log_mul_le_four_mul_of_log_sub_log hC hA hx hy'
  have h₅ : log (log R) / (4 * c) ≤ log (log R) - log (log (log R)) -
      (1 + log 4 + log A + log C) := by
    have h₆ : log (log R) / (4 * c) = (1 - 2 * δ) * log (log R) := by
      unfold δ
      ring
    rw [h₆]
    linarith
  rw [div_le_iff₀ hy₀] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 4 * (n : ℝ)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- **One criterion for both errors.** The product `θ n` stops just before
the shell `n`. The last expression is the error in the ordered eigenvalue
obtained by restricting a trial space to the simultaneous cutoff. -/
theorem cutoffError_le_of_log_le {m n : ℕ} {f : ℕ → ℝ} {N ε χ Δ x A : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hε' : ε ≤ 1) (hχ : 0 ≤ χ) (hΔ : 0 ≤ Δ)
    (hx : x ≤ Δ) (hA : 1 ≤ A) (hn : 0 < n)
    (hf : ∀ j ≥ m, 0 ≤ f j ∧ f j ≤ 1 ∧ f j ≤ (A / (j + 1)) ^ 2)
    (h : log (N / ε * (2 * (Δ + 2 * χ + 1) * (m.factorial : ℝ) ^ 4)) ≤
      4 * n * (log n - 1 - log A)) :
    let θ := fun r : ℕ ↦ ∏ j ∈ Finset.Ico m r, f j
    N * θ (n + 1) ^ 2 < 1 ∧ N * θ (n + 1) ^ 2 ≤ ε ∧
      N * (x * θ (n + 1) ^ 2 + 2 * χ * θ n * θ (n + 1)) / (1 - N * θ (n + 1) ^ 2) ≤ ε := by
  intro θ
  have ht : ∀ r, 0 ≤ θ r := fun r ↦
    Finset.prod_nonneg fun j hj ↦ (hf j (Finset.mem_Ico.1 hj).1).1
  have hstep : θ (n + 1) ≤ θ n := by
    by_cases hmn : m ≤ n
    · change ∏ j ∈ Finset.Ico m (n + 1), f j ≤ θ n
      rw [Finset.prod_Ico_succ_top hmn]
      exact mul_le_of_le_one_right (ht n) (hf n hmn).2.1
    · simp [θ, Finset.Ico_eq_empty (by omega : ¬m < n + 1),
        Finset.Ico_eq_empty (by omega : ¬m < n)]
  have he := mul_pow_four_div_factorial_le_one (by positivity) (by linarith : 0 < A) hn h
  have hfac : θ n ≤ (m.factorial * A ^ n / n.factorial) ^ 2 :=
    prod_le_sq_div_factorial hA (fun j hj ↦ ⟨(hf j hj).1, (hf j hj).2.2⟩) n
  let d := N * θ n ^ 2
  have h₀ : 0 ≤ d := by unfold d; positivity
  have h₁ : 2 * (Δ + 2 * χ + 1) * d ≤ ε := by
    calc
      _ ≤ 2 * (Δ + 2 * χ + 1) * (N * ((m.factorial * A ^ n / n.factorial) ^ 2) ^ 2) := by
        unfold d
        have := ht n
        gcongr
      _ = ε * (N / ε * (2 * (Δ + 2 * χ + 1) * (m.factorial : ℝ) ^ 4) *
          (A ^ n / n.factorial) ^ 4) := by
        field_simp
      _ ≤ _ := mul_le_of_le_one_right hε.le he
  have h₂ : d ≤ ε / 2 := by nlinarith
  have h₃ : N * θ (n + 1) ^ 2 ≤ d := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ht _) hstep _) hN.le
  have h₄ : N * (θ n * θ (n + 1)) ≤ d :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hstep (ht _)).trans (sq _).ge) hN.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have h₅ : x * (N * θ (n + 1) ^ 2) ≤ Δ * d :=
    mul_le_mul hx h₃ (by positivity) hΔ
  have h₆ : 2 * χ * (N * (θ n * θ (n + 1))) ≤ 2 * χ * d :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  have h₇ : ε * (N * θ (n + 1) ^ 2) ≤ ε * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  linarith

/-- **Quadratic costs.** The same cutoff controls a whole window of width `Δ`,
at any volume `N` and accuracy `ε ∈ (0,1]` with `N/ε` large enough.
One may increase the denominator of any factor independently. -/
theorem exists_quadratic_cutoff {χ Δ a c : ℝ} (hχ : 0 ≤ χ) (hΔ : 0 ≤ Δ) (ha : 0 < a)
    (hc : 1 / 4 < c) {d : ℕ → ℝ} (hd : ∀ᶠ j : ℕ in atTop, a * (j + 1) ^ 2 ≤ d j) :
    ∃ (m : ℕ) (R₀ : ℝ), (∀ j ≥ m, 0 < d j) ∧
      ∀ N ε : ℝ, 0 < N → 0 < ε → ε ≤ 1 → R₀ ≤ N / ε →
      ∀ n : ℕ, c * log (N / ε) / log (log (N / ε)) ≤ n →
      ∀ (D : ℕ → ℝ), (∀ j ≥ m, d j ≤ D j) → ∀ x ≤ Δ,
        let θ := fun r : ℕ ↦ ∏ j ∈ Finset.Ico m r, χ / D j
        N * θ (n + 1) ^ 2 < 1 ∧ N * θ (n + 1) ^ 2 ≤ ε ∧
          N * (x * θ (n + 1) ^ 2 + 2 * χ * θ n * θ (n + 1)) / (1 - N * θ (n + 1) ^ 2) ≤ ε := by
  have hh : ∀ᶠ j : ℕ in atTop, a * (j + 1) ^ 2 ≤ d j ∧ χ ≤ d j := by
    filter_upwards [hd, (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop χ]
      with j hj hj'
    refine ⟨hj, hj'.trans (le_trans ?_ hj)⟩
    exact mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg (α := ℝ) j)]) ha.le
  obtain ⟨m, hm⟩ := eventually_atTop.1 hh
  have hpos : ∀ j ≥ m, 0 < d j :=
    fun j hj ↦ lt_of_lt_of_le (by positivity) (hm j hj).1
  let A := max (sqrt (χ / a)) 1
  have hA : 1 ≤ A := le_max_right _ _
  have hA' : χ / a ≤ A ^ 2 :=
    (sq_sqrt (by positivity : 0 ≤ χ / a)).ge.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left _ _) _)
  let C := 2 * (Δ + 2 * χ + 1) * (m.factorial : ℝ) ^ 4
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by exact_mod_cast m.factorial_pos))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (((eventually_log_mul_le_four_mul hC hA hc).and
    (tendsto_log_atTop.eventually_gt_atTop 0)).and
      ((tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0))
  refine ⟨m, R₀, hpos, fun N ε hN hε hε' hR n hn D hD x hx ↦ ?_⟩
  obtain ⟨⟨h, hx'⟩, hy⟩ := hR₀ _ hR
  have hc' : 0 < c := by linarith
  have hn' : 0 < n := by exact_mod_cast ((div_pos (mul_pos hc' hx') hy).trans_le hn)
  refine cutoffError_le_of_log_le (m := m) (f := fun j ↦ χ / D j)
    hN hε hε' hχ hΔ hx hA hn' ?_ (h n hn)
  intro j hj
  have h₀ := (hpos j hj).trans_le (hD j hj)
  refine ⟨div_nonneg hχ h₀.le, (div_le_one h₀).2 ((hm j hj).2.trans (hD j hj)), ?_⟩
  refine (div_le_div_of_nonneg_left hχ (by positivity) ((hm j hj).1.trans (hD j hj))).trans ?_
  rw [← div_div, div_pow]
  exact div_le_div_of_nonneg_right hA' (sq_nonneg _)

end ManyBody
