/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTraceBounds
import LGTLean.Net.TraceSpectrum

/-!
# One level and a gap for the quantum Ising model in its disordered phase

`H_s = a Σ_e (1 - J_e σ_e σ_e') + b Σ_p (1 - F_p)`, `b = -2β > 0`, on the torus `(ℤ/l)²`, `J` the
signs of antiperiodic boundary conditions in the directions `μ` with `s_μ = -1`. Let the finite
criterion for the decay of the correlations hold at `(a, β)`. Then there are `C` and `c, g > 0`
independent of `l`, such that for all large `l` and every `s`, with the lowest energy `E₀` of the
periodic model, one eigenvalue of `H_s` is in `[E₀, E₀ + C l e^{-c l}]` and all others, counted with
multiplicity, are at least `E₀ + g` (`LGT.Ising.exists_low_spectrum`, for `-H_s`).

*Proof.* `LGT.Ising.exists_twistedTrace_pow_le` for `q → ∞` gives `tr e^{-T H_1} ≤ e^{δ(T) - T E₀}`
with `δ(T) = O(l² e^{-c T})`, and `tr e^{-T H_s} ≤ tr e^{-T H_1}`. At a time `T` of the order of
`log l` there is no room for a second eigenvalue
(`LGT.TraceSpectrum.exists_top_of_trace_le`, `LGT.TraceSpectrum.exists_time`).

That an exponential decay in imaginary time gives a gap is standard. This file mentions no gauge
theory; it belongs in QICLean.
-/

open Finset Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement TraceSpectrum

variable {l : ℕ} [NeZero l]

theorem isHermitian_twistedMatrix (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b : ℝ) :
    (twistedMatrix J κ b).IsHermitian := by
  have hc := (ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)).inv
  refine Matrix.IsHermitian.ext fun U U' ↦ ?_
  rw [star_trivial]
  simp only [twistedMatrix, GroupFold.realEnergy, Matrix.of_apply]
  have h1 : ∀ e : Fin 2 → ZMod l, (if ∀ e' ≠ e, U' e' = U e' then
      ClassHeat.laplace (cyclicWeight 2) (U' e * (U e)⁻¹) else 0) =
        if ∀ e' ≠ e, U e' = U' e' then
          ClassHeat.laplace (cyclicWeight 2) (U e * (U' e)⁻¹) else 0 := fun e ↦ by
    have h2 : (∀ e' ≠ e, U' e' = U e') ↔ ∀ e' ≠ e, U e' = U' e' :=
      ⟨fun h e' he ↦ (h e' he).symm, fun h e' he ↦ (h e' he).symm⟩
    simp only [h2]
    rw [← hc (U e * (U' e)⁻¹), mul_inv_rev, inv_inv]
  rw [sum_congr rfl fun e _ ↦ h1 e]
  by_cases h : U = U'
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem twistedTrace_eq_sum (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b u : ℝ) :
    twistedTrace J κ b u =
      ∑ i, Real.exp (u * (isHermitian_twistedMatrix J κ b).eigenvalues i) :=
  (isHermitian_twistedMatrix J κ b).trace_exp_smul u

/-- The exponent for one trace decays in the time. -/
theorem exists_decay_time {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {D : ℕ} (hD : 0 < D) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ T : ℕ,
      Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ (T / D) ≤ C * Real.exp (-(c * T)) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set e := Real.log 2 / D with he
  have he0 : 0 < e := by positivity
  refine ⟨1 + 8 * a / e, min (2 * b) (e / 2), by positivity, lt_min (by linarith) (by linarith),
    fun T ↦ ?_⟩
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h1 : Real.exp (-(2 * b * T)) ≤ Real.exp (-(min (2 * b) (e / 2) * T)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hT))
  have h2 : Real.exp (-(e / 2 * T)) ≤ Real.exp (-(min (2 * b) (e / 2) * T)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hT))
  have h3 : (1 / 2 : ℝ) ^ (T / D) ≤ 2 * Real.exp (-(e * T)) := by
    have h4 : (T : ℝ) ≤ D * ((T / D : ℕ) + 1) := by
      have := (Nat.lt_div_mul_add hD (a := T)).le
      have h5 : T ≤ D * (T / D + 1) := by linarith
      exact_mod_cast h5
    have h5 : e * T ≤ Real.log 2 * ((T / D : ℕ) + 1) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ hDr]
      nlinarith
    have h6 : (1 / 2 : ℝ) ^ (T / D) = Real.exp (-(Real.log 2 * (T / D : ℕ))) := by
      rw [mul_comm, ← mul_neg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    have h7 : 2 * Real.exp (-(e * T)) = Real.exp (Real.log 2 + -(e * T)) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [h6, h7]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : (T : ℝ) ≤ 2 / e * Real.exp (e / 2 * T) := by
    have h5 := Real.add_one_le_exp (e / 2 * T)
    rw [div_mul_eq_mul_div, le_div_iff₀ he0]
    linarith
  have h5 : Real.exp (e / 2 * T) * Real.exp (-(e * T)) = Real.exp (-(e / 2 * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : 2 * a * T * (1 / 2) ^ (T / D) ≤ 8 * a / e * Real.exp (-(e / 2 * T)) := by
    calc _ ≤ 2 * a * (2 / e * Real.exp (e / 2 * T)) * (2 * Real.exp (-(e * T))) := by gcongr
      _ = 8 * a / e * (Real.exp (e / 2 * T) * Real.exp (-(e * T))) := by ring
      _ = _ := by rw [h5]
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * a / e)
  linarith

/-- The cost of the seam decays in the side of the torus. -/
theorem exists_decay_space {C : ℝ} (hC : 0 ≤ C) (M : ℕ) : ∃ C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧ ∀ l : ℕ,
    C * l * halfRate (M + 1) ^ (l / 2 - 1 - 1) ≤ C' * l * Real.exp (-(c * l)) := by
  set γ := Real.log 2 / (3 * ((M + 1 : ℕ) + 1)) / 2 with hγ
  have hγ0 : 0 < γ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨C * Real.exp (3 * γ), γ / 2, by positivity, by linarith, fun l ↦ ?_⟩
  have h1 : halfRate (M + 1) ^ (l / 2 - 1 - 1) ≤ Real.exp (3 * γ) * Real.exp (-(γ / 2 * l)) := by
    rw [halfRate, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (l : ℝ) ≤ 2 * (l / 2 - 1 - 1 : ℕ) + 6 := by
      have h3 : l ≤ 2 * (l / 2 - 1 - 1) + 6 := by omega
      exact_mod_cast h3
    change _ * -γ ≤ _
    nlinarith
  calc _ ≤ C * l * (Real.exp (3 * γ) * Real.exp (-(γ / 2 * l))) := by gcongr
    _ = _ := by ring

/-- **One level in each sector and a gap.** The eigenvalues are those of `-H_s`, `Λ` is the largest
one of the periodic model. -/
theorem exists_low_spectrum {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l], l₀ ≤ l → ∀ Λ : ℝ,
      IsGreatest (Set.range
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues) Λ →
      ∀ s : Fin 2 → ℤˣ, ∃ i₀,
        (∀ i, (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues i ≤ Λ) ∧
        Λ - C * l * Real.exp (-(c * l)) ≤
          (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues i₀ ∧
        ∀ i, i ≠ i₀ →
          (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues i ≤
            Λ - g := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨M, R, hpow⟩ := exists_twistedTrace_pow_le ha hβ h
  obtain ⟨C₀, M', R', hC₀, hseam⟩ := exists_le_twistedTrace ha hβ h
  obtain ⟨C₁, c₁, hC₁, hc₁, htime⟩ := exists_decay_time ha hb (D := 2 * (R + 2)) (by omega)
  obtain ⟨C₂, c₂, hC₂, hc₂, hspace⟩ := exists_decay_space hC₀ M'
  set C := max C₁ C₂ with hC
  set c := min c₁ c₂ with hc
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  have hc0 : 0 < c := lt_min hc₁ hc₂
  obtain ⟨g, hg, l₁, hT⟩ := exists_time hC0 hc0 (max (R + 2) (R' + 1))
  refine ⟨C, c, g, hc0, hg, max l₁ (max (M + 1) (max (M' + 1) 4)), fun l _ hl Λ hΛ s ↦ ?_⟩
  simp only [max_le_iff] at hl
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
  set lam₀ := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues with hlam₀
  set lam := (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues with hlam
  have hΛ0 : ∀ i, lam₀ i ≤ Λ := fun i ↦ hΛ.2 ⟨i, rfl⟩
  have htr₀ : ∀ T : ℕ, twistedTrace (l := l) (fun _ ↦ 1) a (-(2 * β)) T =
      ∑ i, Real.exp (T * lam₀ i) := fun T ↦ twistedTrace_eq_sum _ _ _ _
  have htr : ∀ T : ℕ, twistedTrace (l := l) (torusSign s) a (-(2 * β)) T =
      ∑ i, Real.exp (T * lam i) := fun T ↦ twistedTrace_eq_sum _ _ _ _
  have hle : ∀ T : ℕ, 1 ≤ T → ∑ i, Real.exp (T * lam i) ≤ ∑ i, Real.exp (T * lam₀ i) :=
    fun T hT1 ↦ by
      have : NeZero T := ⟨by omega⟩
      rw [← htr, ← htr₀]
      exact twistedTrace_le _ ha hb T
  -- no eigenvalue is above
  have htop : ∀ i, lam i ≤ Λ := fun i ↦ by
    obtain ⟨j, hj⟩ := exists_ge_of_trace_ge (μ := lam₀) (Λ := lam i) (Δ := 0) 1 fun T hT1 ↦ by
      rw [zero_mul, neg_zero, Real.exp_zero, one_mul]
      exact (single_le_sum (f := fun i ↦ Real.exp (T * lam i))
        (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)).trans (hle T hT1)
    rw [sub_zero] at hj
    exact hj.trans (hΛ0 j)
  -- the seam
  set Δ := C * l * Real.exp (-(c * l)) with hΔ
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hΔ1 : C₀ * l * halfRate (M' + 1) ^ (l / 2 - 1 - 1) ≤ Δ := by
    refine (hspace l).trans ?_
    have h1 : Real.exp (-(c₂ * l)) ≤ Real.exp (-(c * l)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hl0))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hl0) h1 (Real.exp_pos _).le
      (mul_nonneg hC0 hl0)
  obtain ⟨j₀, hj₀⟩ := hΛ.1
  have hlow : ∃ i, Λ - Δ ≤ lam i := exists_ge_of_trace_ge (R' + 1) fun T hT1 ↦ by
    have : NeZero T := ⟨by omega⟩
    have h1 := hseam l hl3 T hT1 (l / 2 - 1) (by omega) (by omega) s
    rw [htr, htr₀] at h1
    refine le_trans ?_ h1
    refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hΔ1
      (Nat.cast_nonneg T)))) ?_ (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← hj₀]
    exact single_le_sum (f := fun i ↦ Real.exp (T * lam₀ i))
      (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ j₀)
  -- the time of the order of `log l`
  obtain ⟨T, hT0, hT1, hT2⟩ := hT l hl1
  simp only [max_le_iff] at hT1
  have : NeZero T := ⟨hT0.ne'⟩
  have hup : ∑ i, Real.exp (T * lam₀ i) ≤
      Real.exp (l ^ 2 * (C * Real.exp (-(c * T))) + T * Λ) := by
    refine sum_exp_le_of_pow_le (Nat.cast_nonneg T) hΛ0 fun q hq ↦ ?_
    have : NeZero q := ⟨hq.ne'⟩
    have h1 := hpow l hl2 T hT1.1 q
    rw [htr₀, htr₀] at h1
    push_cast at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (Nat.cast_nonneg q)
    refine (htime T).trans ?_
    have h2 : Real.exp (-(c₁ * T)) ≤ Real.exp (-(c * T)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg T)))
    exact mul_le_mul (le_max_left _ _) h2 (Real.exp_pos _).le hC0
  obtain ⟨i₀, h1, h2⟩ := exists_top_of_trace_le (Nat.cast_pos.2 hT0)
    ((hle T hT0).trans hup) hlow hT2
  exact ⟨i₀, htop, h1, h2⟩

end LGT.Ising

end
