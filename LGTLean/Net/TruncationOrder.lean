/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The order at which an expansion is truncated

Elementary estimates for expansions with an error `exp (K C / lam ^ (M + 1)) - 1` at the order `M`:
the order for which the error is at most `ε / 2` (`ManyBody.exp_error_le`, `ManyBody.le_pow_order`),
the size of `B ^ M` at this order (`ManyBody.pow_order_le`), and the distance of two unit vectors up
to a phase (`ManyBody.exists_phase_norm_sub_le`).

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-- The error of the truncation at the order for which `K / ε ≤ lam ^ (M + 1)`. -/
theorem exp_error_le {K ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L)
    (h : K / ε ≤ L) : Real.exp (K * ((Real.exp (1 / 8) - 1) / L)) - 1 ≤ ε / 2 := by
  have h1 : ∀ x : ℝ, x < 1 → Real.exp x ≤ 1 / (1 - x) := fun x hx ↦ by
    have h2 := Real.add_one_le_exp (-x)
    rw [le_div_iff₀ (by linarith)]
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := by
          gcongr
          linarith
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (1 / 8) - 1 ≤ 1 / 7 := by
    have := h1 (1 / 8) (by norm_num)
    norm_num at this ⊢
    linarith
  have h3 : K / L ≤ ε := by
    rw [div_le_iff₀ hε] at h
    rw [div_le_iff₀ hL]
    linarith
  have h4 : K * ((Real.exp (1 / 8) - 1) / L) ≤ ε / 7 := by
    calc K * ((Real.exp (1 / 8) - 1) / L) = K / L * (Real.exp (1 / 8) - 1) := by ring
      _ ≤ ε * (1 / 7) := mul_le_mul h3 h2 (sub_nonneg.2 (Real.one_le_exp (by norm_num))) hε.le
      _ = ε / 7 := by ring
  have h5 := (Real.exp_le_exp.2 h4).trans (h1 (ε / 7) (by linarith))
  have h6 : 1 / (1 - ε / 7) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The bond dimension at that order. -/
theorem pow_order_le {K ε lam B : ℝ} (hKε : 1 ≤ K / ε) (hlam : 1 < lam) (hB : 1 ≤ B) :
    B ^ (⌈Real.log (K / ε) / Real.log lam⌉₊ - 1) ≤ (K / ε) ^ (Real.log B / Real.log lam) := by
  have h0 : 0 < K / ε := zero_lt_one.trans_le hKε
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have hx : 0 ≤ Real.log (K / ε) / Real.log lam := div_nonneg (Real.log_nonneg hKε) hl.le
  have h1 : ((⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 : ℕ) : ℝ) ≤
      Real.log (K / ε) / Real.log lam := by
    have h2 := Nat.ceil_lt_add_one hx
    obtain h3 | h3 := Nat.eq_zero_or_pos ⌈Real.log (K / ε) / Real.log lam⌉₊
    · rw [h3]
      simpa using hx
    · rw [Nat.cast_sub h3]
      push_cast
      linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hB),
    Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.2 ?_
  calc _ ≤ Real.log B * (Real.log (K / ε) / Real.log lam) :=
        mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hB)
    _ = _ := by ring

/-- That order is large enough. -/
theorem le_pow_order {K ε lam : ℝ} (h0 : 0 < K / ε) (hlam : 1 < lam) :
    K / ε ≤ lam ^ (⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 + 1) := by
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have h1 : Real.log (K / ε) / Real.log lam ≤
      ((⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  rw [div_le_iff₀ hl, ← Real.log_pow] at h1
  exact (Real.log_le_log_iff h0 (by positivity)).1 h1

/-- A unit vector near `Ω` up to a phase. -/
theorem exists_phase_norm_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω χ : 𝓗} (hΩ : ‖Ω‖ = 1) (hχ : ‖χ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (h : 1 - ε ^ 2 / 8 ≤ ‖⟪Ω, χ⟫_ℂ‖ ^ 2) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u • χ - Ω‖ ≤ ε / 2 := by
  set t := ⟪Ω, χ⟫_ℂ with ht
  obtain ⟨u, hu, hut⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * t = ‖t‖ := by
    by_cases h0 : t = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · have h1 : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨star t / ‖t‖, ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, div_eq_iff h1]
        have := Complex.conj_mul' t
        rw [← sq]
        exact this
  refine ⟨u, hu, ?_⟩
  have h1 : ‖t‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) Ω χ
    rwa [hΩ, hχ, mul_one] at this
  have h2 : ‖u • χ - Ω‖ ^ 2 = 2 - 2 * ‖t‖ := by
    rw [@norm_sub_sq ℂ, norm_smul, hu, hχ, hΩ, inner_re_symm, inner_smul_right, ← ht, hut]
    norm_num
    ring
  have h3 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  refine abs_le_of_sq_le_sq' (a := ‖u • χ - Ω‖) ?_ (by positivity) |>.2
  rw [h2]
  nlinarith

end ManyBody

end
