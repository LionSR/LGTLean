/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.OnsiteBond
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bond dimension of the area law as a function of the local dimension

With `u = 1 + 2 log q`, the bond dimension `LGT.GroundStateMPS.areaLawBondDim` of a chain of `N`
sites with local dimension `q`, ratio `θ` of the norm of the terms on the bonds to the gap, and
accuracy `ε`, is at most

`exp(11300 (1 + θ) u³ + 111 √(1 + θ) u log(2 N c / ε))`

(`LGT.GroundStateMPS.areaLawBondDim_le_exp`). In a lattice gauge theory the local dimension grows
with the cutoff of the link variables, and the bound shows that it enters the exponent through its
logarithm only.

The statement mentions no gauge theory; it moves to TNLean.

## Main results

* `LGT.GroundStateMPS.areaLawBondDim_le_exp` — the bound.
* `LGT.GroundStateMPS.exists_areaLawBondDim_le_of_log_le` — if `q` is polynomial in the logarithm of
  `x ≥ 2 N / ε`, the bond dimension is at most `x^{C log log x}`;
  `LGT.GroundStateMPS.exists_areaLawBondDim_le` for `q` of the order of the logarithm.
* `LGT.GroundStateMPS.exists_areaLawBondDim_le_exp_log_pow` — if `q` is polynomial in `x`, it is at
  most `exp(C log³ x)`.
-/

open TNLean.MPS.AreaLaw ManyBody

namespace LGT

namespace GroundStateMPS

/-- `log (e q²) = 1 + 2 log q`. -/
private theorem log_exp_mul_pow {q : ℕ} (hq : 1 ≤ q) :
    Real.log (Real.exp 1 * (q : ℝ) ^ (1 + 1)) = 1 + 2 * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
  norm_num

/-- The budget constant is at most `3 u²`. -/
theorem windowBudgetConst_le {q : ℕ} (hq : 1 ≤ q) :
    windowBudgetConst q 1 ≤ 3 * (1 + 2 * Real.log q) ^ 2 := by
  have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  rw [windowBudgetConst, log_exp_mul_pow hq]
  push_cast
  nlinarith

/-- The area-law constant is at most `11300 u³`. -/
theorem windowAreaLawConst_le {q : ℕ} (hq : 1 ≤ q) :
    windowAreaLawConst q 1 ≤ 11300 * (1 + 2 * Real.log q) ^ 3 := by
  have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  rw [windowAreaLawConst, cutAreaLawConst, cutShellConst, cutBudgetConst, log_exp_mul_pow hq]
  set u := 1 + 2 * Real.log q with hu
  have hu1 : 1 ≤ u := by linarith
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  norm_num only
  set A := min _ (64 * Real.exp 1 * 2 * u ^ 2) with hA
  have hA1 : A ≤ 348 * u ^ 2 := (min_le_right _ _).trans (by nlinarith)
  have hA0 : 0 ≤ A := le_min (by positivity) (by positivity)
  have h1 : 5 + A + 128 * (1 + 2 * u ^ 2) ≤ 737 * u ^ 2 := by nlinarith
  have h2 : 8 * Real.log q + Real.log 2 ≤ 4 * u := by rw [hu]; linarith
  have h3 : 1024 * Real.exp 1 * (1 + 2 * u ^ 2) ≤ 8352 * u ^ 2 := by nlinarith
  refine (add_le_add (mul_le_mul h2 h1 (by positivity) (by positivity)) h3).trans ?_
  nlinarith

/-- **The bond dimension of the area law grows with the logarithm of the local dimension**: with
`u = 1 + 2 log q` it is at most `exp(11300 (1 + θ) u³ + 111 √(1 + θ) u log(2 N c / ε))`. -/
theorem areaLawBondDim_le_exp {N q : ℕ} {θ ε : ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    (hx : 1 ≤ 2 * (N : ℝ) * tailPrefactorRoot / ε) :
    (areaLawBondDim N q θ ε : ℝ) ≤ Real.exp (11300 * (1 + θ) * (1 + 2 * Real.log q) ^ 3 +
      111 * √(1 + θ) * (1 + 2 * Real.log q) * Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε)) := by
  have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  refine (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.2 (add_le_add ?_ ?_))
  · calc _ ≤ 11300 * (1 + 2 * Real.log q) ^ 3 * (1 + θ) :=
          mul_le_mul_of_nonneg_right (windowAreaLawConst_le hq) (by positivity)
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hx)
    have h1 : √((1 + θ) * windowBudgetConst q 1) ≤ √(1 + θ) * (√3 * (1 + 2 * Real.log q)) := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine (Real.sqrt_le_sqrt (windowBudgetConst_le hq)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have h2 : √3 ≤ 111 / 64 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc _ ≤ 64 * (√(1 + θ) * (111 / 64 * (1 + 2 * Real.log q))) := by gcongr; exact h1.trans (by
          gcongr)
      _ = _ := by ring

/-- `1 ≤ c = √(2 e^{e/2})`. -/
theorem one_le_tailPrefactorRoot : 1 ≤ tailPrefactorRoot := by
  rw [tailPrefactorRoot, Real.one_le_sqrt]
  nlinarith [Real.add_one_le_exp (Real.exp 1 / 2), Real.exp_pos 1]

/-- **The bond dimension for a local dimension that is polynomial in the logarithm of `x`.** For
fixed `θ` and `K` there is a constant `C` such that, if `1 + 2 log q ≤ K log log x` and
`2 N / ε ≤ x`, the bond dimension is at most `x^{C log log x}`. -/
theorem exists_areaLawBondDim_le_of_log_le {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 < K) :
    ∃ C, 0 < C ∧ ∀ (N q : ℕ) (x ε : ℝ), 1 ≤ N → 1 ≤ q → 0 < ε → 3 ≤ Real.log x →
      1 + 2 * Real.log q ≤ K * Real.log (Real.log x) → 2 * (N : ℝ) / ε ≤ x → ε ≤ 1 →
        (areaLawBondDim N q θ ε : ℝ) ≤ Real.exp (C * Real.log x * Real.log (Real.log x)) := by
  set c := 1 + Real.log tailPrefactorRoot with hc
  have hlc : 0 ≤ Real.log tailPrefactorRoot := Real.log_nonneg one_le_tailPrefactorRoot
  refine ⟨45200 * (1 + θ) * K ^ 3 + 111 * √(1 + θ) * K * c, by positivity,
    fun N q x ε hN hq hε hℓ3 hu hNx hε1 ↦ ?_⟩
  set ℓ := Real.log x with hℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hNx
  set lam := Real.log ℓ with hlam
  have hlam1 : 1 ≤ lam := by
    refine (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans ?_)
    linarith
  have hlam2 : lam ^ 2 ≤ 4 * ℓ := by
    have h1 : lam ≤ 2 * √ℓ := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < ℓ))
      rw [Real.log_sqrt (by linarith)] at h2
      linarith
    calc lam ^ 2 ≤ (2 * √ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = 4 * ℓ := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hy1 : 1 ≤ 2 * (N : ℝ) * tailPrefactorRoot / ε := by
    rw [one_le_div hε]
    nlinarith [one_le_tailPrefactorRoot]
  have hlogy : Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε) ≤ c * ℓ := by
    have h2 : 2 * (N : ℝ) * tailPrefactorRoot / ε ≤ x * tailPrefactorRoot := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hNx tailPrefactorRoot_pos.le
    refine (Real.log_le_log (by linarith) h2).trans ?_
    rw [Real.log_mul hx0.ne' tailPrefactorRoot_pos.ne', hc]
    linarith [mul_nonneg hlc (by linarith : 0 ≤ ℓ - 1)]
  refine (areaLawBondDim_le_exp hq hθ hy1).trans (Real.exp_le_exp.2 ?_)
  have hc0 : 0 ≤ c := by positivity
  have e2 : 11300 * (1 + θ) * (1 + 2 * Real.log q) ^ 3 ≤
      45200 * (1 + θ) * K ^ 3 * (ℓ * lam) := by
    have h2 : (1 + 2 * Real.log q) ^ 3 ≤ K ^ 3 * (4 * (ℓ * lam)) := by
      refine (pow_le_pow_left₀ (by positivity) hu 3).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc lam ^ 3 = lam ^ 2 * lam := by ring
        _ ≤ 4 * ℓ * lam := mul_le_mul_of_nonneg_right hlam2 (by linarith)
        _ = _ := by ring
    calc _ ≤ 11300 * (1 + θ) * (K ^ 3 * (4 * (ℓ * lam))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have e3 : 111 * √(1 + θ) * (1 + 2 * Real.log q) *
      Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε) ≤
        111 * √(1 + θ) * K * c * (ℓ * lam) := by
    calc _ ≤ 111 * √(1 + θ) * (K * lam) * (c * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hlogy
            (Real.log_nonneg hy1) (by positivity)
      _ = _ := by ring
  exact (add_le_add e2 e3).trans_eq (by ring)

/-- **The bond dimension for a local dimension that grows with the logarithm of `x`.** For fixed `θ`
and `K` there is a constant `C` such that, if `q ≤ K log x` and `2 N / ε ≤ x`, the bond dimension
is at most `x^{C log log x}`. -/
theorem exists_areaLawBondDim_le {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 1 ≤ K) :
    ∃ C, 0 < C ∧ ∀ (N q : ℕ) (x ε : ℝ), 1 ≤ N → 1 ≤ q → 0 < ε → 3 ≤ Real.log x →
      (q : ℝ) ≤ K * Real.log x → 2 * (N : ℝ) / ε ≤ x → ε ≤ 1 →
        (areaLawBondDim N q θ ε : ℝ) ≤ Real.exp (C * Real.log x * Real.log (Real.log x)) := by
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  obtain ⟨C, hC0, hC⟩ := exists_areaLawBondDim_le_of_log_le hθ
    (by positivity : 0 < 3 + 2 * Real.log K)
  refine ⟨C, hC0, fun N q x ε hN hq hε hℓ3 hqK hNx hε1 ↦ hC N q x ε hN hq hε hℓ3 ?_ hNx hε1⟩
  have hlam1 : 1 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans (by linarith))
  have h2 : Real.log q ≤ Real.log (K * Real.log x) :=
    Real.log_le_log (by exact_mod_cast hq) hqK
  rw [Real.log_mul (by positivity) (by linarith)] at h2
  linarith [mul_nonneg hlK (by linarith : 0 ≤ Real.log (Real.log x) - 1)]

/-- **The bond dimension for a local dimension that is polynomial in `x`.** For fixed `θ` and `K`
there is a constant `C` such that, if `log q ≤ K log x` and `2 N / ε ≤ x`, the bond dimension is at
most `exp(C log³ x)`. -/
theorem exists_areaLawBondDim_le_exp_log_pow {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) :
    ∃ C, 0 < C ∧ ∀ (N q : ℕ) (x ε : ℝ), 1 ≤ N → 1 ≤ q → 0 < ε → 3 ≤ Real.log x →
      Real.log q ≤ K * Real.log x → 2 * (N : ℝ) / ε ≤ x → ε ≤ 1 →
        (areaLawBondDim N q θ ε : ℝ) ≤ Real.exp (C * Real.log x ^ 3) := by
  set K' := 1 + 2 * K with hK'
  set c := 1 + Real.log tailPrefactorRoot with hc
  have hlc : 0 ≤ Real.log tailPrefactorRoot := Real.log_nonneg one_le_tailPrefactorRoot
  refine ⟨11300 * (1 + θ) * K' ^ 3 + 111 * √(1 + θ) * K' * c, by positivity,
    fun N q x ε hN hq hε hℓ3 hqK hNx hε1 ↦ ?_⟩
  set ℓ := Real.log x with hℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hNx
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hu : 1 + 2 * Real.log q ≤ K' * ℓ := by
    rw [hK']
    linarith
  have hy1 : 1 ≤ 2 * (N : ℝ) * tailPrefactorRoot / ε := by
    rw [one_le_div hε]
    nlinarith [one_le_tailPrefactorRoot]
  have hlogy : Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε) ≤ c * ℓ := by
    have h2 : 2 * (N : ℝ) * tailPrefactorRoot / ε ≤ x * tailPrefactorRoot := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hNx tailPrefactorRoot_pos.le
    refine (Real.log_le_log (by linarith) h2).trans ?_
    rw [Real.log_mul hx0.ne' tailPrefactorRoot_pos.ne', hc]
    linarith [mul_nonneg hlc (by linarith : 0 ≤ ℓ - 1)]
  refine (areaLawBondDim_le_exp hq hθ hy1).trans (Real.exp_le_exp.2 ?_)
  have hK0 : 0 ≤ K' := by positivity
  have hc0 : 0 ≤ c := by positivity
  have e1 : 11300 * (1 + θ) * (1 + 2 * Real.log q) ^ 3 ≤ 11300 * (1 + θ) * K' ^ 3 * ℓ ^ 3 := by
    rw [mul_assoc _ (K' ^ 3), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 3) (by positivity)
  have e2 : 111 * √(1 + θ) * (1 + 2 * Real.log q) *
      Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε) ≤ 111 * √(1 + θ) * K' * c * ℓ ^ 3 := by
    calc _ ≤ 111 * √(1 + θ) * (K' * ℓ) * (c * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hlogy (Real.log_nonneg hy1)
            (by positivity)
      _ = 111 * √(1 + θ) * K' * c * ℓ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num))
          (by positivity)
  rw [add_mul]
  exact add_le_add e1 e2

end GroundStateMPS

end LGT
