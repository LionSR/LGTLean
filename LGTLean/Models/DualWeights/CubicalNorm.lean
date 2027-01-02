/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalCounts
import LGTLean.Net.LoopSquares

/-!
# A local norm estimate for the cubical-surface tensors

Split the link coefficients between their two ends. Clearing the common
denominator `(N² - 1)^6` leaves an integer polynomial in `N - 2`.
We certify the required upper bound by nonnegative coefficients.
-/

open Finset LGT.LoopPolynomial
open scoped ComplexOrder

namespace LGT.DualWeights.Cubical

/-- The common denominator is `N^pairs (N²-1)` per link. -/
def legWeight (N : ℕ) (p : Pattern) (s : Bool) : ℝ :=
  if s then match p with
    | .four _ => 1
    | _ => 0
  else (N : ℝ) ^ 2 - 1

/-- In the squared norm, allow one power of N per three halves of an
active corner and two powers for each of the unused slots. -/
def colorPower (x : Star) := 2 * (12 - incidence x) + 2 * incidence x / 3

/-- The only nonzero cases have nine or twelve active corners. -/
def binaryPower (x : Star) := incidence x / 3 - 2

private def armEquiv : Fin 6 ≃ Arm where
  toFun := ![(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]
  invFun := fun a ↦ if a.2 then ![0, 2, 4] a.1 else ![1, 3, 5] a.1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def normTest (x : Star) :=
  checkSquares (List.ofFn (starChoices x ∘ armEquiv)) (binaryPower x) (colorPower x) &&
    decide (incidence x ≤ 12)

private theorem normTest_fff : ∀ d e f g h : Bool,
    normTest ![false, false, false, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_fft : ∀ d e f g h : Bool,
    normTest ![false, false, true, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_ftf : ∀ d e f g h : Bool,
    normTest ![false, true, false, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_ftt : ∀ d e f g h : Bool,
    normTest ![false, true, true, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_tff : ∀ d e f g h : Bool,
    normTest ![true, false, false, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_tft : ∀ d e f g h : Bool,
    normTest ![true, false, true, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_ttf : ∀ d e f g h : Bool,
    normTest ![true, true, false, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_ttt : ∀ d e f g h : Bool,
    normTest ![true, true, true, d, e, f, g, h] = true := by
  decide +kernel

private theorem normTest_all : ∀ a b c d e f g h : Bool,
    normTest ![a, b, c, d, e, f, g, h] = true
  | false, false, false => normTest_fff
  | false, false, true => normTest_fft
  | false, true, false => normTest_ftf
  | false, true, true => normTest_ftt
  | true, false, false => normTest_tff
  | true, false, true => normTest_tft
  | true, true, false => normTest_ttf
  | true, true, true => normTest_ttt

private theorem normTest_star (x : Star) : normTest x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact hx ▸ normTest_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

theorem incidence_le (x : Star) : incidence x ≤ 12 := by
  have hx := normTest_star x
  rw [normTest, Bool.and_eq_true] at hx
  exact of_decide_eq_true hx.2

variable {N : ℕ}

theorem legWeight_nonneg (hN : 2 ≤ N) (p : Pattern) (s : Bool) : 0 ≤ legWeight N p s := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  cases s
  · simp only [legWeight, Bool.false_eq_true, ite_false]
    nlinarith
  · cases p <;> simp [legWeight]

private theorem factor_star (x : Star) (a : Arm) (s : Bool) :
    factor N (starChoices x a) s = (legWeight N (pattern (sectors x a)) s : ℂ) := by
  unfold starChoices
  cases pattern (sectors x a) with
  | four b => cases b <;> cases s <;> simp [factor, choices, legWeight]
  | _ => cases s <;> simp [factor, choices, legWeight]

/-- A vertex with half of each link coefficient included. -/
noncomputable def weightedVertex (N : ℕ) (x : Star) (s : Arm → Bool) : ℝ :=
  Real.sqrt (∏ a, legWeight N (pattern (sectors x a)) (s a)) * (vertex N x s).re

theorem vertex_real (hN : 2 ≤ N) (x : Star) (s : Arm → Bool) :
    ((vertex N x s).re : ℂ) = vertex N x s :=
  Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (vertex_nonneg hN x s)).2.symm)

/-- Frobenius norm bound at one vertex. -/
theorem vertex_norm_le (hN : 2 ≤ N) (x : Star) :
    ∑ s, weightedVertex N x s ^ 2 ≤
      ((N : ℝ) ^ 2 - 1) ^ 6 * (2 ^ binaryPower x * (N : ℝ) ^ colorPower x) := by
  have hx := normTest_star x
  rw [normTest, Bool.and_eq_true] at hx
  have hs := sum_squares_le (k := binaryPower x) (m := colorPower x) hN
    (starChoices x ∘ armEquiv) (by decide) hx.1
  rw [← Complex.real_le_real, Complex.ofReal_sum]
  refine le_trans (le_of_eq ?_) (le_trans hs (le_of_eq (by push_cast; rfl)))
  refine Fintype.sum_equiv (armEquiv.symm.arrowCongr (Equiv.refl Bool)) _ _ fun s ↦ ?_
  have hleg : 0 ≤ ∏ a, legWeight N (pattern (sectors x a)) (s a) :=
    prod_nonneg fun _ _ ↦ legWeight_nonneg hN _ _
  rw [weightedVertex, mul_pow, Real.sq_sqrt hleg, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_pow, vertex_real hN]
  simp only [Function.comp_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Equiv.symm_symm, factor_star]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Equiv.prod_comp armEquiv (fun a ↦ (legWeight N (pattern (sectors x a)) (s a) : ℂ))).symm
  · unfold vertex
    refine congrArg (· ^ 2) (sum_congr rfl fun c _ ↦ ?_)
    exact (Equiv.prod_comp armEquiv
      (fun a ↦ LoopPolynomial.value c ((starChoices x a).choose (s a)))).symm

end LGT.DualWeights.Cubical
