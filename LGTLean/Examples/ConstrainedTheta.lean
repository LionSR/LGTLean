/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Poisson summation on the integer vectors of sum zero

Let `P` be a finite set. The variational states of compact QED lead to sums over the integer vectors
`N` on `P` with `Σ_p N_p = 0`, weighted with a Gaussian, and to dual sums over the integer vectors
modulo the constant ones. This file relates them. The quadratic form is diagonal in a frame `v_j` of
the vectors of sum zero (`LGT.ConstrainedTheta.IsFrame`), with positive coefficients `γ_j`. For
every complex vector `ε`

`Σ_{N : ΣN=0} e^{2πi ε·N} e^{-π Σ_j γ_j (v_j·N)²} = C Σ_{M mod 1} e^{-π Σ_j (v_j·(M-ε))² / γ_j}`

with a constant `C > 0` that depends on `γ` only (`LGT.ConstrainedTheta.exists_tsum_high_eq`). The
classes modulo the constant vectors are represented by the vectors that vanish at a chosen point.

The proof needs the Poisson summation formula of Mathlib in one variable only. For equal
coefficients the constraint is an integral over a common shift of `ε`, the sum is a product of
theta functions, and the integral over one period and the sum over the constant vectors combine to
an integral over the line. The average over a Gaussian shift of `ε` along `v_j` then increases
`γ_j`, on both sides.

The two derivatives of the identity along `v_j` are the first and the second moment of `v_j·N`
(`LGT.ConstrainedTheta.exists_moments`): with `y = v_j·(M - ε)`,

`⟨(v_j·N)²⟩ = 1/(2πγ_j) - γ_j⁻² ⟨y²⟩'`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 261–290, where the identity is
taken from the modular transformation of the Riemann theta function by a limit. The statement does
not mention a gauge theory; it is kept here until its form is settled, and then belongs in QICLean.

## Main definitions

* `LGT.ConstrainedTheta.IsFrame` — an orthonormal basis of the vectors of sum zero.
* `LGT.ConstrainedTheta.high`, `LGT.ConstrainedTheta.low` — the terms of the two sums.

## Main results

* `LGT.ConstrainedTheta.exists_tsum_high_eq` — the identity.
* `LGT.ConstrainedTheta.exists_moments` — the identity with its first and second derivatives.
-/

open Complex MeasureTheory Finset
open scoped Real

noncomputable section

namespace LGT

namespace ConstrainedTheta

/-! ### Sums over integer vectors -/

section Pi

variable {P : Type*} [Fintype P]

theorem pi_count_int : Measure.pi (fun _ : P ↦ (Measure.count : Measure ℤ)) = Measure.count := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.pi_singleton]
  simp

/-- A product of summable functions of the components is summable over the integer vectors. -/
theorem summable_prod {f : P → ℤ → ℂ} (hf : ∀ p, Summable (f p)) :
    Summable fun N : P → ℤ ↦ ∏ p, f p (N p) := by
  have h : ∀ p, Integrable (f p) Measure.count := fun p ↦ integrable_count_iff.mpr (hf p).norm
  have h2 := Integrable.fintype_prod h
  rw [pi_count_int] at h2
  exact (integrable_count_iff.mp h2).of_norm

/-- The sum of a product of functions of the components is the product of the sums. -/
theorem tsum_prod {f : P → ℤ → ℂ} (hf : ∀ p, Summable (f p)) :
    ∑' N : P → ℤ, ∏ p, f p (N p) = ∏ p, ∑' n, f p n := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : P ↦ (Measure.count : Measure ℤ)) f
  rw [pi_count_int, integral_countable (integrable_count_iff.mpr (summable_prod hf).norm)] at h
  simp only [integral_countable (integrable_count_iff.mpr (hf _).norm)] at h
  simpa using h

/-- The Gaussian majorant of the sums. -/
theorem summable_majorant {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable fun N : P → ℤ ↦ Real.exp (∑ p, (-a * (N p : ℝ) ^ 2 + B * |(N p : ℝ)|)) := by
  have h1 : Summable fun n : ℤ ↦ ((Real.exp (-a * (n : ℝ) ^ 2 + B * |(n : ℝ)|) : ℝ) : ℂ) := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound (B / (2 * π)) (div_pos ha Real.pi_pos) 0
    refine Complex.summable_ofReal.mpr (h.congr fun n ↦ ?_)
    rw [pow_zero, one_mul]
    congr 1
    have := Real.pi_pos.ne'
    push_cast
    field_simp
    ring
  have h2 := summable_prod (P := P) fun _ ↦ h1
  refine Complex.summable_ofReal.mp (h2.congr fun N ↦ ?_)
  rw [Real.exp_sum]
  push_cast
  rfl

end Pi

/-! ### The two sums -/

variable {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]

/-- The component `v · z` of a complex vector along a real one. -/
def dot (v : P → ℝ) (z : P → ℂ) : ℂ :=
  ∑ p, (v p : ℂ) * z p

theorem dot_add (v : P → ℝ) (z w : P → ℂ) : dot v (z + w) = dot v z + dot v w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_sub (v : P → ℝ) (z w : P → ℂ) : dot v (z - w) = dot v z - dot v w := by
  simp [dot, mul_sub]

theorem dot_smul (v : P → ℝ) (c : ℂ) (z : P → ℂ) : dot v (c • z) = c * dot v z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

theorem dot_intCast (v : P → ℝ) (N : P → ℤ) :
    dot v (fun p ↦ (N p : ℂ)) = ((∑ p, v p * N p : ℝ) : ℂ) := by
  simp [dot]

/-- **An orthonormal basis of the vectors of sum zero.** -/
structure IsFrame (v : J → P → ℝ) : Prop where
  /-- Parseval's identity on the vectors of sum zero. -/
  sum_sq : ∀ x : P → ℝ, ∑ j, (∑ p, v j p * x p) ^ 2 = ∑ p, x p ^ 2 - (∑ p, x p) ^ 2 / Fintype.card P
  /-- The vectors are orthonormal. -/
  orthonormal : ∀ i j, ∑ p, v i p * v j p = if i = j then 1 else 0

/-- The term `e^{2πi ε·N} e^{-π Σ_j γ_j (v_j·N)²}` of the sum over the integer vectors of sum
zero. Source: arXiv:2006.10038v2, `partsum`, lines 226–231. -/
def high (v : J → P → ℝ) (γ : J → ℝ) (ε : P → ℂ) (N : P → ℤ) : ℂ :=
  cexp (2 * π * I * ∑ p, ε p * N p - π * ∑ j, γ j * dot (v j) (fun p ↦ (N p : ℂ)) ^ 2)

/-- The term `e^{-π Σ_j (v_j·(M-ε))²/γ_j}` of the sum over the integer vectors modulo the constant
ones. Source: arXiv:2006.10038v2, lines 275–278. -/
def low (v : J → P → ℝ) (γ : J → ℝ) (ε : P → ℂ) (M : P → ℤ) : ℂ :=
  cexp (-π * ∑ j, dot (v j) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / γ j)

/-- The integer vectors of sum zero. -/
abbrev ZeroSum (P : Type*) [Fintype P] : Type _ :=
  {N : P → ℤ // ∑ p, N p = 0}

/-- The representatives of the integer vectors modulo the constant ones: the vectors that vanish at
the point `p₀`. -/
abbrev Based (p₀ : P) : Type _ :=
  {M : P → ℤ // M p₀ = 0}

variable {v : J → P → ℝ} {γ : J → ℝ}

theorem IsFrame.sum_eq_zero (hv : IsFrame v) (j : J) : ∑ p, v j p = 0 := by
  have h := hv.sum_sq 1
  simp only [Pi.one_apply, mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  have h2 : ∑ j, (∑ p, v j p) ^ 2 = 0 := by
    rw [h]
    rcases eq_or_ne (Fintype.card P : ℝ) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
      ring
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h2 j (mem_univ j))

/-- Parseval's identity for complex vectors. -/
theorem IsFrame.sum_dot_sq (hv : IsFrame v) (z : P → ℂ) :
    ∑ j, dot (v j) z ^ 2 = ∑ p, z p ^ 2 - (∑ p, z p) ^ 2 / Fintype.card P := by
  have h1 := hv.sum_sq fun p ↦ (z p).re
  have h2 := hv.sum_sq fun p ↦ (z p).im
  have h3 := hv.sum_sq fun p ↦ (z p).re + (z p).im
  have hd : ∀ j, dot (v j) z = ((∑ p, v j p * (z p).re : ℝ) : ℂ) +
      ((∑ p, v j p * (z p).im : ℝ) : ℂ) * I := fun j ↦ by
    push_cast
    rw [dot, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by
      conv_lhs => rw [← re_add_im (z p)]
      ring
  have hz : ∑ p, z p = ((∑ p, (z p).re : ℝ) : ℂ) + ((∑ p, (z p).im : ℝ) : ℂ) * I := by
    rw [← re_add_im (∑ p, z p), re_sum, im_sum]
  have hz2 : ∑ p, z p ^ 2 = ((∑ p, (z p).re ^ 2 : ℝ) : ℂ) - ((∑ p, (z p).im ^ 2 : ℝ) : ℂ) +
      ((∑ p, ((z p).re + (z p).im) ^ 2 - ∑ p, (z p).re ^ 2 - ∑ p, (z p).im ^ 2 : ℝ) : ℂ) * I := by
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by
      conv_lhs => rw [← re_add_im (z p)]
      linear_combination (z p).im ^ 2 * I_sq
  have hl : ∑ j, dot (v j) z ^ 2 = ((∑ j, (∑ p, v j p * (z p).re) ^ 2 : ℝ) : ℂ) -
      ((∑ j, (∑ p, v j p * (z p).im) ^ 2 : ℝ) : ℂ) +
      ((∑ j, (∑ p, v j p * ((z p).re + (z p).im)) ^ 2 - ∑ j, (∑ p, v j p * (z p).re) ^ 2 -
        ∑ j, (∑ p, v j p * (z p).im) ^ 2 : ℝ) : ℂ) * I := by
    simp only [mul_add, sum_add_distrib]
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hd]
    push_cast
    linear_combination (∑ p, (v j p : ℂ) * (z p).im) ^ 2 * I_sq
  rw [hl, h1, h2, h3, hz2, hz, sum_add_distrib]
  push_cast
  linear_combination ((∑ p, ((z p).im : ℂ)) ^ 2 / Fintype.card P) * I_sq

/-! ### Summability -/

theorem norm_high_le (hv : IsFrame v) {g R : ℝ} (hg : ∀ j, g ≤ γ j) {ε : P → ℂ}
    (hε : ∀ p, ‖ε p‖ ≤ R) {N : P → ℤ} (hN : ∑ p, N p = 0) :
    ‖high v γ ε N‖ ≤ Real.exp (∑ p, (-(π * g) * (N p : ℝ) ^ 2 + 2 * π * R * |(N p : ℝ)|)) := by
  have h0 : ∑ j, (∑ p, v j p * (N p : ℝ)) ^ 2 = ∑ p, (N p : ℝ) ^ 2 := by
    rw [hv.sum_sq, show ∑ p, (N p : ℝ) = 0 by exact_mod_cast hN]
    simp
  have h1 : g * ∑ p, (N p : ℝ) ^ 2 ≤ ∑ j, γ j * (∑ p, v j p * (N p : ℝ)) ^ 2 := by
    rw [← h0, mul_sum]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hg j) (sq_nonneg _)
  have h2 : (2 * π * I * ∑ p, ε p * N p).re = ∑ p, -(2 * π * ((ε p).im * N p)) := by
    have : ∀ p, (ε p * N p).im = (ε p).im * N p := fun p ↦ by simp
    simp only [sum_neg_distrib, ← mul_sum, ← this, ← im_sum]
    simp [mul_re, mul_im]
  rw [high, norm_exp, Real.exp_le_exp, sub_re, h2]
  simp only [dot_intCast]
  rw [show (π * ∑ j, (γ j : ℂ) * ((∑ p, v j p * N p : ℝ) : ℂ) ^ 2) =
    ((π * ∑ j, γ j * (∑ p, v j p * N p) ^ 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re, sum_add_distrib,
    ← mul_sum]
  have h3 : ∑ p, -(2 * π * ((ε p).im * N p)) ≤ ∑ p, 2 * π * R * |(N p : ℝ)| := by
    refine sum_le_sum fun p _ ↦ ?_
    have h4 := (neg_abs_le ((ε p).im * N p))
    rw [abs_mul] at h4
    have h5 : |(ε p).im| * |(N p : ℝ)| ≤ R * |(N p : ℝ)| :=
      mul_le_mul_of_nonneg_right ((abs_im_le_norm _).trans (hε p)) (abs_nonneg _)
    nlinarith [Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

theorem norm_low_le (hv : IsFrame v) {g G E : ℝ} (hg0 : 0 < g) (hg : ∀ j, g ≤ γ j)
    (hG : ∀ j, γ j ≤ G) {ε : P → ℂ} (hε : ∀ j, ‖dot (v j) ε‖ ≤ E) {p₀ : P} {M : P → ℤ}
    (hM : M p₀ = 0) :
    ‖low v γ ε M‖ ≤ Real.exp (Fintype.card J * (3 * π * E ^ 2 / g)) *
      Real.exp (∑ p, (-(π / (2 * G * Fintype.card P)) * (M p : ℝ) ^ 2 + 0 * |(M p : ℝ)|)) := by
  classical
  have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  set n : ℝ := (Fintype.card P : ℝ) with hn'
  -- the quadratic form is bounded below on the representatives
  have h0 : (∑ p, (M p : ℝ) ^ 2) / n ≤ ∑ j, (∑ p, v j p * (M p : ℝ)) ^ 2 := by
    rw [hv.sum_sq, ← hn', div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    have h1 : (∑ p, (M p : ℝ)) ^ 2 ≤ (n - 1) * ∑ p, (M p : ℝ) ^ 2 := by
      have h2 : ∑ p, (M p : ℝ) = ∑ p ∈ univ.erase p₀, (M p : ℝ) := by
        rw [← add_sum_erase _ _ (mem_univ p₀), hM]; simp
      have h3 : ∑ p, (M p : ℝ) ^ 2 = ∑ p ∈ univ.erase p₀, (M p : ℝ) ^ 2 := by
        rw [← add_sum_erase _ _ (mem_univ p₀), hM]; simp
      have h4 := sq_sum_le_card_mul_sum_sq (s := univ.erase p₀) (f := fun p ↦ (M p : ℝ))
      rw [card_erase_of_mem (mem_univ p₀), card_univ,
        Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨p₀⟩)] at h4
      rwa [h2, h3]
    linarith
  have hj : ∀ j, (∑ p, v j p * (M p : ℝ)) ^ 2 / (2 * G) - 3 * E ^ 2 / g ≤
      (dot (v j) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / γ j).re := fun j ↦ by
    have hγ : 0 < γ j := hg0.trans_le (hg j)
    have hG0 : 0 < G := hγ.trans_le (hG j)
    have h1 : dot (v j) (fun p ↦ (M p : ℂ) - ε p) =
        ((∑ p, v j p * (M p : ℝ) : ℝ) : ℂ) - dot (v j) ε := by
      rw [← dot_intCast, ← dot_sub]; rfl
    rw [h1, div_ofReal_re]
    set m := ∑ p, v j p * (M p : ℝ)
    set e := dot (v j) ε
    have h2 : m ^ 2 / 2 - 3 * E ^ 2 ≤ (((m : ℂ) - e) ^ 2).re := by
      have h3 : (((m : ℂ) - e) ^ 2).re = (m - e.re) ^ 2 - e.im ^ 2 := by
        rw [sq, mul_re]; simp; ring
      have h4 : e.re ^ 2 + e.im ^ 2 ≤ E ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hε j) 2
        rw [Complex.sq_norm, normSq_apply] at this
        nlinarith
      rw [h3]
      nlinarith [sq_nonneg (m - 2 * e.re), sq_nonneg e.im, sq_nonneg e.re]
    calc _ ≤ m ^ 2 / 2 / γ j - 3 * E ^ 2 / γ j := by
          refine sub_le_sub ?_ (div_le_div_of_nonneg_left (by positivity) hg0 (hg j))
          rw [← div_div]
          exact div_le_div_of_nonneg_left (by positivity) hγ (hG j)
      _ = (m ^ 2 / 2 - 3 * E ^ 2) / γ j := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hγ.le
  rw [low, norm_exp, ← Real.exp_add, Real.exp_le_exp, neg_mul, neg_re, re_ofReal_mul, re_sum]
  have h5 := sum_le_sum fun j (_ : j ∈ univ) ↦ hj j
  rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at h5
  simp only [zero_mul, add_zero, ← mul_sum]
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · have h6 : ∑ p, (M p : ℝ) ^ 2 = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun p _ ↦ sq_nonneg _)
      have h7 := h0
      rw [Fintype.sum_empty (ι := J), div_le_iff₀ hn, zero_mul] at h7
      exact h7
    rw [h6]
    simp
  · have hG0 : 0 < G := hg0.trans_le ((hg j₀).trans (hG j₀))
    have h6 : (∑ p, (M p : ℝ) ^ 2) / n / (2 * G) ≤
        (∑ j, (∑ p, v j p * (M p : ℝ)) ^ 2) / (2 * G) :=
      div_le_div_of_nonneg_right h0 (by positivity)
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (by linarith [h5] : _ ≤
      ∑ j, (dot (v j) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / γ j).re +
        Fintype.card J * (3 * E ^ 2 / g))) Real.pi_pos.le
    have h8 : π * ((∑ p, (M p : ℝ) ^ 2) / n / (2 * G)) =
        π / (2 * G * n) * ∑ p, (M p : ℝ) ^ 2 := by
      field_simp
    rw [h8, mul_add] at h7
    have h9 : π * ((Fintype.card J : ℝ) * (3 * E ^ 2 / g)) =
        Fintype.card J * (3 * π * E ^ 2 / g) := by ring
    linarith

omit [Fintype J] [DecidableEq J] in
theorem exists_pos_forall_le [Finite J] (hγ : ∀ j, 0 < γ j) : ∃ g, 0 < g ∧ ∀ j, g ≤ γ j := by
  have := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨1, one_pos, fun j ↦ hJ.elim j⟩
  · obtain ⟨j, -, hj⟩ := exists_min_image univ γ univ_nonempty
    exact ⟨γ j, hγ j, fun i ↦ hj i (mem_univ i)⟩

omit [DecidableEq J] in
theorem le_sum_of_pos (hγ : ∀ j, 0 < γ j) (j : J) : γ j ≤ ∑ i, γ i :=
  single_le_sum (f := γ) (fun i _ ↦ (hγ i).le) (mem_univ j)

theorem summable_high (hv : IsFrame v) (hγ : ∀ j, 0 < γ j) (ε : P → ℂ) :
    Summable fun N : ZeroSum P ↦ high v γ ε N := by
  obtain ⟨g, hg0, hg⟩ := exists_pos_forall_le hγ
  exact Summable.of_norm_bounded ((summable_majorant (mul_pos Real.pi_pos hg0) _).subtype _)
    fun N ↦ norm_high_le hv hg (R := ∑ p, ‖ε p‖)
      (fun p ↦ single_le_sum (f := fun p ↦ ‖ε p‖) (fun _ _ ↦ norm_nonneg _) (mem_univ p)) N.property

theorem summable_low (hv : IsFrame v) (hγ : ∀ j, 0 < γ j) (ε : P → ℂ) (p₀ : P) :
    Summable fun M : Based p₀ ↦ low v γ ε M := by
  obtain ⟨g, hg0, hg⟩ := exists_pos_forall_le hγ
  have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  have hG : 0 < ∑ j, γ j + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun j _ ↦ (hγ j).le) one_pos
  have h := (summable_majorant (P := P) (a := π / (2 * (∑ j, γ j + 1) * Fintype.card P))
    (by positivity) 0).subtype (fun M : P → ℤ ↦ M p₀ = 0)
  exact Summable.of_norm_bounded (h.mul_left _) fun M ↦ norm_low_le hv hg0 hg
    (fun j ↦ (le_sum_of_pos hγ j).trans (le_add_of_nonneg_right zero_le_one))
    (E := ∑ j, ‖dot (v j) ε‖)
    (fun j ↦ single_le_sum (f := fun j ↦ ‖dot (v j) ε‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ j)) M.property

/-! ### A Gaussian shift along one vector of the frame -/

theorem ofReal_sqrt_eq_cpow {a : ℝ} (ha : 0 ≤ a) : ((√a : ℝ) : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow ha]
  push_cast
  rfl

theorem integral_gaussian_shift {δ : ℝ} (hδ : 0 < δ) (x : ℂ) :
    ∫ s : ℝ, cexp (-(π / δ : ℝ) * s ^ 2 + 2 * π * I * x * s + 0) =
      (√δ : ℝ) * cexp (-π * δ * x ^ 2) := by
  have hπ := Real.pi_pos
  have h1 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have h2 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  rw [integral_cexp_quadratic (by rw [neg_re, ofReal_re]; exact neg_neg_of_pos (by positivity)),
    ofReal_sqrt_eq_cpow hδ.le]
  congr 2
  · push_cast
    field_simp
  · push_cast
    field_simp
    linear_combination (4 * π * δ * x ^ 2) * I_sq

theorem integral_gaussian_shift_low {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (y : ℂ) :
    ∫ s : ℝ, cexp (-(π / δ + π / γ : ℝ) * s ^ 2 + 2 * π * y / γ * s + 0) =
      (√(δ * γ / (γ + δ)) : ℝ) * cexp (π * δ / (γ * (γ + δ)) * y ^ 2) := by
  have hπ := Real.pi_pos
  have h1 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have h2 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  have h3 : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have h4 : (γ + δ : ℂ) ≠ 0 := by exact_mod_cast (add_pos hγ hδ).ne'
  have h5 : (δ + γ : ℂ) ≠ 0 := by rwa [add_comm]
  rw [integral_cexp_quadratic (by rw [neg_re, ofReal_re]; exact neg_neg_of_pos (by positivity)),
    ofReal_sqrt_eq_cpow (by positivity)]
  congr 2
  · push_cast
    field_simp
  · push_cast
    field_simp
    ring

/-- The two sums agree up to a constant that does not depend on `ε`. -/
def Dual (v : J → P → ℝ) (p₀ : P) (γ : J → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : P → ℂ,
    ∑' N : ZeroSum P, high v γ ε N = C * ∑' M : Based p₀, low v γ ε M

theorem dot_frame (hv : IsFrame v) (i j : J) :
    dot (v i) (fun p ↦ (v j p : ℂ)) = if i = j then 1 else 0 := by
  have h := hv.orthonormal i j
  rw [dot]
  split_ifs at h ⊢ <;> exact_mod_cast h

omit [DecidableEq J] in
theorem high_shift (j : J) (γ : J → ℝ) (ε : P → ℂ) (s : ℂ) (N : P → ℤ) :
    high v γ (ε + s • fun p ↦ (v j p : ℂ)) N =
      high v γ ε N * cexp (2 * π * I * dot (v j) (fun p ↦ (N p : ℂ)) * s) := by
  rw [high, high, ← Complex.exp_add]
  congr 1
  have h : ∑ p, (ε + s • fun p ↦ (v j p : ℂ)) p * N p =
      ∑ p, ε p * N p + dot (v j) (fun p ↦ (N p : ℂ)) * s := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, dot, sum_mul]
    congr 1
    exact sum_congr rfl fun p _ ↦ by ring
  rw [h]
  ring

theorem dot_shift (hv : IsFrame v) (i j : J) (ε : P → ℂ) (s : ℂ) (M : P → ℤ) :
    dot (v i) (fun p ↦ (M p : ℂ) - (ε + s • fun p ↦ (v j p : ℂ)) p) =
      dot (v i) (fun p ↦ (M p : ℂ) - ε p) - if i = j then s else 0 := by
  have h : (fun p ↦ (M p : ℂ) - (ε + s • fun p ↦ (v j p : ℂ)) p) =
      (fun p ↦ (M p : ℂ) - ε p) - s • fun p ↦ (v j p : ℂ) := by
    funext p
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [h, dot_sub, dot_smul, dot_frame hv]
  split_ifs <;> simp

theorem low_shift (hv : IsFrame v) (j : J) (γ : J → ℝ) (ε : P → ℂ) (s : ℂ) (M : P → ℤ) :
    low v γ (ε + s • fun p ↦ (v j p : ℂ)) M = low v γ ε M *
      cexp (-π / γ j * ((dot (v j) (fun p ↦ (M p : ℂ) - ε p) - s) ^ 2 -
        dot (v j) (fun p ↦ (M p : ℂ) - ε p) ^ 2)) := by
  rw [low, low, ← Complex.exp_add]
  congr 1
  simp only [dot_shift hv]
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have h : ∀ i ∈ univ.erase j, (dot (v i) (fun p ↦ (M p : ℂ) - ε p) - if i = j then s else 0) ^ 2 /
      γ i = dot (v i) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / γ i := fun i hi ↦ by
    rw [ite_eq_right (ne_of_mem_erase hi), sub_zero]
  rw [sum_congr rfl h, ite_eq_left rfl]
  ring

theorem high_update (j : J) (γ : J → ℝ) (δ : ℝ) (ε : P → ℂ) (N : P → ℤ) :
    high v (Function.update γ j (γ j + δ)) ε N =
      high v γ ε N * cexp (-π * δ * dot (v j) (fun p ↦ (N p : ℂ)) ^ 2) := by
  rw [high, high, ← Complex.exp_add]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have h : ∀ i ∈ univ.erase j, (Function.update γ j (γ j + δ) i : ℂ) *
      dot (v i) (fun p ↦ (N p : ℂ)) ^ 2 = γ i * dot (v i) (fun p ↦ (N p : ℂ)) ^ 2 := fun i hi ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [sum_congr rfl h, Function.update_self]
  push_cast
  ring

theorem low_update (j : J) (hγ : γ j ≠ 0) {δ : ℝ} (hδ : γ j + δ ≠ 0) (ε : P → ℂ) (M : P → ℤ) :
    low v (Function.update γ j (γ j + δ)) ε M = low v γ ε M *
      cexp (π * δ / (γ j * (γ j + δ)) * dot (v j) (fun p ↦ (M p : ℂ) - ε p) ^ 2) := by
  rw [low, low, ← Complex.exp_add]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have h : ∀ i ∈ univ.erase j, dot (v i) (fun p ↦ (M p : ℂ) - ε p) ^ 2 /
      (Function.update γ j (γ j + δ) i : ℂ) = dot (v i) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / γ i :=
    fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [sum_congr rfl h, Function.update_self]
  have h1 : (γ j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have h2 : (γ j + δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  push_cast
  field_simp
  ring

theorem norm_cexp_quadratic (b : ℝ) (c : ℂ) (s : ℝ) :
    ‖cexp (-(b : ℂ) * s ^ 2 + c * s + 0)‖ = ‖cexp (-(b : ℂ) * s ^ 2 + (c.re : ℂ) * s + 0)‖ := by
  rw [norm_exp, norm_exp]
  simp [← ofReal_pow]

/-- The integral of the norm of a Gaussian with complex linear term. -/
theorem integral_norm_cexp_quadratic (b : ℝ) (c : ℂ) :
    ∫ s : ℝ, ‖cexp (-(b : ℂ) * s ^ 2 + c * s + 0)‖ =
      ‖∫ s : ℝ, cexp (-(b : ℂ) * s ^ 2 + (c.re : ℂ) * s + 0)‖ := by
  have h : ∀ s : ℝ, cexp (-(b : ℂ) * s ^ 2 + (c.re : ℂ) * s + 0) =
      ((Real.exp (-b * s ^ 2 + c.re * s) : ℝ) : ℂ) := fun s ↦ by push_cast; rw [add_zero]
  simp only [norm_cexp_quadratic b c, h, norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [integral_complex_ofReal, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun s ↦ (Real.exp_pos _).le)]

/-- **The Gaussian average over a shift along `v_j`** increases `γ_j`. -/
theorem Dual.update (hv : IsFrame v) (hγ : ∀ j, 0 < γ j) {p₀ : P} (h : Dual v p₀ γ) (j : J) {δ : ℝ}
    (hδ : 0 < δ) : Dual v p₀ (Function.update γ j (γ j + δ)) := by
  obtain ⟨C, hC, h⟩ := h
  have hπ := Real.pi_pos
  have hγj := hγ j
  set γ' := Function.update γ j (γ j + δ) with hγ'
  have hγ'0 : ∀ i, 0 < γ' i := fun i ↦ by
    rw [hγ', Function.update_apply]
    split_ifs
    exacts [by positivity, hγ i]
  refine ⟨C * √(δ * γ j / (γ j + δ)) / √δ, by positivity, fun ε ↦ ?_⟩
  let w : ℝ → P → ℂ := fun s ↦ ε + (s : ℂ) • fun p ↦ (v j p : ℂ)
  -- the terms, multiplied by the Gaussian of the shift
  have hh : ∀ (N : P → ℤ) (s : ℝ), cexp (-(π / δ : ℝ) * s ^ 2) * high v γ (w s) N =
      high v γ ε N * cexp (-(π / δ : ℝ) * s ^ 2 +
        2 * π * I * dot (v j) (fun p ↦ (N p : ℂ)) * s + 0) := fun N s ↦ by
    rw [high_shift, mul_left_comm, ← Complex.exp_add, add_zero]
  have hl : ∀ (M : P → ℤ) (s : ℝ), cexp (-(π / δ : ℝ) * s ^ 2) * low v γ (w s) M =
      low v γ ε M * cexp (-(π / δ + π / γ j : ℝ) * s ^ 2 +
        2 * π * dot (v j) (fun p ↦ (M p : ℂ) - ε p) / γ j * s + 0) := fun M s ↦ by
    rw [low_shift hv, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hb : ∀ {b : ℝ}, 0 < b → (-(b : ℂ)).re < 0 := fun hb ↦ by
    rw [neg_re, ofReal_re]; exact neg_neg_of_pos hb
  have hH : ∫ s : ℝ, cexp (-(π / δ : ℝ) * s ^ 2) * ∑' N : ZeroSum P, high v γ (w s) N =
      (√δ : ℝ) * ∑' N : ZeroSum P, high v γ' ε N := by
    simp only [← tsum_mul_left, hh]
    rw [← integral_tsum_of_summable_integral_norm]
    · refine tsum_congr fun N ↦ ?_
      rw [integral_const_mul, integral_gaussian_shift hδ, hγ', high_update]
      ring
    · exact fun N ↦ (integrable_cexp_quadratic' (hb (by positivity)) _ _).const_mul _
    · refine ((summable_high hv hγ ε).norm.mul_right (√δ)).congr fun N ↦ ?_
      simp only [norm_mul, integral_const_mul]
      rw [integral_norm_cexp_quadratic]
      have h1 : (2 * π * I * dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ))).re = 0 := by
        rw [dot_intCast]
        simp
      have h2 := integral_gaussian_shift hδ 0
      simp only [mul_zero, zero_mul, zero_pow two_ne_zero, Complex.exp_zero, mul_one] at h2
      rw [h1, ofReal_zero]
      simp only [zero_mul]
      rw [h2, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hL : ∫ s : ℝ, cexp (-(π / δ : ℝ) * s ^ 2) * ∑' M : Based p₀, low v γ (w s) M =
      (√(δ * γ j / (γ j + δ)) : ℝ) * ∑' M : Based p₀, low v γ' ε M := by
    simp only [← tsum_mul_left, hl]
    rw [← integral_tsum_of_summable_integral_norm]
    · refine tsum_congr fun M ↦ ?_
      rw [integral_const_mul, integral_gaussian_shift_low hγj hδ, hγ',
        low_update j hγj.ne' (by positivity)]
      ring
    · exact fun M ↦ (integrable_cexp_quadratic' (hb (by positivity)) _ _).const_mul _
    · refine ((summable_low hv hγ'0 ε p₀).norm.mul_right
        (√(δ * γ j / (γ j + δ)) * Real.exp (π * δ / (γ j * (γ j + δ)) *
          (dot (v j) ε).im ^ 2))).congr fun M ↦ ?_
      simp only [norm_mul, integral_const_mul]
      rw [integral_norm_cexp_quadratic]
      set y := dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p) with hy
      have h1 : (2 * π * y / γ j).re = 2 * π * y.re / γ j := by
        rw [show 2 * π * y / γ j = ((2 * π / γ j : ℝ) : ℂ) * y by push_cast; ring, re_ofReal_mul]
        ring
      have h2 : y.im = -(dot (v j) ε).im := by
        have h3 : y = dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ)) - dot (v j) ε := by
          rw [hy, ← dot_sub]; rfl
        rw [h3, dot_intCast]
        simp
      have h3 := integral_gaussian_shift_low hγj hδ (y.re : ℂ)
      rw [h1, show ((2 * π * y.re / γ j : ℝ) : ℂ) = 2 * π * (y.re : ℂ) / γ j by push_cast; rfl, h3,
        hγ', low_update j hγj.ne' (by positivity), norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), ← hy, norm_exp, norm_exp]
      have h4 : (π * δ / (γ j * (γ j + δ)) * y ^ 2 : ℂ) =
          ((π * δ / (γ j * (γ j + δ)) : ℝ) : ℂ) * y ^ 2 := by push_cast; rfl
      have h5 : (π * δ / (γ j * (γ j + δ)) * (y.re : ℂ) ^ 2 : ℂ) =
          ((π * δ / (γ j * (γ j + δ)) * y.re ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h4, h5, re_ofReal_mul, ofReal_re]
      have h6 : y.re ^ 2 = (y ^ 2).re + (dot (v j) ε).im ^ 2 := by
        rw [sq y, mul_re, h2]
        ring
      rw [h6, mul_add (π * δ / (γ j * (γ j + δ))), Real.exp_add]
      ring
  have hfin : (√δ : ℝ) * ∑' N : ZeroSum P, high v γ' ε N =
      C * ((√(δ * γ j / (γ j + δ)) : ℝ) * ∑' M : Based p₀, low v γ' ε M) := by
    rw [← hH, ← hL, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [h (w s)]
    ring
  have h0 : ((√δ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne'
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm, hfin]
  ring

/-! ### Equal coefficients -/

theorem integral_exp_two_pi_int (S : ℤ) :
    ∫ φ in (0 : ℝ)..1, cexp (2 * π * I * S * φ) = if S = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : 2 * π * I * S ≠ 0 := by simp [Real.pi_ne_zero, h]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * S * (1 : ℝ)) = 1 := by
      rw [ofReal_one, mul_one, mul_comm]
      exact exp_int_mul_two_pi_mul_I S
    rw [h1]
    simp

/-- A real upper bound for a Gaussian with a complex center. -/
theorem norm_cexp_neg_sq_le {g : ℝ} (hg : 0 < g) (m : ℝ) {e : ℂ} {E : ℝ} (he : ‖e‖ ≤ E) :
    ‖cexp (-π / g * (m - e) ^ 2)‖ ≤ Real.exp (3 * π * E ^ 2 / g) *
      Real.exp (-(π / (2 * g)) * m ^ 2 + 0 * |m|) := by
  have h3 : (((m : ℂ) - e) ^ 2).re = (m - e.re) ^ 2 - e.im ^ 2 := by
    rw [sq, mul_re]; simp; ring
  have h4 : e.re ^ 2 + e.im ^ 2 ≤ E ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [Complex.sq_norm, normSq_apply] at this
    nlinarith
  rw [show (-π / g * (m - e) ^ 2 : ℂ) = ((-π / g : ℝ) : ℂ) * (m - e) ^ 2 by push_cast; ring,
    norm_exp, re_ofReal_mul, h3, ← Real.exp_add, Real.exp_le_exp]
  have h5 : m ^ 2 / 2 - 3 * E ^ 2 ≤ (m - e.re) ^ 2 - e.im ^ 2 := by
    nlinarith [sq_nonneg (m - 2 * e.re), sq_nonneg e.im, sq_nonneg e.re]
  have h6 := mul_le_mul_of_nonneg_left h5 (div_pos Real.pi_pos hg).le
  calc _ = -(π / g * ((m - e.re) ^ 2 - e.im ^ 2)) := by ring
    _ ≤ -(π / g * (m ^ 2 / 2 - 3 * E ^ 2)) := neg_le_neg h6
    _ = _ := by field_simp; ring

/-- The integer vectors are the representatives plus the constant vectors. -/
def basedEquiv (p₀ : P) : Based p₀ × ℤ ≃ (P → ℤ) where
  toFun x p := x.1.val p - x.2
  invFun M := (⟨fun p ↦ M p - M p₀, sub_self _⟩, -M p₀)
  left_inv x := by
    refine Prod.ext (Subtype.ext (funext fun p ↦ ?_)) ?_ <;> simp [x.1.property]
  right_inv M := by
    funext p
    simp

/-- For equal coefficients the terms of the first sum are products over the points. -/
theorem high_const (hv : IsFrame v) (g : ℝ) (ε : P → ℂ) {N : P → ℤ} (hN : ∑ p, N p = 0) :
    high v (fun _ ↦ g) ε N = ∏ p, cexp (-π * g * N p ^ 2 + 2 * π * (I * ε p) * N p) := by
  rw [high, ← Complex.exp_sum, ← mul_sum, hv.sum_dot_sq,
    show ∑ p, (N p : ℂ) = 0 by exact_mod_cast hN, sum_add_distrib]
  congr 1
  rw [zero_pow two_ne_zero, zero_div, sub_zero, mul_sum, mul_sum, mul_sum, sub_eq_neg_add,
    ← sum_neg_distrib]
  congr 1 <;> exact sum_congr rfl fun p _ ↦ by ring

theorem summable_theta {g : ℝ} (hg : 0 < g) (b : ℂ) :
    Summable fun n : ℤ ↦ cexp (-π * g * n ^ 2 + 2 * π * b * n) := by
  have h := summable_majorant (P := Unit) (mul_pos Real.pi_pos hg) (2 * π * ‖b‖)
  have h' := (Equiv.funUnique Unit ℤ).symm.summable_iff.mpr h
  refine .of_norm_bounded h' fun n ↦ ?_
  simp only [Function.comp_apply, univ_unique, sum_singleton, Equiv.funUnique_symm_apply,
    uniqueElim_const]
  rw [norm_exp, Real.exp_le_exp]
  have h2 : (-π * g * n ^ 2 + 2 * π * b * n : ℂ).re = -(π * g) * n ^ 2 + 2 * π * (b.re * n) := by
    rw [show (-π * g * n ^ 2 + 2 * π * b * n : ℂ) = ((-(π * g) * n ^ 2 : ℝ) : ℂ) +
      ((2 * π * n : ℝ) : ℂ) * b by push_cast; ring, add_re, ofReal_re, re_ofReal_mul]
    ring
  rw [h2, add_le_add_iff_left, mul_assoc (2 * π)]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_re_le_norm b) (abs_nonneg _)

theorem summable_theta_dual {g : ℝ} (hg : 0 < g) (e : ℂ) :
    Summable fun n : ℤ ↦ cexp (-π / g * (n - e) ^ 2) := by
  have h := summable_majorant (P := Unit) (a := π / (2 * g)) (by positivity) 0
  have h' := (Equiv.funUnique Unit ℤ).symm.summable_iff.mpr h
  refine .of_norm_bounded (h'.mul_left (Real.exp (3 * π * ‖e‖ ^ 2 / g))) fun n ↦ ?_
  simp only [Function.comp_apply, univ_unique, sum_singleton, Equiv.funUnique_symm_apply,
    uniqueElim_const]
  exact_mod_cast norm_cexp_neg_sq_le hg n (le_refl ‖e‖)

/-- The Poisson summation formula at one point. -/
theorem tsum_theta {g : ℝ} (hg : 0 < g) (e : ℂ) :
    ∑' n : ℤ, cexp (-π * g * n ^ 2 + 2 * π * (I * e) * n) =
      ((1 / √g : ℝ) : ℂ) * ∑' n : ℤ, cexp (-π / g * (n - e) ^ 2) := by
  rw [Complex.tsum_exp_neg_quadratic (by simpa using hg), ofReal_div, ofReal_one,
    ofReal_sqrt_eq_cpow hg.le]
  have h : ∀ n : ℤ, (n : ℂ) + I * (I * e) = n - e := fun n ↦ by
    rw [← mul_assoc I, I_mul_I, neg_one_mul, sub_eq_add_neg]
  simp only [h]

/-- The factor of a common shift `φ` of `ε`. -/
theorem prod_mul_shift (g : ℝ) (ε : P → ℂ) (φ : ℝ) (N : P → ℤ) :
    (∏ p, cexp (-π * g * N p ^ 2 + 2 * π * (I * ε p) * N p)) *
      cexp (2 * π * I * (∑ p, N p : ℤ) * φ) =
        ∏ p, cexp (-π * g * N p ^ 2 + 2 * π * (I * (ε p + φ)) * N p) := by
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by ring

/-- The Poisson summation formula at every point, for a common shift `φ` of `ε`. -/
theorem tsum_prod_shift {g : ℝ} (hg : 0 < g) (ε : P → ℂ) (φ : ℝ) :
    ∑' N : P → ℤ, (∏ p, cexp (-π * g * N p ^ 2 + 2 * π * (I * ε p) * N p)) *
        cexp (2 * π * I * (∑ p, N p : ℤ) * φ) =
      ((1 / √g : ℝ) : ℂ) ^ Fintype.card P *
        ∑' M : P → ℤ, ∏ p, cexp (-π / g * (M p - (ε p + φ)) ^ 2) := by
  have h1 := tsum_prod (f := fun p n ↦ cexp (-π * g * n ^ 2 + 2 * π * (I * (ε p + φ)) * n))
    fun p ↦ summable_theta hg (I * (ε p + φ))
  have h2 := tsum_prod (f := fun p n ↦ cexp (-π / g * (n - (ε p + φ)) ^ 2))
    fun p ↦ summable_theta_dual hg (ε p + φ)
  rw [tsum_congr (prod_mul_shift g ε φ), h1, h2, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ ↦ tsum_theta hg _

/-- The integral over a shift imposes the constraint. -/
theorem integral_tsum_shift {a : (P → ℤ) → ℂ} (ha : Summable a) :
    ∫ φ in (0 : ℝ)..1, ∑' N : P → ℤ, a N * cexp (2 * π * I * (∑ p, N p : ℤ) * φ) =
      ∑' N : ZeroSum P, a N := by
  have hn : ∀ (S : ℤ) (φ : ℝ), ‖cexp (2 * π * I * S * φ)‖ = 1 := fun S φ ↦ by
    rw [show (2 * π * I * S * φ : ℂ) = ((2 * π * S * φ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hc : ∀ (S : ℤ), Continuous fun φ : ℝ ↦ cexp (2 * π * I * S * φ) := fun S ↦ by fun_prop
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm]
  · have h1 : ∀ N : P → ℤ, ∫ φ in Set.Ioc (0 : ℝ) 1, a N * cexp (2 * π * I * (∑ p, N p : ℤ) * φ) =
        Set.indicator {N : P → ℤ | ∑ p, N p = 0} a N := fun N ↦ by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
        integral_exp_two_pi_int, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rw [tsum_congr h1]
    exact (tsum_subtype {N : P → ℤ | ∑ p, N p = 0} a).symm
  · exact fun N ↦ ((hc _).integrableOn_Ioc).const_mul _
  · refine ha.norm.congr fun N ↦ ?_
    simp only [norm_mul, hn, mul_one, integral_const]
    simp

/-- The integral over the shift and the sum over the constant vectors combine to a Gaussian
integral over the line. -/
theorem integral_shift_low (hv : IsFrame v) (p₀ : P) {g : ℝ} (hg : 0 < g) (ε : P → ℂ) :
    ∫ φ in (0 : ℝ)..1, ∑' M : P → ℤ, ∏ p, cexp (-π / g * (M p - (ε p + φ)) ^ 2) =
      (√(g / Fintype.card P) : ℝ) * ∑' M : Based p₀, low v (fun _ ↦ g) ε M := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  set n : ℝ := (Fintype.card P : ℝ) with hn'
  let U : (P → ℤ) → ℝ → ℂ := fun M φ ↦ ∏ p, cexp (-π / g * (M p - (ε p + φ)) ^ 2)
  have hU : ∀ M φ, U M φ = cexp (-(π * n / g : ℝ) * φ ^ 2 +
      2 * π / g * (∑ p, (M p - ε p)) * φ + -π / g * ∑ p, (M p - ε p) ^ 2) := fun M φ ↦ by
    simp only [U, ← Complex.exp_sum]
    congr 1
    have h : ∀ p, -π / g * (M p - (ε p + φ)) ^ 2 = (-π / g * φ ^ 2 : ℂ) +
        2 * π / g * φ * (M p - ε p) + -π / g * (M p - ε p) ^ 2 := fun p ↦ by ring
    simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [hn']
    push_cast
    ring
  have hb : (-((π * n / g : ℝ) : ℂ)).re < 0 := by
    rw [neg_re, ofReal_re]; exact neg_neg_of_pos (by positivity)
  have hUi : ∀ M, Integrable (U M) := fun M ↦ by
    rw [funext (hU M)]
    exact integrable_cexp_quadratic' hb _ _
  have hUc : ∀ M, Continuous (U M) := fun M ↦ by simp only [U]; fun_prop
  have hint : ∀ M : P → ℤ, ∫ φ, U M φ = (√(g / n) : ℝ) * low v (fun _ ↦ g) ε M := fun M ↦ by
    have h1 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
    have h2 : (g : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg.ne'
    have h3 : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
    simp only [hU]
    rw [integral_cexp_quadratic hb, ofReal_sqrt_eq_cpow (by positivity), low, ← sum_div,
      hv.sum_dot_sq]
    rw [show (Fintype.card P : ℂ) = n by rw [hn']; push_cast; rfl]
    congr 2
    · push_cast
      field_simp
    · push_cast
      field_simp
      ring
  have hshift : ∀ (x : Based p₀ × ℤ) (φ : ℝ),
      U (basedEquiv p₀ x) φ = U x.1 (φ + x.2) := fun x φ ↦ by
    simp only [U, basedEquiv, Equiv.coe_fn_mk]
    refine prod_congr rfl fun p _ ↦ ?_
    push_cast
    ring_nf
  have hsum : Summable fun M : P → ℤ ↦ ∫ φ in Set.Ioc (0 : ℝ) 1, ‖U M φ‖ := by
    let E : ℝ := ∑ p, ‖ε p‖ + 1
    refine .of_nonneg_of_le (fun M ↦ integral_nonneg fun φ ↦ norm_nonneg _) (fun M ↦ ?_)
      ((summable_majorant (P := P) (a := π / (2 * g)) (by positivity) 0).mul_left
        (Real.exp (3 * π * E ^ 2 / g) ^ Fintype.card P))
    have hle : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, ‖U M φ‖ ≤ Real.exp (3 * π * E ^ 2 / g) ^ Fintype.card P *
        Real.exp (∑ p, (-(π / (2 * g)) * (M p : ℝ) ^ 2 + 0 * |(M p : ℝ)|)) := fun φ hφ ↦ by
      simp only [U]
      rw [norm_prod, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
      have he : ‖ε p + φ‖ ≤ E := by
        refine (norm_add_le _ _).trans (add_le_add (single_le_sum (f := fun p ↦ ‖ε p‖)
          (fun _ _ ↦ norm_nonneg _) (mem_univ p)) ?_)
        rw [norm_real, Real.norm_eq_abs, abs_of_pos hφ.1]
        exact hφ.2
      exact_mod_cast norm_cexp_neg_sq_le hg (M p) he
    refine (setIntegral_mono_on ((hUc M).norm.integrableOn_Ioc) (integrableOn_const (by simp))
      measurableSet_Ioc hle).trans ?_
    simp
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm
    (fun M ↦ (hUc M).integrableOn_Ioc) hsum, ← (basedEquiv p₀).tsum_eq]
  have hs2 : Summable fun M : P → ℤ ↦ ∫ φ in Set.Ioc (0 : ℝ) 1, U M φ :=
    .of_norm_bounded hsum fun M ↦ norm_integral_le_integral_norm _
  have hs3 := ((basedEquiv p₀).summable_iff.mpr hs2).tsum_prod
  simp only [Function.comp_apply] at hs3
  rw [hs3, ← tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  rw [← hint, ← (hUi M).hasSum_intervalIntegral_comp_add_int.tsum_eq]
  refine tsum_congr fun c ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (.of_forall fun φ ↦ hshift (M, c) φ)

/-- **The identity for equal coefficients.** The constraint is an integral over a common shift of
`ε`. -/
theorem dual_const (hv : IsFrame v) (p₀ : P) {g : ℝ} (hg : 0 < g) : Dual v p₀ fun _ : J ↦ g := by
  have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  refine ⟨(1 / √g) ^ Fintype.card P * √(g / Fintype.card P), by positivity, fun ε ↦ ?_⟩
  rw [ofReal_mul, mul_assoc, ← integral_shift_low hv p₀ hg ε, ofReal_pow,
    ← intervalIntegral.integral_const_mul,
    tsum_congr fun N : ZeroSum P ↦ high_const hv g ε N.property,
    ← integral_tsum_shift (summable_prod fun p ↦ summable_theta hg (I * ε p))]
  exact intervalIntegral.integral_congr fun φ _ ↦ tsum_prod_shift hg ε φ

/-- **Poisson summation on the integer vectors of sum zero**: for a quadratic form that is diagonal
in the frame `v` with positive coefficients `γ_j` there is a constant `C > 0` with
`Σ_{N : ΣN=0} e^{2πi ε·N} e^{-π Σ_j γ_j (v_j·N)²} = C Σ_{M mod 1} e^{-π Σ_j (v_j·(M-ε))²/γ_j}`
for every complex `ε`. Source: arXiv:2006.10038v2, lines 261–290. -/
theorem exists_tsum_high_eq (hv : IsFrame v) (hγ : ∀ j, 0 < γ j) (p₀ : P) : Dual v p₀ γ := by
  classical
  obtain ⟨g, hg0, hg⟩ := exists_pos_forall_le hγ
  have key : ∀ s : Finset J, Dual v p₀ fun j ↦ if j ∈ s then γ j else g / 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using dual_const hv p₀ (half_pos hg0)
    | insert a s ha ih =>
      have h := ih.update hv (fun j ↦ by split_ifs; exacts [hγ j, half_pos hg0]) a
        (δ := γ a - g / 2) (by linarith [hg a])
      convert h using 2 with j
      rw [ite_eq_right ha, add_sub_cancel]
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]
  simpa using key univ

/-! ### The moments -/

/-- **Two derivatives of a sum of Gaussians in the linear parameter**, for a uniform summable
bound on a disc. -/
theorem hasSum_derivs {ι : Type*} {k α : ι → ℂ} {β : ℂ} {u : ι → ℝ} (hu : Summable u)
    (hle : ∀ i, ∀ s : ℂ, ‖s‖ < 2 → ‖k i * cexp (α i * s + β * s ^ 2)‖ ≤ u i) :
    HasSum (fun i ↦ k i * α i)
        (deriv (fun s : ℂ ↦ ∑' i, k i * cexp (α i * s + β * s ^ 2)) 0) ∧
      HasSum (fun i ↦ k i * (α i ^ 2 + 2 * β))
        (deriv (deriv fun s : ℂ ↦ ∑' i, k i * cexp (α i * s + β * s ^ 2)) 0) := by
  let F : ι → ℂ → ℂ := fun i s ↦ k i * cexp (α i * s + β * s ^ 2)
  have hd : ∀ i s, HasDerivAt (F i) (k i * (cexp (α i * s + β * s ^ 2) * (α i + 2 * β * s))) s :=
    fun i s ↦ by
      have h := (((hasDerivAt_id s).const_mul (α i)).add
        (((hasDerivAt_id s).pow 2).const_mul β)).cexp.const_mul (k i)
      refine h.congr_deriv ?_
      simp only [id, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        mul_one]
      ring
  have hd2 : ∀ i, HasDerivAt (fun s ↦ k i * (cexp (α i * s + β * s ^ 2) * (α i + 2 * β * s)))
      (k i * (α i ^ 2 + 2 * β)) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun s : ℂ ↦ cexp (α i * s + β * s ^ 2)) (α i) 0 := by
      have h := (((hasDerivAt_id (0 : ℂ)).const_mul (α i)).add
        (((hasDerivAt_id (0 : ℂ)).pow 2).const_mul β)).cexp
      refine h.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℂ ↦ α i + 2 * β * s) (2 * β) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * β)).const_add (α i)
    refine ((h1.mul h2).const_mul (k i)).congr_deriv ?_
    simp only [mul_zero, zero_pow two_ne_zero, add_zero, Complex.exp_zero, one_mul]
    ring
  have hF' : ∀ i, deriv (F i) = fun s ↦ k i * (cexp (α i * s + β * s ^ 2) * (α i + 2 * β * s)) :=
    fun i ↦ funext fun s ↦ (hd i s).deriv
  have hdiff : ∀ i, Differentiable ℂ (F i) := fun i s ↦ (hd i s).differentiableAt
  have hle2 : ∀ i, ∀ w ∈ Metric.ball (0 : ℂ) 2, ‖F i w‖ ≤ u i := fun i w hw ↦
    hle i w (by simpa using hw)
  have hle1 : ∀ i, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv (F i) w‖ ≤ u i := fun i w hw ↦ by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1) (f := F i)
      (C := u i) (by norm_num) (hdiff i).diffContOnCl fun z hz ↦ hle2 i z (by
        rw [mem_sphere_iff_norm] at hz
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        calc ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
          _ < 2 := by linarith)
    simpa using h
  have hS : ∀ w ∈ Metric.ball (0 : ℂ) 2, HasSum (fun i ↦ deriv (F i) w)
      (deriv (fun w ↦ ∑' i, F i w) w) := fun w hw ↦
    hasSum_deriv_of_summable_norm hu (fun i ↦ (hdiff i).differentiableOn) Metric.isOpen_ball hle2 hw
  constructor
  · have h := hS 0 (by simp)
    simpa [hF'] using h
  · have h := hasSum_deriv_of_summable_norm hu (F := fun i ↦ deriv (F i))
      (fun i ↦ (by rw [hF']; fun_prop : Differentiable ℂ (deriv (F i))).differentiableOn)
      Metric.isOpen_ball hle1 (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by simp)
    have h2 : deriv (fun w ↦ ∑' i, deriv (F i) w) 0 = deriv (deriv fun w ↦ ∑' i, F i w) 0 := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) two_pos] with w hw
      exact (hS w hw).tsum_eq
    rw [h2] at h
    simpa only [hF', (hd2 _).deriv] using h

private theorem hasSum_of_eq {ι : Type*} {f g : ι → ℂ} {a : ℂ} (h : HasSum f a)
    (hg : ∀ i, g i = f i) : HasSum g a := by
  rwa [funext hg]

/-- **Poisson summation on the integer vectors of sum zero, with the first two moments** of a
component `v_j·N`. With `y = v_j·(M - ε)` and the constant `C` of the identity,

`Σ_N a_N = C Σ_M b_M`, `Σ_N a_N (v_j·N) = -(i/γ_j) C Σ_M b_M y`,
`Σ_N a_N (v_j·N)² = C (1/(2πγ_j) Σ_M b_M - γ_j⁻² Σ_M b_M y²)`. -/
theorem exists_moments (hv : IsFrame v) (hγ : ∀ j, 0 < γ j) (p₀ : P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : P → ℂ,
      ∑' N : ZeroSum P, high v γ ε N = C * ∑' M : Based p₀, low v γ ε M ∧
      ∀ j, ∑' N : ZeroSum P, high v γ ε N * dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ)) =
          -(I / γ j) * (C * ∑' M : Based p₀,
            low v γ ε M * dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p)) ∧
        ∑' N : ZeroSum P, high v γ ε N * dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ)) ^ 2 =
          C * (1 / (2 * π * γ j) * ∑' M : Based p₀, low v γ ε M -
            1 / (γ j : ℂ) ^ 2 * ∑' M : Based p₀,
              low v γ ε M * dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p) ^ 2) ∧
        Summable (fun N : ZeroSum P ↦
          high v γ ε N * dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ))) ∧
        Summable (fun N : ZeroSum P ↦
          high v γ ε N * dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ)) ^ 2) ∧
        Summable (fun M : Based p₀ ↦
          low v γ ε M * dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p)) ∧
        Summable (fun M : Based p₀ ↦
          low v γ ε M * dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_high_eq hv hγ p₀
  obtain ⟨g, hg0, hg⟩ := exists_pos_forall_le hγ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  refine ⟨C, hC, fun ε ↦ ⟨h ε, fun j ↦ ?_⟩⟩
  have hγj : (γ j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hγ j).ne'
  let x : ZeroSum P → ℂ := fun N ↦ dot (v j) (fun p ↦ ((N : P → ℤ) p : ℂ))
  let y : Based p₀ → ℂ := fun M ↦ dot (v j) (fun p ↦ ((M : P → ℤ) p : ℂ) - ε p)
  let w : ℂ → P → ℂ := fun s ↦ ε + s • fun p ↦ (v j p : ℂ)
  have hh : ∀ (N : ZeroSum P) (s : ℂ), high v γ (w s) N =
      high v γ ε N * cexp (2 * π * I * x N * s + 0 * s ^ 2) := fun N s ↦ by
    rw [high_shift, zero_mul, add_zero]
  have hl : ∀ (M : Based p₀) (s : ℂ), low v γ (w s) M =
      low v γ ε M * cexp (2 * π / γ j * y M * s + -π / γ j * s ^ 2) := fun M s ↦ by
    rw [low_shift hv]
    congr 2
    ring
  have hR : ∀ s : ℂ, ‖s‖ < 2 → ∀ p, ‖w s p‖ ≤ ∑ p, (‖ε p‖ + 2 * |v j p|) := fun s hs p ↦ by
    refine le_trans ?_ (single_le_sum (f := fun p ↦ ‖ε p‖ + 2 * |v j p|)
      (fun _ _ ↦ by positivity) (mem_univ p))
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
  have hE : ∀ s : ℂ, ‖s‖ < 2 → ∀ i, ‖dot (v i) (w s)‖ ≤ ∑ i, ‖dot (v i) ε‖ + 2 := fun s hs i ↦ by
    rw [dot_add, dot_smul, dot_frame hv]
    refine (norm_add_le _ _).trans (add_le_add (single_le_sum (f := fun i ↦ ‖dot (v i) ε‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ i)) ?_)
    split_ifs <;> simp [hs.le]
  have hG : 0 < ∑ j, γ j + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun j _ ↦ (hγ j).le) one_pos
  obtain ⟨H1, H2⟩ := hasSum_derivs
    ((summable_majorant (mul_pos Real.pi_pos hg0) _).subtype fun N : P → ℤ ↦ ∑ p, N p = 0)
    fun (N : ZeroSum P) s hs ↦ (hh N s) ▸ norm_high_le hv hg (hR s hs) N.property
  obtain ⟨L1, L2⟩ := hasSum_derivs
    (((summable_majorant (P := P) (a := π / (2 * (∑ j, γ j + 1) * Fintype.card P))
      (by positivity) 0).subtype fun M : P → ℤ ↦ M p₀ = 0).mul_left
        (Real.exp (Fintype.card J * (3 * π * (∑ i, ‖dot (v i) ε‖ + 2) ^ 2 / g))))
    fun (M : Based p₀) s hs ↦ (hl M s) ▸ norm_low_le hv hg0 hg
      (fun j ↦ (le_sum_of_pos hγ j).trans (le_add_of_nonneg_right zero_le_one)) (hE s hs) M.property
  have hS : (fun s : ℂ ↦ ∑' N : ZeroSum P, high v γ ε N *
      cexp (2 * π * I * x N * s + 0 * s ^ 2)) = fun s ↦ C * ∑' M : Based p₀,
        low v γ ε M * cexp (2 * π / γ j * y M * s + -π / γ j * s ^ 2) := funext fun s ↦ by
    simp only [← hh, ← hl]
    exact h (w s)
  rw [hS, deriv_const_mul_field] at H1
  rw [hS, show deriv (fun s : ℂ ↦ C * ∑' M : Based p₀, low v γ ε M *
    cexp (2 * π / γ j * y M * s + -π / γ j * s ^ 2)) = fun s ↦ C * deriv (fun s : ℂ ↦
      ∑' M : Based p₀, low v γ ε M * cexp (2 * π / γ j * y M * s + -π / γ j * s ^ 2)) s from
        funext fun s ↦ deriv_const_mul_field _, deriv_const_mul_field] at H2
  have hlow := summable_low hv hγ ε p₀
  have h1 := hasSum_of_eq (H1.mul_left (2 * π * I)⁻¹)
    (g := fun N : ZeroSum P ↦ high v γ ε N * x N) fun N ↦ by field_simp
  have h2 := hasSum_of_eq (H2.mul_left (-(4 * π ^ 2 : ℂ)⁻¹))
    (g := fun N : ZeroSum P ↦ high v γ ε N * x N ^ 2) fun N ↦ by
      field_simp
      linear_combination (4 * π ^ 2 * high v γ ε N * x N ^ 2) * I_sq
  have h3 := hasSum_of_eq (L1.mul_left ((γ j : ℂ) / (2 * π)))
    (g := fun M : Based p₀ ↦ low v γ ε M * y M) fun M ↦ by field_simp
  have h4 := hasSum_of_eq ((L2.add (hlow.hasSum.mul_left (2 * π / γ j : ℂ))).mul_left
    (((γ j : ℂ) / (2 * π)) ^ 2)) (g := fun M : Based p₀ ↦ low v γ ε M * y M ^ 2) fun M ↦ by
      field_simp
      ring
  refine ⟨?_, ?_, h1.summable, h2.summable, h3.summable, h4.summable⟩
  · rw [h1.tsum_eq, h3.tsum_eq, mul_inv, inv_I]
    field_simp
  · rw [h2.tsum_eq, h4.tsum_eq]
    field_simp
    ring

end ConstrainedTheta

end LGT

end
