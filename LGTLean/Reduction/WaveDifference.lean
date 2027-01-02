/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CubeGradient

/-!
# A bound on differences of characters at two momenta

Let `k`, `l` be momenta of the torus `(ℤ/L)^D` with the characters `χ`, `ψ`, and
`Δ(k) = laplaceWave k = ∑_μ (2 - 2 cos k_μ)`. This file proves for `L ≥ 2` and every `c > 0`

    ∑_z e^{-c |z|} |Re χ(-z) - Re ψ(-z)| ≤ cubeMoment D c * √(Δ(k + l) Δ(k - l)) / 2,

where `|z|` is the distance from `0` in the graph `hypercubicNeighbours L D`, in which two vertices
are adjacent if their coordinates differ by at most one, and `cubeMoment D c` is a constant
independent of `L`.

The proof uses `(Re χ - Re ψ)² = (1 - Re χψ) (1 - Re χψ⁻¹)` and the Cauchy–Schwarz inequality, so
that only the characters of `k + l` and `k - l` occur, and not their square roots, which need not be
characters of the torus.

## Main definitions

* `LGT.waveDifference`: the function `√(Δ(k + l) Δ(k - l)) / 2`.

## Main results

* `LGT.sum_exp_re_sub_le`: the bound.
* `LGT.waveDifference_diagonal`: the value `D |cos x - cos y|` at `k = (x, …, x)`, `l = (y, …, y)`.
-/

open Finset

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The function `√(Δ(k + l) Δ(k - l)) / 2` of two momenta, with `Δ(k) = ∑_μ (2 - 2 cos k_μ)`. It
bounds the differences of the real parts of the characters of `k` and `l`. -/
def waveDifference (k l : Fin D → ℝ) :=
  Real.sqrt (laplaceWave (k + l) * laplaceWave (k - l)) / 2

theorem continuous_waveDifference :
    Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ waveDifference p.1 p.2 := by
  simp only [waveDifference, laplaceWave]
  fun_prop

private theorem square_difference (a b c d : ℝ) (h : a ^ 2 = 1 - c ^ 2)
    (g : b ^ 2 = 1 - d ^ 2) :
    (c - d) ^ 2 = (1 - (c * d - a * b)) * (1 - (c * d + a * b)) := by
  linear_combination b ^ 2 * h + (1 - c ^ 2) * g

/-- On the diagonal of the Brillouin zone the function is `D |cos x - cos y|`. -/
theorem waveDifference_diagonal (D : ℕ) (x y : ℝ) :
    waveDifference (fun _ : Fin D ↦ x) (fun _ ↦ y) = D * |Real.cos x - Real.cos y| := by
  have h1 := square_difference (Real.sin x) (Real.sin y) (Real.cos x) (Real.cos y)
    (by linarith [Real.sin_sq_add_cos_sq x]) (by linarith [Real.sin_sq_add_cos_sq y])
  rw [← Real.cos_add, ← Real.cos_sub] at h1
  simp only [waveDifference, laplaceWave_eq, Pi.add_apply, Pi.sub_apply, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show 2 * (D * (1 - Real.cos (x + y))) * (2 * (D * (1 - Real.cos (x - y)))) =
    (2 * (D : ℝ)) ^ 2 * ((1 - Real.cos (x + y)) * (1 - Real.cos (x - y))) by ring,
    ← h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
  ring

variable [NeZero L] [Fact (1 < L)] {k l : Fin D → ℝ} {χ ψ : AddChar (Fin D → ZMod L) ℂ}
  {c : ℝ}

omit [Fact (1 < L)] in
private theorem re_sq (z : Fin D → ZMod L) :
    ((χ z).re - (ψ z).re) ^ 2 = (1 - ((χ * ψ) z).re) * (1 - ((χ * ψ⁻¹) z).re) := by
  rw [_root_.mul_apply, _root_.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj,
    Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  apply square_difference
  · rw [← Complex.sq_norm_sub_sq_re, AddChar.norm_apply, one_pow]
  · rw [← Complex.sq_norm_sub_sq_re, AddChar.norm_apply, one_pow]

/-- **Comparison of two momenta.** For the characters `χ`, `ψ` of two torus momenta `k`, `l` and
`c > 0`, the sum of `e^{-c |z|} |Re χ(-z) - Re ψ(-z)|` over the torus is at most
`cubeMoment D c * waveDifference k l`. -/
theorem sum_exp_re_sub_le
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (hl : ∀ μ, ψ (Pi.single μ 1) = Complex.exp (Complex.I * l μ)) (hc : 0 < c) :
    ∑ z, Real.exp (-(c * (hypercubicNeighbours L D).dist 0 z)) * |(χ (-z)).re - (ψ (-z)).re| ≤
      cubeMoment D c * waveDifference k l := by
  let w (z) := Real.exp (-(c * (hypercubicNeighbours L D).dist 0 z))
  let f (ρ : AddChar (Fin D → ZMod L) ℂ) (z) := w z * (1 - (ρ (-z)).re)
  have hf (ρ z) : 0 ≤ f ρ z := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans_eq (AddChar.norm_apply ρ _)))
  have hp₁ (μ) : (χ * ψ) (Pi.single μ 1) = Complex.exp (Complex.I * (k + l) μ) := by
    rw [_root_.mul_apply, hk, hl, Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hm₁ (μ) : (χ * ψ⁻¹) (Pi.single μ 1) = Complex.exp (Complex.I * (k - l) μ) := by
    rw [_root_.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_inv, hk, hl, Pi.sub_apply,
      Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  have he (z) : w z * |(χ (-z)).re - (ψ (-z)).re| =
      Real.sqrt (f (χ * ψ) z) * Real.sqrt (f (χ * ψ⁻¹) z) := by
    rw [← Real.sqrt_mul (hf _ _), ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_sq (show 0 ≤ w z by unfold w; positivity), ← Real.sqrt_mul (sq_nonneg _),
      re_sq]
    congr 1
    unfold f
    ring
  refine (sum_congr rfl fun z _ ↦ he z).trans_le ((Real.sum_sqrt_mul_sqrt_le univ
    (hf _) (hf _)).trans ?_)
  have hp := sum_exp_one_sub_re_le hp₁ hc
  have hm := sum_exp_one_sub_re_le hm₁ hc
  refine (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hm)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hc' := cubeMoment_nonneg D hc
  have hp' := le_trans (sum_nonneg fun z _ ↦ hf (χ * ψ) z) hp
  rw [← Real.sqrt_mul hp', waveDifference, laplaceWave_eq, laplaceWave_eq]
  rw [show ∀ u v : ℝ, cubeMoment D c * u * (cubeMoment D c * v) =
    (cubeMoment D c / 2) ^ 2 * (2 * u * (2 * v)) from fun _ _ ↦ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end LGT

end
