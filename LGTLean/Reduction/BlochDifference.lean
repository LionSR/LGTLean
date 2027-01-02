/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.WaveDifference
import LGTLean.Reduction.RelativeBloch

/-!
# The difference of two Bloch matrices at two momenta

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

Suppose that `t` is real and symmetric, and that any two internal indices at the origin are
exchanged by a permutation of `(ℤ/L)^D × Q` that preserves the entries of `t`
(`IsTransitiveHopping t`). Compare `t` with a real matrix-valued function `τ` on the torus with the
Fourier transform `S k`. If the real parts of the entries of `t` and `τ` differ by at most
`M e^{-dist/4}` off the diagonal, the remainder `R k = blochMatrix t k - u - S k` satisfies

    |Q| · |Re R(k)_{ij} - Re R(l)_{ij}| ≤ B √(Δ(k + l) Δ(k - l)) / 2

for `L ≥ 2` and two torus momenta `k`, `l`, where `Δ(k) = ∑_μ (2 - 2 cos k_μ)` and
`B ≥ |Q| M cubeMoment D (1/4)`. No bound on the diagonal entries is needed, because their
contribution does not depend on the momentum. The factor `|Q|` turns the bound of the entries into
one of the eigenvalues.

## Main definitions

* `LGT.ControlsDifference`: the displayed inequality.

## Main results

* `LGT.IsTransitiveHopping.controls_difference`: the inequality for the remainder.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
  {τ : (Fin D → ZMod L) → Q → Q → ℝ} {M B : ℝ}

/-- The differences of the real parts of the entries of `R` between the momenta `k` and `l`, times
`|Q|`, are at most `B * waveDifference k l`. -/
def ControlsDifference (R : (Fin D → ℝ) → Matrix Q Q ℂ) (B : ℝ) (k l : Fin D → ℝ) : Prop :=
  ∀ i j, Fintype.card Q * |(R k i j).re - (R l i j).re| ≤ B * waveDifference k l

/-- In dimension `D ≥ 2` the constant `n * cubeMoment D (1/4)` is at most twice the constant
`waveCost D n b`, for `b ≥ 0`. -/
theorem moment_le_waveCost (hD : 2 ≤ D) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    n * cubeMoment D (1 / 4) ≤ 2 * waveCost D n b := by
  have hm := cubeMoment_nonneg D (by norm_num : (0 : ℝ) < 1 / 4)
  have h := zero_lt_one.trans_le (waveSlope_ge hD)
  have hn : (n : ℝ) ≤ 2 * (n / waveSlope D) := by
    rw [← mul_div_assoc, le_div_iff₀ h, mul_comm]
    exact mul_le_mul_of_nonneg_right (waveSlope_le D) (by positivity)
  unfold waveCost
  linarith [mul_le_mul_of_nonneg_right hn hm,
    mul_nonneg hb (cubeMass_pos D (by norm_num : (0 : ℝ) < 1 / 4)).le]

/-- For a matrix `t` with `IsTransitiveHopping t` whose off-diagonal entries `t (z, q) (0, q')` have
real parts within `M e^{-dist/4}` of `τ z q q'`, and `S` the Fourier transform of `τ`, the remainder
`blochMatrix t k - u - S k` satisfies `ControlsDifference` with the constant
`B ≥ |Q| M cubeMoment D (1/4)` at any two torus momenta. -/
theorem IsTransitiveHopping.controls_difference [DecidableEq Q] (h : IsTransitiveHopping t)
    (u : ℝ) (hM : 0 ≤ M) (hB : Fintype.card Q * (M * cubeMoment D (1 / 4)) ≤ B)
    (ht : ∀ z q q', (z, q) ≠ (0, q') → |(t (z, q) (0, q')).re - τ z q q'| ≤
      M * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)))
    {S : (Fin D → ℝ) → Matrix Q Q ℂ}
    (hτ : ∀ (k : Fin D → ℝ) (χ : AddChar (Fin D → ZMod L) ℂ),
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
      ∀ i j, S k i j = ∑ z, χ (-z) * (τ z i j : ℂ))
    {k l : Fin D → ℝ} (hk : IsTorusMomentum L (fun μ ↦ k μ))
    (hl : IsTorusMomentum L (fun μ ↦ l μ)) :
    ControlsDifference (fun x ↦ blochMatrix t (fun μ ↦ x μ) - (u : ℂ) • 1 - S x) B k l := by
  obtain ⟨χ, hk⟩ := hk
  obtain ⟨ψ, hl⟩ := hl
  intro i j
  have hh (x : Fin D → ℝ) (ρ : AddChar (Fin D → ZMod L) ℂ)
      (hx : ∀ μ, ρ (Pi.single μ 1) = Complex.exp (Complex.I * x μ)) :
      ((blochMatrix t (fun μ ↦ x μ) - (u : ℂ) • 1 - S x) i j).re =
        (∑ z, (ρ (-z)).re * ((t (z, i) (0, j)).re - τ z i j)) -
          (((u : ℂ) • (1 : Matrix Q Q ℂ)) i j).re := by
    simp only [Matrix.sub_apply, blochMatrix_eq_of_addChar _ hx, hτ x ρ hx, Complex.sub_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h.im_eq_zero,
      mul_zero, sub_zero, mul_sub, sum_sub_distrib]
    ring
  rw [hh k χ hk, hh l ψ hl, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB
    (show 0 ≤ waveDifference k l by unfold waveDifference; positivity))
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_exp_re_sub_le hk hl (by norm_num)) hM)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [← sub_mul, abs_mul, ← mul_assoc, mul_comm]
  by_cases he : (z, i) = (0, j)
  · have hz := (Prod.mk.inj he).1
    simp [hz]
  exact mul_le_mul_of_nonneg_right (ht z i j he) (abs_nonneg _)

end LGT

end
