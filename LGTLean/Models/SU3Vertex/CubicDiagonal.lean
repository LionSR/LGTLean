/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.MonotoneDiagonal
import LGTLean.Models.SU3Vertex.CubicSpectrum
import LGTLean.Net.InversePositive.FiveBand

/-!
# The diagonal of the cubic operator decreases along a chain

## Setting

Let `X = tr E₀E₀E₁ + tr E₁E₀E₀ - tr E₀E₁E₁ - tr E₁E₁E₀` be the cubic operator (`cubicOperator`) of
the trivalent `SU(3)` vertex, `E₀` and `E₁` being the electric fields of two legs. The chain with
parameters `a, b, c, d, e, f, t` consists of the naive kets `k_i` (`chainKet`),
`0 ≤ i ≤ N = min(d, e, f)` (`chainLength`), with `a + i, b + i, c + i` quanta on the links
`01, 12, 20`, `d - i, e - i, f - i` quanta on `10, 21, 02`, and `t` factors `T_A†` or `T_B†`. On it

    X k_i = δ_i k_i - λ_i k_{i-1} + υ_i k_{i+1},
    λ_i = 4 (a + i)(b + i)(c + i),   υ_i = 4 (d - i)(e - i)(f - i),

with `δ = chainDiagonal`, `λ = chainLower`, `υ = chainUpper`.

## Main results

* `LGT.SU3Vertex.chainDiagonal_charge`: `δ_i - δ_{i+1} ≥ 28 + 4 t²` for `i < N`.
* `LGT.SU3Vertex.cubic_decreasing`: if `a b c = 0`, the sequences `λ, υ, δ` satisfy
  `ManyBody.ThreeTerm.Decreasing`, that is `λ_0 = υ_N = 0`, the other `λ_i`, `υ_i` are positive,
  and `δ` is strictly decreasing.

The second statement is the hypothesis for the sign of the eigenvectors of `X` in
`CubicPhases.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.ThreeTerm ManyBody.InversePositive

/-- The drop of the diagonal coefficient in one step is `28 + 4 q` with a polynomial `q ≥ t²` in
the quanta with nonnegative coefficients. -/
private theorem diagonal_drop (t a b c d e f : ℕ) :
    28 + 4 * (t : ℝ) ^ 2 ≤ (diagonalCoefficient a b c (d + 1) (e + 1) (f + 1) t).re -
      (diagonalCoefficient (a + 1) (b + 1) (c + 1) d e f t).re := by
  let q : ℝ := a * b + a * c + b * c + d * e + d * f + e * f +
    (t + 2) * (a + b + c + d + e + f) + t ^ 2 + 6 * t
  have he : diagonalCoefficient a b c (d + 1) (e + 1) (f + 1) t -
      diagonalCoefficient (a + 1) (b + 1) (c + 1) d e f t = ((28 + 4 * q : ℝ) : ℂ) := by
    unfold diagonalCoefficient q
    push_cast
    ring
  have hq : (t : ℝ) ^ 2 ≤ q := by
    rw [← sub_nonneg]
    unfold q
    ring_nf
    positivity
  rw [← Complex.sub_re, he, Complex.ofReal_re]
  linarith

variable (t a b c d e f : ℕ)

/-- The diagonal coefficients `δ_i` are real. -/
theorem chainDiagonal_real (i : ℕ) : ((chainDiagonal t a b c d e f i).re : ℂ) =
    chainDiagonal t a b c d e f i := by
  rw [← Complex.conj_eq_iff_re]
  simp [chainDiagonal, diagonalCoefficient, Complex.conj_ofNat]

/-- **Drop of the diagonal.** `δ_i - δ_{i+1} ≥ 28 + 4 t²` for every step `i < N` of the chain. -/
theorem chainDiagonal_charge {i : ℕ} (hi : i < chainLength d e f) :
    28 + 4 * (t : ℝ) ^ 2 ≤ (chainDiagonal t a b c d e f i).re -
      (chainDiagonal t a b c d e f (i + 1)).re := by
  simp only [chainLength, lt_min_iff] at hi
  rw [chainDiagonal, chainDiagonal, show d - i = d - (i + 1) + 1 by omega,
    show e - i = e - (i + 1) + 1 by omega, show f - i = f - (i + 1) + 1 by omega,
    ← Nat.add_assoc, ← Nat.add_assoc b, ← Nat.add_assoc c]
  simp only [Nat.cast_succ]
  exact diagonal_drop t (a + i) (b + i) (c + i) (d - (i + 1)) (e - (i + 1)) (f - (i + 1))

/-- `δ_i - δ_{i+1} ≥ 28` for every step `i < N` of the chain. -/
theorem chainDiagonal_drop {i : ℕ} (hi : i < chainLength d e f) :
    28 ≤ (chainDiagonal t a b c d e f i).re -
      (chainDiagonal t a b c d e f (i + 1)).re :=
  (le_add_of_nonneg_right (by positivity)).trans (chainDiagonal_charge t a b c d e f hi)

/-- If `a b c = 0`, then `λ_0 = 0`, `υ_N = 0`, all other off-diagonal magnitudes `λ_i`, `υ_i` of
the cubic operator on the chain are positive, and its diagonal coefficients decrease strictly. -/
theorem cubic_decreasing (h0 : a * b * c = 0) :
    Decreasing (chainLength d e f) (fun i ↦ (chainLower a b c i).re)
      (fun i ↦ (chainUpper d e f i).re) (fun i ↦ (chainDiagonal t a b c d e f i).re) where
  left := by rw [chainLower_zero h0, Complex.zero_re]
  right := by rw [chainUpper_chainLength, Complex.zero_re]
  prev i _ := by
    have he : chainLower a b c (i + 1) =
        ((4 * ((a + (i + 1) : ℕ) : ℝ) * (b + (i + 1) : ℕ) * (c + (i + 1) : ℕ) : ℝ) : ℂ) := by
      rw [chainLower]; push_cast; ring
    rw [he, Complex.ofReal_re]
    positivity
  next i hi := by
    simp only [chainLength, lt_min_iff] at hi
    have he : chainUpper d e f i =
        ((4 * ((d - i : ℕ) : ℝ) * (e - i : ℕ) * (f - i : ℕ) : ℝ) : ℂ) := by
      rw [chainUpper]; push_cast; ring
    rw [he, Complex.ofReal_re]
    have hd := Nat.sub_pos_of_lt hi.1
    have he' := Nat.sub_pos_of_lt hi.2.1
    have hf := Nat.sub_pos_of_lt hi.2.2
    positivity
  dec i hi := by linarith only [chainDiagonal_drop t a b c d e f hi]

end LGT.SU3Vertex

end
