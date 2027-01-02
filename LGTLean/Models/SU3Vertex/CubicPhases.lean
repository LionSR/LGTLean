/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicDiagonal

/-!
# The overlaps of a cubic eigenvector with the signed kets have a common phase

## Setting

The naive kets `k_i` (`chainKet`), `0 ≤ i ≤ N = min(d, e, f)`, of a sector of the trivalent `SU(3)`
vertex have `a + i, b + i, c + i` quanta on the links `01, 12, 20` and `d - i, e - i, f - i` on
`10, 21, 02`, with `a b c = 0`, and `t` factors `T_A†` or `T_B†`. The signed kets are
`e_i = (-1)^i k_i`. The cubic operator `X` (`cubicOperator`) is symmetric, and on the chain
`X k_i = δ_i k_i - λ_i k_{i-1} + υ_i k_{i+1}` with `λ_i, υ_i ≥ 0` and `δ_i` strictly decreasing
(`cubic_decreasing`).

## Main results

Let `v` be a harmonic polynomial with `X v = μ v`, `μ` real. The overlaps `v_i = ⟨v, e_i⟩` satisfy

    υ_i v_{i+1} = (δ_i - μ) v_i + λ_i v_{i-1}.

* `LGT.SU3Vertex.cubic_overlap_aligned`: `v_i = c_i ⟨v, k_0⟩` with `c_i > 0`.
* `LGT.SU3Vertex.cubic_overlap_positive`: if `v ≠ 0` lies in the sector, then
  `⟨e_i, v⟩ ⟨v, e_j⟩ > 0` for all `i, j`.

As long as `δ_i ≥ μ`, the recurrence read from the left preserves the sign of the overlaps. Where
`δ_i ≤ μ`, it does so when read from the right. As `δ` decreases, the two ranges cover the chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.ThreeTerm ManyBody.InversePositive

variable (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0)
  {v : Fock} {μ : ℝ}

/-- The overlaps `v_i = ⟨v, e_i⟩` of a harmonic polynomial `v` with `X v = μ v`, `μ` real, satisfy
`υ_i v_{i+1} = (δ_i - μ) v_i + λ_i v_{i-1}` for `0 ≤ i ≤ N`. -/
theorem cubic_overlap_row (h : a * b * c = 0) (hv : v ∈ harmonic)
    (he : cubicOperator v = (μ : ℂ) • v) :
    EigenRow (chainLength d e f) (fun i ↦ (chainLower a b c i).re)
      (fun i ↦ (chainUpper d e f i).re) (fun i ↦ (chainDiagonal t a b c d e f i).re) μ
      (fun i ↦ ⟪v, alt ℂ (chainKet s t a b c d e f) i⟫_ℂ) := by
  intro i hi
  have h₁ : ((chainLower a b c i).re : ℂ) = chainLower a b c i := by
    rw [← Complex.conj_eq_iff_re]; simp [chainLower, Complex.conj_ofNat]
  have h₂ : ((chainUpper d e f i).re : ℂ) = chainUpper d e f i := by
    rw [← Complex.conj_eq_iff_re]; simp [chainUpper, Complex.conj_ofNat]
  have hh := inner_cubicOperator hv (chainKet_mem_harmonic s t a b c d e f i)
  rw [he, inner_smul_left, Complex.conj_ofReal] at hh
  simp only [h₁, h₂, Complex.ofReal_sub, chainDiagonal_real, alt, inner_smul_right]
  cases i with
  | zero =>
    rw [cubicOperator_chainKet_zero _ _ _ _ _ h, inner_add_right, inner_smul_right,
      inner_smul_right] at hh
    rw [chainLower_zero h]
    linear_combination hh
  | succ i =>
    rw [cubicOperator_chainKet_succ _ _ _ _ _ _ _ _ hi, inner_add_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right] at hh
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]
    linear_combination -(-1 : ℂ) ^ i * hh

include h0

/-- If `v` is harmonic and `X v = μ v` with `μ` real, then each overlap `⟨v, e_i⟩` with a signed
ket is a positive multiple of `⟨v, k_0⟩`. -/
theorem cubic_overlap_aligned (hv : v ∈ harmonic)
    (he : cubicOperator v = (μ : ℂ) • v) {i : ℕ} (hi : i ≤ chainLength d e f) :
    Aligned ⟪v, chainKet s t a b c d e f 0⟫_ℂ
      ⟪v, alt ℂ (chainKet s t a b c d e f) i⟫_ℂ := by
  have hh := (cubic_decreasing t a b c d e f h0).aligned
    (cubic_overlap_row s t d e f h0 hv he) hi
  simpa only [alt, pow_zero, one_smul] using hh

/-- If `v ≠ 0` lies in the sector of the chain and `X v = μ v` with `μ` real, then
`⟨e_i, v⟩ ⟨v, e_j⟩` is a positive real number for all `i, j ≤ N`. -/
theorem cubic_overlap_positive (hv : v ∈ sector (label (quanta a b c d e f) s t))
    (hn : v ≠ 0) (he : cubicOperator v = (μ : ℂ) • v)
    {i j : ℕ} (hi : i ≤ chainLength d e f) (hj : j ≤ chainLength d e f) :
    ∃ r : ℝ, 0 < r ∧
      ⟪alt ℂ (chainKet s t a b c d e f) i, v⟫_ℂ *
        ⟪v, alt ℂ (chainKet s t a b c d e f) j⟫_ℂ = r := by
  have hne : ⟪chainKet s t a b c d e f 0, v⟫_ℂ ≠ 0 :=
    fun hz ↦ hn (eq_zero_of_inner_chainKet_zero h0 hv he hz)
  obtain ⟨u, hu, hi'⟩ := cubic_overlap_aligned s t d e f h0 (sector_le_harmonic _ hv) he hi
  obtain ⟨w, hw, hj'⟩ := cubic_overlap_aligned s t d e f h0 (sector_le_harmonic _ hv) he hj
  refine ⟨u * w * ‖⟪chainKet s t a b c d e f 0, v⟫_ℂ‖ ^ 2,
    mul_pos (mul_pos hu hw) (pow_pos (norm_pos_iff.mpr hne) 2), ?_⟩
  rw [← inner_conj_symm _ v, hi', hj', map_mul, Complex.conj_ofReal, inner_conj_symm,
    ← inner_conj_symm v (chainKet s t a b c d e f 0)]
  push_cast
  rw [← Complex.mul_conj']
  ring

end LGT.SU3Vertex

end
