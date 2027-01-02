/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicDiagonal

/-!
# The overlaps with a cubic eigenvector have one common phase

After alternating the signs of the naive kets, every cubic
eigenvector has strictly positive overlaps up to a single phase.
The eigenvectors need no choices of order or normalization.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.ThreeTerm ManyBody.InversePositive

variable (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0)
  {v : Fock} {μ : ℝ}

/-- The signed three-term equations for the left eigenvector. -/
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

theorem cubic_overlap_aligned (hv : v ∈ harmonic)
    (he : cubicOperator v = (μ : ℂ) • v) {i : ℕ} (hi : i ≤ chainLength d e f) :
    Aligned ⟪v, chainKet s t a b c d e f 0⟫_ℂ
      ⟪v, alt ℂ (chainKet s t a b c d e f) i⟫_ℂ := by
  have hh := (cubic_decreasing t a b c d e f h0).aligned
    (cubic_overlap_row s t d e f h0 hv he) hi
  simpa only [alt, pow_zero, one_smul] using hh

/-- Every level contributes strictly positively to every signed Gram entry. -/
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
