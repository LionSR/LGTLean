/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Spectra of matrices with an exchange symmetry

Suppose that an involution exchanges the two indices above each point
and preserves the matrix entries. An eigenvalue belongs to at least one
of the two parity blocks. In particular a separate estimate on the rows
of each block gives a lower bound for the whole spectrum.
-/

open Matrix

noncomputable section

namespace LGT.YangMills

variable {P : Type*}

/-- The sign of a parity is `1` for `false` and `-1` for `true`. -/
def bandSign (r : Bool) : ℝ := if r then -1 else 1

theorem bandSign_mul_self (r : Bool) : bandSign r * bandSign r = 1 := by
  cases r <;> simp [bandSign]

/-- The matrix of one of the two parts. -/
def parityMatrix (t : Matrix (P × Bool) (P × Bool) ℂ) (r : Bool) : Matrix P P ℂ :=
  .of fun p q ↦ t (p, false) (q, false) + (bandSign r : ℂ) * t (p, false) (q, true)

theorem isHermitian_parityMatrix {t : Matrix (P × Bool) (P × Bool) ℂ} (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (r : Bool) :
    (parityMatrix t r).IsHermitian := by
  ext p q
  simp only [parityMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_mul',
    ht.apply]
  rw [← hflip p true q false, Complex.star_def, Complex.conj_ofReal]
  rfl

variable [Fintype P] {t : Matrix (P × Bool) (P × Bool) ℂ}

/-- Sum or difference of the two entries of a vector above a point. -/
def parityComponent (r : Bool) (v : P × Bool → ℂ) (p : P) : ℂ :=
  v (p, false) + (bandSign r : ℂ) * v (p, true)

theorem parityComponent_mulVec
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s'))
    (r : Bool) (v : P × Bool → ℂ) :
    parityComponent r (t *ᵥ v) = parityMatrix t r *ᵥ parityComponent r v := by
  ext p
  have h₀ (q : P) : t (p, true) (q, true) = t (p, false) (q, false) :=
    hflip p false q false
  have h₁ (q : P) : t (p, true) (q, false) = t (p, false) (q, true) :=
    hflip p false q true
  simp only [parityComponent, parityMatrix, of_apply, mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib, h₀, h₁]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  cases r <;> simp [bandSign] <;> ring

omit [Fintype P] in
theorem eq_of_parityComponent_eq {u v : P × Bool → ℂ}
    (h : ∀ r, parityComponent r u = parityComponent r v) : u = v := by
  funext ⟨p, s⟩
  have hp := congrFun (h false) p
  have hm := congrFun (h true) p
  simp [parityComponent, bandSign] at hp hm
  cases s
  · linear_combination (hp + hm) / 2
  · linear_combination (hp - hm) / 2

omit [Fintype P] in
theorem parityComponent_smul (r : Bool) (z : ℂ) (v : P × Bool → ℂ) :
    parityComponent r (z • v) = z • parityComponent r v := by
  ext p
  simp only [parityComponent, Pi.smul_apply, smul_eq_mul]
  ring

variable [DecidableEq P]

/-- Every eigenvalue occurs in at least one of the two parity blocks,
and an eigenvalue of either block occurs in the original matrix. -/
theorem mem_spectrum_iff_parityMatrix
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (z : ℂ) :
    z ∈ spectrum ℂ t ↔ ∃ r, z ∈ spectrum ℂ (parityMatrix t r) := by
  simp only [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, h₁, h₂⟩ := h.exists_hasEigenvector
    have hv : t *ᵥ v = z • v := Module.End.mem_eigenspace_iff.1 h₁
    have hn : ∃ r, parityComponent r v ≠ 0 := by
      by_contra! h'
      exact h₂ (eq_of_parityComponent_eq fun r ↦ by
        rw [h' r]
        ext
        simp [parityComponent])
    obtain ⟨r, hr⟩ := hn
    refine ⟨r, Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hr⟩⟩
    rw [Matrix.mulVecLin_apply, ← parityComponent_mulVec hflip, hv, parityComponent_smul]
  · rintro ⟨r, h⟩
    obtain ⟨v, h₁, h₂⟩ := h.exists_hasEigenvector
    have hv : parityMatrix t r *ᵥ v = z • v := Module.End.mem_eigenspace_iff.1 h₁
    let u : P × Bool → ℂ := fun i ↦ if i.2 then (bandSign r : ℂ) * v i.1 else v i.1
    have hu : u ≠ 0 := fun h' ↦ h₂ (funext fun p ↦ congrFun h' (p, false))
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (eq_of_parityComponent_eq fun s ↦ ?_), hu⟩
    rw [Matrix.mulVecLin_apply, parityComponent_mulVec hflip, parityComponent_smul]
    have hs : parityComponent s u = (1 + (bandSign s : ℂ) * bandSign r) • v := by
      ext p
      simp only [parityComponent, u, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, Matrix.mulVec_smul]
    by_cases h : s = r
    · subst s
      rw [hv, smul_comm]
    · cases r <;> cases s <;> simp_all [bandSign]

/-- The left endpoints of the Gershgorin discs bound real eigenvalues below. -/
theorem le_of_mem_spectrum_of_row_bound {A : Matrix P P ℂ} {b y : ℝ}
    (hy : (y : ℂ) ∈ spectrum ℂ A)
    (h : ∀ i, b + (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤ (A i i).re) : b ≤ y := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hy
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hy
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hi
  have he := (Complex.re_le_norm _).trans hi
  rw [Complex.sub_re, Complex.ofReal_re] at he
  linarith [h i]

/-- A constant row sum gives an eigenvalue. -/
theorem mem_spectrum_of_row_sum [Nonempty P] {A : Matrix P P ℂ} {z : ℂ}
    (h : ∀ i, ∑ j, A i j = z) : z ∈ spectrum ℂ A := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  have hn : (fun _ : P ↦ (1 : ℂ)) ≠ 0 :=
    fun h' ↦ one_ne_zero (congrFun h' (Classical.arbitrary P))
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, h]), hn⟩

/-- A row bound on both parts, attained by a constant vector in part `r`,
identifies the least eigenvalue. -/
theorem isLeast_eigenvalues_of_parityMatrix [Nonempty P] (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s'))
    {b : ℝ} (r : Bool)
    (hrow : ∀ i, ∑ j, parityMatrix t r i j = (b : ℂ))
    (h : ∀ s i, b + (∑ j ∈ Finset.univ.erase i, ‖parityMatrix t s i j‖) ≤
      (parityMatrix t s i i).re) : IsLeast (Set.range ht.eigenvalues) b := by
  constructor
  · have hb := (mem_spectrum_iff_parityMatrix hflip (b : ℂ)).2
      ⟨r, mem_spectrum_of_row_sum hrow⟩
    rw [ht.spectrum_eq_image_range] at hb
    obtain ⟨y, hy, he⟩ := hb
    exact Complex.ofReal_injective he ▸ hy
  · intro y hy
    have hm : (y : ℂ) ∈ spectrum ℂ t := by
      rw [ht.spectrum_eq_image_range]
      exact ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := (mem_spectrum_iff_parityMatrix hflip (y : ℂ)).1 hm
    exact le_of_mem_spectrum_of_row_bound hs (h s)

end LGT.YangMills
