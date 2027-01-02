/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The spectrum of a matrix that commutes with an exchange of two indices

Let `t` be a matrix indexed by `P × Bool` with `t (p, !s) (q, !s') = t (p, s) (q, s')`. The two
matrices

    t_±(p, q) = t (p, 0) (q, 0) ± t (p, 0) (q, 1)

on `P` describe `t` on the vectors that are even or odd under the exchange, and the spectrum of `t`
is the union of their spectra. In the code they are `parityMatrix t r` with the sign `+` for
`r = false`. If `t` is Hermitian, `A i i - ∑_{j ≠ i} |A i j| ≥ b` for both matrices `A = t_±` and
all `i`, and all rows of one of them have the sum `b`, then `b` is the least eigenvalue of `t`.

## Main definitions

* `LGT.YangMills.parityMatrix`, `LGT.YangMills.parityComponent`.

## Main results

* `LGT.YangMills.mem_spectrum_iff_parityMatrix`,
  `LGT.YangMills.isLeast_eigenvalues_of_parityMatrix`.
-/

open Matrix

noncomputable section

namespace LGT.YangMills

variable {P : Type*}

/-- The matrix `t (p, 0) (q, 0) ± t (p, 0) (q, 1)` on `P`, with the sign `+` for `r = false` and `-`
for `r = true`. -/
def parityMatrix (t : Matrix (P × Bool) (P × Bool) ℂ) (r : Bool) : Matrix P P ℂ :=
  .of fun p q ↦ t (p, false) (q, false) + (oddSign r : ℂ) * t (p, false) (q, true)

theorem isHermitian_parityMatrix {t : Matrix (P × Bool) (P × Bool) ℂ} (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (r : Bool) :
    (parityMatrix t r).IsHermitian := by
  ext p q
  simp only [parityMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_mul',
    ht.apply]
  rw [← hflip p true q false, Complex.star_def, Complex.conj_ofReal]
  rfl

variable [Fintype P] {t : Matrix (P × Bool) (P × Bool) ℂ}

/-- The even (`r = false`) or odd (`r = true`) component `v (p, 0) ± v (p, 1)` of a vector on
`P × Bool`. -/
def parityComponent (r : Bool) (v : P × Bool → ℂ) (p : P) : ℂ :=
  v (p, false) + (oddSign r : ℂ) * v (p, true)

/-- The matrix `t` acts on the even and on the odd component of a vector by the matrix
`parityMatrix t r`. -/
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
  cases r <;> simp [oddSign] <;> ring

omit [Fintype P] in
theorem eq_of_parityComponent_eq {u v : P × Bool → ℂ}
    (h : ∀ r, parityComponent r u = parityComponent r v) : u = v := by
  funext ⟨p, s⟩
  have hp := congrFun (h false) p
  have hm := congrFun (h true) p
  simp [parityComponent, oddSign] at hp hm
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

/-- A number is an eigenvalue of `t` if and only if it is an eigenvalue of one of the matrices
`parityMatrix t r`. -/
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
    let u : P × Bool → ℂ := fun i ↦ if i.2 then (oddSign r : ℂ) * v i.1 else v i.1
    have hu : u ≠ 0 := fun h' ↦ h₂ (funext fun p ↦ congrFun h' (p, false))
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (eq_of_parityComponent_eq fun s ↦ ?_), hu⟩
    rw [Matrix.mulVecLin_apply, parityComponent_mulVec hflip, parityComponent_smul]
    have hs : parityComponent s u = (1 + (oddSign s : ℂ) * oddSign r) • v := by
      ext p
      simp only [parityComponent, u, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, Matrix.mulVec_smul]
    by_cases h : s = r
    · subst s
      rw [hv, smul_comm]
    · cases r <;> cases s <;> simp_all [oddSign]

/-- If `Re A i i - ∑_{j ≠ i} |A i j| ≥ b` for all `i`, every real eigenvalue of `A` is at least `b`.
-/
theorem le_of_mem_spectrum_of_row_bound {A : Matrix P P ℂ} {b y : ℝ}
    (hy : (y : ℂ) ∈ spectrum ℂ A)
    (h : ∀ i, b + (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤ (A i i).re) : b ≤ y := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hy
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hy
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hi
  have he := (Complex.re_le_norm _).trans hi
  rw [Complex.sub_re, Complex.ofReal_re] at he
  linarith [h i]

/-- If all rows of `A` have the sum `z`, then `z` is an eigenvalue of `A`. -/
theorem mem_spectrum_of_row_sum [Nonempty P] {A : Matrix P P ℂ} {z : ℂ}
    (h : ∀ i, ∑ j, A i j = z) : z ∈ spectrum ℂ A := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  have hn : (fun _ : P ↦ (1 : ℂ)) ≠ 0 :=
    fun h' ↦ one_ne_zero (congrFun h' (Classical.arbitrary P))
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, h]), hn⟩

/-- Let `t` be Hermitian and invariant under the exchange. If `Re A i i - ∑_{j ≠ i} |A i j| ≥ b` for
both matrices `A = parityMatrix t s` and the rows of one of them all have the sum `b`, then `b` is
the least eigenvalue of `t`. -/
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
