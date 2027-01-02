/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochLevels
import LGTLean.Reduction.EigenvalueMatching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lipschitz bounds on Bloch matrices and their eigenvalues

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

If the entries between different sites satisfy `|t (z, i) (0, j)| ≤ M e^{-|z|/4}`, where `|z|` is
the distance from `0` in the graph `hypercubicNeighbours L D`, `L ≥ 2`, then at real momenta

    |blochMatrix t k i j - blochMatrix t k' i j| ≤ 8 D · distanceSum D (1/8) · M ‖k - k'‖.

The entries with `z = 0` do not depend on `k` and are not restricted. By Weyl's inequality the
ordered eigenvalues of Hermitian matrices with such entries are Lipschitz with this constant times
`|Q|`, also where they cross.

## Main results

* `LGT.norm_blochMatrix_sub_blochMatrix_le`: the bound of the entries.
* `LGT.exists_orderedBlochSpectrum_of_lipschitz`: Lipschitz ordered eigenvalues.
-/

open Matrix

noncomputable section

namespace LGT

variable {L D : ℕ}

private theorem norm_phase_sub_phase_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * y) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The phases `blochPhase k z`, which at the torus momenta are `e^{-ik·z}`, satisfy
`|blochPhase k z - blochPhase k' z| ≤ D ‖k - k'‖ |z|` at all real momenta, for `L ≥ 2`. -/
theorem norm_blochPhase_sub_le [NeZero L] [Fact (1 < L)] (k k' : Fin D → ℝ)
    (z : Fin D → ZMod L) :
    ‖blochPhase (fun i ↦ k i) z - blochPhase (fun i ↦ k' i) z‖ ≤
      D * dist k k' * (hypercubicNeighbours L D).dist z 0 := by
  let f (k : Fin D → ℝ) (z : Fin D → ZMod L) : ℝ := ∑ i, k i * (z i).valMinAbs
  have hf (k : Fin D → ℝ) (z : Fin D → ZMod L) :
      momentumPairing (fun i ↦ k i) z = (f k z : ℂ) := by
    simp [momentumPairing, f]
  have hb (w : Fin D → ZMod L) :
      |f k w - f k' w| ≤ D * dist k k' * (hypercubicNeighbours L D).dist w 0 := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin D, dist k k' * (hypercubicNeighbours L D).dist w 0 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_mul, abs_mul]
        apply mul_le_mul _ _ (abs_nonneg _) dist_nonneg
        · rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact norm_le_pi_norm (k - k') i
        · rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast abs_valMinAbs_le_dist w i
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hd : (hypercubicNeighbours L D).dist (-z) 0 = (hypercubicNeighbours L D).dist z 0 := by
    have h := dist_hypercubicNeighbours_add (-z) 0 z
    rw [neg_add_cancel, zero_add, SimpleGraph.dist_comm] at h
    exact h.symm
  have h₁ := norm_phase_sub_phase_le (-f k z) (-f k' z)
  rw [Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, mul_neg, neg_sub_neg, abs_sub_comm] at h₁
  have h₂ := (norm_phase_sub_phase_le (f k (-z)) (f k' (-z))).trans (hb (-z))
  rw [hd] at h₂
  rw [blochPhase, blochPhase, hf, hf, hf, hf, ← sub_div, add_sub_add_comm, norm_div,
    Complex.norm_ofNat, div_le_iff₀ two_pos, mul_two]
  exact (norm_add_le _ _).trans (add_le_add (h₁.trans (hb z)) h₂)

private theorem mul_exp_quarter_le (r : ℝ) :
    r * Real.exp (-(r / 4)) ≤ 8 * Real.exp (-(1 / 8 * r)) := by
  calc
    _ ≤ 8 * Real.exp (r / 8) * Real.exp (-(r / 4)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r / 8)])
        (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

variable {Q : Type*}

/-- **A Lipschitz bound of the Bloch matrices.** If `‖t (z, i) (0, j)‖ ≤ M e^{-|z|/4}` for `z ≠ 0`,
the entries of the Bloch matrices at real momenta are Lipschitz with the constant
`8 D · distanceSum D (1/8) · M`. -/
theorem norm_blochMatrix_sub_blochMatrix_le [NeZero L] [Fact (1 < L)]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ (z : Fin D → ZMod L), z ≠ 0 → ∀ i j, ‖t (z, i) (0, j)‖ ≤
      M * Real.exp (-((hypercubicNeighbours L D).dist z 0 / 4)))
    (k k' : Fin D → ℝ) (i j : Q) :
    ‖blochMatrix t (fun μ ↦ k μ) i j - blochMatrix t (fun μ ↦ k' μ) i j‖ ≤
      (8 * D * distanceSum D (1 / 8) * M) * dist k k' := by
  simp only [blochMatrix, Matrix.of_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z : Fin D → ZMod L,
          (8 * D * M * dist k k') * Real.exp (-(1 / 8 * (hypercubicNeighbours L D).dist 0 z)) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z = 0
      · subst z
        have h : ‖blochPhase (fun i ↦ k i) (0 : Fin D → ZMod L) -
            blochPhase (fun i ↦ k' i) (0 : Fin D → ZMod L)‖ ≤ 0 := by
          simpa using norm_blochPhase_sub_le k k' (0 : Fin D → ZMod L)
        rw [norm_mul, le_antisymm h (norm_nonneg _), zero_mul]
        positivity
      rw [norm_mul]
      refine (mul_le_mul (norm_blochPhase_sub_le k k' z) (ht z hz i j)
        (norm_nonneg _) (by positivity)).trans ?_
      rw [SimpleGraph.dist_comm (u := (0 : Fin D → ZMod L)) (v := z)]
      convert mul_le_mul_of_nonneg_left (mul_exp_quarter_le ((hypercubicNeighbours L D).dist z 0))
        (show 0 ≤ D * M * dist k k' by positivity) using 1 <;> ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left
        (sum_exp_neg_dist_le (L := L) (show (0 : ℝ) < 1 / 8 by norm_num) (0 : Fin D → ZMod L))
        (show 0 ≤ 8 * D * M * dist k k' by positivity) using 1
      ring

section Ordered

variable [Fintype Q] [DecidableEq Q]

/-- If the entries of two Hermitian matrices differ by at most `δ`, their ordered eigenvalues differ
by at most `|Q| δ`. -/
theorem abs_eigenvalues₀_sub_le {A B : Matrix Q Q ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i j, ‖A i j - B i j‖ ≤ δ) (i : Fin (Fintype.card Q)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ Fintype.card Q * δ := by
  rw [abs_sub_comm]
  refine Perturbation.abs_eigenvalues_sub_le (isSymmetric_toEuclideanLin_iff.2 hB)
    (isSymmetric_toEuclideanLin_iff.2 hA) finrank_euclideanSpace (fun x ↦ ?_) i
  rw [← map_sub]
  refine norm_toLp_mulVec_le (M := A - B) (by positivity) ?_ ?_ x
  · intro j
    simpa [nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hd j k)
  · intro j
    simpa [nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hd k j)

/-- A family of Hermitian matrices whose entries are Lipschitz with the constant `A` has continuous
ordered eigenvalues, each Lipschitz with the constant `|Q| A`. -/
theorem exists_orderedBlochSpectrum_of_lipschitz {P : Type*} [PseudoMetricSpace P]
    {M : P → Matrix Q Q ℂ} (hm : ∀ p, (M p).IsHermitian) {A : ℝ} (hA : 0 ≤ A)
    (hd : ∀ p q i j, ‖M p i j - M q i j‖ ≤ A * dist p q) :
    ∃ E, IsOrderedBlochSpectrum M E ∧
      ∀ p q i, |E p i - E q i| ≤ Fintype.card Q * A * dist p q := by
  let E := fun p ↦ (hm p).eigenvalues₀
  have he (p q : P) (i) : |E p i - E q i| ≤ Fintype.card Q * A * dist p q := by
    rw [mul_assoc]
    exact abs_eigenvalues₀_sub_le (hm p) (hm q) (mul_nonneg hA dist_nonneg) (hd p q) i
  refine ⟨E, ⟨continuous_pi fun i ↦ ?_, fun p ↦ (hm p).eigenvalues₀_antitone,
    fun p ↦ (hm p).roots_charpoly_eq_eigenvalues₀⟩, he⟩
  apply LipschitzWith.continuous (K := ⟨Fintype.card Q * A, by positivity⟩)
  exact lipschitzWith_iff_dist_le_mul.2 fun p q ↦ by rw [Real.dist_eq]; exact he p q i

/-- Let `A` and `B` be Hermitian matrices with the characteristic polynomials of `M k` and `M k'`.
If their entries differ by at most `δ`, the ordered eigenvalues of `M k` and `M k'` differ by at
most `|Q| δ`. -/
theorem IsOrderedBlochSpectrum.abs_sub_le_of_hermitian
    {P : Type*} [TopologicalSpace P] {M : P → Matrix Q Q ℂ}
    {E : P → Fin (Fintype.card Q) → ℝ} (h : IsOrderedBlochSpectrum M E)
    {k k' : P} {A B : Matrix Q Q ℂ}
    (hA : A.IsHermitian) (ha : A.charpoly = (M k).charpoly)
    (hB : B.IsHermitian) (hb : B.charpoly = (M k').charpoly)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i j, ‖A i j - B i j‖ ≤ δ)
    (i : Fin (Fintype.card Q)) : |E k i - E k' i| ≤ Fintype.card Q * δ := by
  rw [h.eq_eigenvalues₀ hA ha, h.eq_eigenvalues₀ hB hb]
  exact abs_eigenvalues₀_sub_le hA hB hδ hd i

end Ordered

end LGT
