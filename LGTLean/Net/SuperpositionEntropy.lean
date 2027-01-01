/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchmidtEntropy

/-!
# The entropy of a superposition of finitely many vectors

Let `Ω = ∑_j z_j Ω_j` be a superposition of `q` vectors with `∑_j |z_j|² ≤ 1` and `‖Ω_j‖ ≤ 1`. Then
for every bipartition

`S(Ω) ≤ ∑_j S(Ω_j) + q log q`

(`LGT.SiteEntropy.entanglementEntropy_sum_smul_le`), in any number of dimensions. The vectors
need not be orthogonal. So if `q` vectors satisfy an area law, then all vectors in their
span do, with a constant that is larger by a factor of the order `q`.

*Proof.* The matrix `M = ∑_j z_j M_j` of the coefficients is `N B` with the matrix `N` that has the
`M_j` as blocks of columns and a contraction `B`, so its weighted entropy is at most that of `N`
(`LGT.SiteEntropy.weightedEntropy_mul_le`). The operator `N Nᴴ` is the sum of the `M_j M_jᴴ`, and
the entropy of a sum of `q` positive operators is at most the sum of the entropies and that of the
weights.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

section Finite

variable {m n J : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype J]

/-- The entropy of `q` weights with the sum `W` is at most `W log q`. -/
theorem sum_negMulLog_sub_le [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ j, Real.negMulLog (w j) - Real.negMulLog (∑ j, w j) ≤
      (∑ j, w j) * Real.log (Fintype.card J) := by
  have hq : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have h1 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : J ↦ (Fintype.card J : ℝ)⁻¹) (p := w) (fun _ _ ↦ by positivity)
    (by simp [hq.ne']) fun j _ ↦ hw j
  simp only [smul_eq_mul, ← Finset.mul_sum] at h1
  have h2 : Real.negMulLog ((Fintype.card J : ℝ)⁻¹ * ∑ j, w j) =
      (Fintype.card J : ℝ)⁻¹ *
        (Real.negMulLog (∑ j, w j) + (∑ j, w j) * Real.log (Fintype.card J)) := by
    rw [Real.negMulLog_mul, Real.negMulLog, Real.log_inv]
    ring
  rw [h2] at h1
  linarith [le_of_mul_le_mul_left h1 (inv_pos.2 hq)]

/-- **The weighted entropy of a superposition** is at most the sum of the weighted entropies and the
entropy of the weights `p_j = tr M_j M_jᴴ`. -/
theorem weightedEntropy_sum_smul_le_add [DecidableEq J] {z : J → ℂ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ 1)
    (M : J → Matrix m n ℂ) :
    weightedEntropy (∑ j, z j • M j) ≤ ∑ j, weightedEntropy (M j) +
      (∑ j, Real.negMulLog (M j * (M j)ᴴ).trace.re -
        Real.negMulLog (∑ j, (M j * (M j)ᴴ).trace.re)) := by
  set N : Matrix m (J × n) ℂ := .of fun i p ↦ M p.1 i p.2 with hN
  set B : Matrix (J × n) n ℂ := .of fun p s ↦ if p.2 = s then z p.1 else 0 with hB
  have hNB : ∑ j, z j • M j = N * B := by
    ext i s
    simp [hN, hB, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, mul_comm]
  have hBB : Bᴴ * B = ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ) • 1 := by
    ext s s'
    simp only [hB, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases eq_or_ne s s' with rfl | h
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
    · rw [ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases h1 : t = s
      · rw [ite_eq_right (fun h2 : t = s' ↦ h (h1.symm.trans h2)), mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]
  have hB1 : ‖B‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self B
    have h2 : ‖Bᴴ * B‖ ≤ 1 := by
      rw [hBB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg (1 : Matrix n n ℂ) zero_le_one).2 le_rfl
      nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
    nlinarith [norm_nonneg B]
  rw [hNB]
  refine (weightedEntropy_mul_le N hB1).trans ?_
  -- the entropy of the sum of the `M_j M_jᴴ`
  have hsum : N * Nᴴ = ∑ j, M j * (M j)ᴴ := by
    ext i i'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  have hpos : ∀ j, (M j * (M j)ᴴ).PosSemidef := fun j ↦ posSemidef_self_mul_conjTranspose _
  have h1 := vonNeumannEntropy_sum_le Finset.univ (fun j ↦ M j * (M j)ᴴ) hpos
  have h2 : (N * Nᴴ).trace.re = ∑ j, (M j * (M j)ᴴ).trace.re := by
    rw [hsum, Matrix.trace_sum, Complex.re_sum]
  simp only [weightedEntropy, Finset.sum_sub_distrib]
  rw [vonNeumannEntropy_congr hsum _ (posSemidef_sum _ fun j _ ↦ hpos j).isHermitian, h2]
  linarith

/-- **The weighted entropy of a superposition**, for matrices of coefficients with `‖M_j‖₂² ≤ 1`. -/
theorem weightedEntropy_sum_smul_le [DecidableEq J] [Nonempty J] {z : J → ℂ}
    (hz : ∑ j, ‖z j‖ ^ 2 ≤ 1) (M : J → Matrix m n ℂ)
    (hM : ∀ j, (M j * (M j)ᴴ).trace.re ≤ 1) :
    weightedEntropy (∑ j, z j • M j) ≤
      ∑ j, weightedEntropy (M j) + Fintype.card J * Real.log (Fintype.card J) := by
  have h1 := weightedEntropy_sum_smul_le_add hz M
  have h3 := sum_negMulLog_sub_le fun j ↦
    (Complex.le_def.1 (posSemidef_self_mul_conjTranspose (M j)).trace_nonneg).1
  have h4 : ∑ j, (M j * (M j)ᴴ).trace.re ≤ Fintype.card J := by
    refine (Finset.sum_le_sum fun j _ ↦ hM j).trans ?_
    simp
  have h5 : 0 ≤ Real.log (Fintype.card J) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  linarith

end Finite

/-- **The entropy of a superposition.** For `∑_j |z_j|² ≤ 1` and vectors of coefficients `Ω_j`
whose finite sections have norm at most one, `S(∑_j z_j Ω_j) ≤ ∑_j S(Ω_j) + q log q` with the
number `q` of the vectors. -/
theorem entanglementEntropy_sum_smul_le {X Y J : Type*} [Fintype J] [Nonempty J] {z : J → ℂ}
    (hz : ∑ j, ‖z j‖ ^ 2 ≤ 1) (Ω : J → X → Y → ℂ)
    (hΩ : ∀ j (s : Finset (X × Y)), ∑ p ∈ s, ‖Ω j p.1 p.2‖ ^ 2 ≤ 1) :
    entanglementEntropy (fun x y ↦ ∑ j, z j * Ω j x y) ≤ ∑ j, entanglementEntropy (Ω j) +
      ENNReal.ofReal (Fintype.card J * Real.log (Fintype.card J)) := by
  classical
  refine entanglementEntropy_le fun k l f g ↦ ?_
  let M : J → Matrix (Fin k) (Fin l) ℂ := fun j ↦ .of fun i s ↦ Ω j (f i) (g s)
  have hM : ∀ j, (M j * (M j)ᴴ).trace.re ≤ 1 := fun j ↦ by
    have h1 := hΩ j (Finset.univ.map (f.prodMap g))
    rw [Finset.sum_map, Fintype.sum_prod_type] at h1
    refine le_trans (le_of_eq ?_) h1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_conj', M, of_apply]
    norm_cast
  have h1 := weightedEntropy_sum_smul_le hz M hM
  have h2 : (∑ j, z j • M j) = .of fun i s ↦ ∑ j, z j * Ω j (f i) (g s) := by
    ext i s
    simp [M, Matrix.sum_apply]
  rw [h2] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
  refine add_le_add ((Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans ?_) le_rfl
  exact Finset.sum_le_sum fun j _ ↦ ofReal_weightedEntropy_le (Ω j) f.injective g.injective

end SiteEntropy

end LGT

end
