/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VillainWilson
import LGTLean.Net.IntegerGaussian.Precision

/-!
# Comparing Wilson currents and couplings

We use the integer sheets of the Villain integral,
arXiv:2107.04021v2, lines 406–434. The displaced Gaussian inequalities
of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Theorem 2.1
and lines 916–971, give comparisons for a change of the current, the
precision, or the boundary map. The matrix being compared is the
precision in the Fourier expansion on face fields.
-/

open Matrix ManyBody.IntegerGaussian

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] (D : Matrix E F ℤ)
    {A B : Matrix F F ℝ}

/-- The product inequality (4a) of arXiv:1502.04796v3 applied to
the Wilson integrals with two orientations of a second current. -/
theorem wilson_mul_sq_le (hA : A.PosDef) (J K : E → ℤ) :
    wilson D A J ^ 2 * wilson D A K ^ 2 ≤ wilson D A (J + K) * wilson D A (J - K) := by
  have hn := mul_nonneg (wilson_mem_Icc D hA (J + K)).1 (wilson_mem_Icc D hA (J - K)).1
  by_cases hJ : ∃ z, D *ᵥ z = J
  case neg => simpa [wilson_eq_zero D hA hJ] using hn
  by_cases hK : ∃ z, D *ᵥ z = K
  case neg => simpa [wilson_eq_zero D hA hK] using hn
  obtain ⟨z, rfl⟩ := hJ
  obtain ⟨w, rfl⟩ := hK
  rw [← mulVec_add, ← mulVec_sub]
  simp only [wilson_boundary D hA, embed_add, embed_sub]
  exact subgroupRatio_mul_sq_le _ hA _ _

/-- The arithmetic mean inequality (4c) of arXiv:1502.04796v3
for the two relative orientations. -/
theorem wilson_mul_le (hA : A.PosDef) (J K : E → ℤ) :
    wilson D A J * wilson D A K ≤ (wilson D A (J + K) + wilson D A (J - K)) / 2 := by
  have hp := (wilson_mem_Icc D hA (J + K)).1
  have hm := (wilson_mem_Icc D hA (J - K)).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (wilson_mul_sq_le D hA J K).trans
    (by nlinarith [sq_nonneg (wilson D A (J + K) - wilson D A (J - K))])

theorem wilson_pow_four_le (hA : A.PosDef) (J : E → ℤ) :
    wilson D A J ^ 4 ≤ wilson D A (2 • J) := by
  have h := wilson_mul_sq_le D hA J J
  rw [sub_self, wilson_zero D hA, mul_one, ← pow_add] at h
  rw [two_nsmul]
  exact h

/-- Increasing the precision on integer sheets decreases every Wilson
expectation. In particular a diagonal increase may be supported on a
single plaquette. See arXiv:1502.04796v3, Proposition 4.2. -/
theorem wilson_antitone (hA : A.PosDef) (hBA : (B - A).PosSemidef) (J : E → ℤ) :
    wilson D B J ≤ wilson D A J := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hBA
  by_cases h : ∃ z, D *ᵥ z = J
  · obtain ⟨z, rfl⟩ := h
    rw [wilson_boundary D hB, wilson_boundary D hA]
    exact subgroupRatio_antitone _ hA hBA _
  · rw [wilson_eq_zero D hB h, wilson_eq_zero D hA h]

/-- Comparison in the original Villain action. Increasing the
precision on real face angles increases the Wilson expectation.
The common factor from Poisson summation cancels in the ratio.
See arXiv:1502.04796v3, lines 916–952. -/
theorem wilson_inv_mono [DecidableEq F] (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B - A).PosSemidef) (J : E → ℤ) :
    wilson D A⁻¹ J ≤ wilson D B⁻¹ J := by
  by_cases h : ∃ z, D *ᵥ z = J
  · obtain ⟨z, rfl⟩ := h
    rw [wilson_boundary D hA.inv, wilson_boundary D hB.inv]
    exact subgroupRatio_inv_mono _ hA hB hBA _
  · rw [wilson_eq_zero D hA.inv h, wilson_eq_zero D hB.inv h]

/-- Releasing link constraints can only increase the Wilson expectation
of the boundary of the same sheet. For example, one can retain only a
subset of the rows of the boundary matrix. This is the subgroup comparison
in arXiv:1502.04796v3, lines 954–971. -/
theorem wilson_le_of_closedSheets_le {E' : Type*} [Fintype E'] (D' : Matrix E' F ℤ)
    (hA : A.PosDef) (h : closedSheets D ≤ closedSheets D') (z : F → ℤ) :
    wilson D A (D *ᵥ z) ≤ wilson D' A (D' *ᵥ z) := by
  rw [wilson_boundary D hA, wilson_boundary D' hA]
  exact subgroupRatio_mono hA h _

/-- The extra cost of one further copy of the current can be
bounded by applying (4a) of arXiv:1502.04796v3 to two successive
multiples. The proof uses positivity only for currents that bound. -/
theorem le_wilson_succ (hA : A.PosDef) (J : E → ℤ) (n : ℕ) :
    wilson D A (n • J) * wilson D A J ^ (2 * n + 1) ≤ wilson D A ((n + 1) • J) := by
  by_cases h : ∃ z, D *ᵥ z = J
  case neg =>
    rw [wilson_eq_zero D hA h, zero_pow (by omega : 2 * n + 1 ≠ 0), mul_zero]
    exact (wilson_mem_Icc D hA _).1
  obtain ⟨z, rfl⟩ := h
  have hp (m : ℕ) : 0 < wilson D A (m • (D *ᵥ z)) := by
    apply (wilson_pos_iff D hA _).mpr
    exact ⟨m • z, map_nsmul D.mulVecLin m z⟩
  induction n with
  | zero => simp [wilson_zero D hA]
  | succ n ih =>
    have hq := wilson_mul_sq_le D hA ((n + 1) • (D *ᵥ z)) (D *ᵥ z)
    rw [← succ_nsmul, show (n + 1) • (D *ᵥ z) - D *ᵥ z = n • (D *ᵥ z) by
      rw [succ_nsmul, add_sub_cancel_right]] at hq
    apply le_of_mul_le_mul_right _ (hp n)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add]
    refine le_trans ?_ hq
    convert mul_le_mul_of_nonneg_left ih
      (mul_nonneg (hp (n + 1)).le (sq_nonneg (wilson D A (D *ᵥ z)))) using 1 <;> ring

/-- The cost `−log W(nJ)` is at most quadratic in the charge for
a current of positive expectation. This form also covers currents
that do not bound an integer sheet. -/
theorem wilson_pow_sq_le (hA : A.PosDef) (J : E → ℤ) (n : ℕ) :
    wilson D A J ^ (n ^ 2) ≤ wilson D A (n • J) := by
  induction n with
  | zero => simp [wilson_zero D hA]
  | succ n ih =>
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add]
    exact (mul_le_mul_of_nonneg_right ih
      (pow_nonneg (wilson_mem_Icc D hA J).1 _)).trans (le_wilson_succ D hA J n)

end LGT.Villain
