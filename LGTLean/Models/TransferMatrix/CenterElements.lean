/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.CommutatorMeasure
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The centre of `SU(N)` is finite

Let `z` be a central element of `SU(N)`. Every unitary matrix is a phase times an element of
`SU(N)`, so `z` commutes with all unitary matrices, in particular with the diagonal and the
permutation matrices. Hence `z = c · 1`, and `det z = 1` gives `c^N = 1`. So the centre is finite,
and there is `δ > 0` such that `‖z w⁻¹ - 1‖ ≥ δ` for different central elements `z`, `w`, in the
Frobenius norm (`dist1`).

## Main results

* `LGT.TransferMatrix.exists_eq_smul_one_of_mem_center`, `LGT.TransferMatrix.finite_center`,
  `LGT.TransferMatrix.exists_center_separation`
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A central element of `SU(N)` commutes with all unitary matrices. -/
theorem commute_of_mem_center [Nonempty n] {z : specialUnitaryGroup n ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : (z : Matrix n n ℂ) * U = U * z := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hdet : ‖U.det‖ = 1 := by
    have h1 := congrArg det (mem_unitaryGroup_iff.1 hU)
    rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, Complex.star_def,
      Complex.mul_conj'] at h1
    have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq U.det (Nat.pos_of_ne_zero hN)
  have hcn : ‖c‖ = 1 := by
    have h1 := congrArg norm hc
    rw [norm_pow, hdet] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hN).1 h1
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hcn]; exact one_ne_zero)
  have hmem : c⁻¹ • U ∈ specialUnitaryGroup n ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · have h1 := mem_unitaryGroup_iff.1 hU
      rw [star_smul, smul_mul_smul_comm, h1, Complex.star_def, Complex.mul_conj', norm_inv, hcn]
      simp
    · rw [det_smul, inv_pow, hc, inv_mul_cancel₀]
      exact norm_ne_zero_iff.1 (by rw [hdet]; exact one_ne_zero)
  have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨_, hmem⟩)
  have h2 : (c⁻¹ • U) * (z : Matrix n n ℂ) = (z : Matrix n n ℂ) * (c⁻¹ • U) := h1
  rw [Matrix.smul_mul, Matrix.mul_smul] at h2
  exact (smul_right_injective _ (inv_ne_zero hc0) h2).symm

/-- **A central element of `SU(N)` is a multiple `c · 1` of the identity**, with `c^N = 1`, for
`N ≥ 1`. -/
theorem exists_eq_smul_one_of_mem_center [Nonempty n] {z : specialUnitaryGroup n ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) :
    ∃ c : ℂ, c ^ Fintype.card n = 1 ∧ (z : Matrix n n ℂ) = c • 1 := by
  obtain ⟨hUU, hdet⟩ := mem_specialUnitaryGroup_iff.1 z.property
  obtain ⟨V, θ, hV, hV', hUV⟩ := RepFunctions.exists_eq_conj_diagonal_exp hUU
  set φ : n → ℂ := fun i ↦ Complex.exp (θ i * Complex.I) with hφ
  have h1 := commute_of_mem_center hz (mem_unitaryGroup_iff.2 hV')
  have h2 : (z : Matrix n n ℂ) = diagonal φ := by
    have h3 : V * (z : Matrix n n ℂ) = V * diagonal φ := by
      rw [← h1]
      conv_lhs => rw [hUV]
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    calc (z : Matrix n n ℂ) = Vᴴ * (V * z) := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ = _ := by rw [h3, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have h4 : ∀ i j, φ i = φ j := fun i j ↦ by
    have hP : (Equiv.swap i j).permMatrix ℂ ∈ unitaryGroup n ℂ := by
      refine mem_unitaryGroup_iff.2 ?_
      rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
      simp
    have h5 := congrFun (congrFun (commute_of_mem_center hz hP) i) j
    rw [h2, diagonal_mul, mul_diagonal] at h5
    have h6 : (Equiv.swap i j).permMatrix ℂ i j = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [h6, mul_one, one_mul] at h5
    exact h5
  obtain ⟨i⟩ := ‹Nonempty n›
  have h5 : (z : Matrix n n ℂ) = φ i • 1 := by
    rw [h2, smul_one_eq_diagonal]
    exact congrArg diagonal (funext fun j ↦ h4 j i)
  refine ⟨φ i, ?_, h5⟩
  rw [h5, det_smul, det_one, mul_one] at hdet
  exact hdet

/-- **The centre of `SU(N)` is finite.** -/
theorem finite_center : (Subgroup.center (specialUnitaryGroup n ℂ) :
    Set (specialUnitaryGroup n ℂ)).Finite := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Set.toFinite _
  obtain ⟨i⟩ := id hn
  have hN : 0 < Fintype.card n := Fintype.card_pos
  refine Set.Finite.of_finite_image (f := fun z ↦ (z : Matrix n n ℂ) i i) ?_ ?_
  · refine (Polynomial.nthRoots (Fintype.card n) (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_eq_smul_one_of_mem_center hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
    dsimp only
    rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hc]
  · intro z hz w hw h
    obtain ⟨c, -, h1⟩ := exists_eq_smul_one_of_mem_center hz
    obtain ⟨d, -, h2⟩ := exists_eq_smul_one_of_mem_center hw
    dsimp only at h
    rw [h1, h2, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h
    exact Subtype.ext (by rw [h1, h2, h])

/-- **The central elements are separated**: there is `δ > 0` with `‖z w⁻¹ - 1‖ ≥ δ` for all
different central elements `z`, `w` of `SU(N)`. -/
theorem exists_center_separation : ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
      ∀ w ∈ Subgroup.center (specialUnitaryGroup n ℂ), z ≠ w → δ ≤ dist1 (z * w⁻¹) := by
  have hf := finite_center (n := n)
  have h1 : ∀ z : specialUnitaryGroup n ℂ, z ≠ 1 → 0 < dist1 z := fun z hz ↦ by
    refine lt_of_le_of_ne (dist1_nonneg z) fun h ↦ hz ?_
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h.symm))
  set A := (hf.toFinset.erase 1) with hA
  rcases A.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz w hw hzw ↦ ?_⟩
    have h2 : z * w⁻¹ ∈ A := Finset.mem_erase.2 ⟨fun h ↦ hzw (mul_inv_eq_one.1 h),
      hf.mem_toFinset.2 ((Subgroup.center _).mul_mem hz ((Subgroup.center _).inv_mem hw))⟩
    rw [h] at h2
    simp at h2
  · refine ⟨A.inf' h dist1, ?_, fun z hz w hw hzw ↦ Finset.inf'_le _ (Finset.mem_erase.2
      ⟨fun h ↦ hzw (mul_inv_eq_one.1 h),
        hf.mem_toFinset.2 ((Subgroup.center _).mul_mem hz ((Subgroup.center _).inv_mem hw))⟩)⟩
    rw [Finset.lt_inf'_iff]
    exact fun z hz ↦ h1 z (Finset.mem_erase.1 hz).1

end LGT.TransferMatrix
