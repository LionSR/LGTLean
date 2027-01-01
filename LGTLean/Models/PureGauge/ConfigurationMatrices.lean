/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Net.MatrixNet
import LGTLean.Net.SpectralFlow.SectorOrbit

/-!
# Local translations of link configurations

A configuration supported on a set of links gives a permutation matrix in that region.
Averaging translations over one group variable gives a self-adjoint contraction when inversion
of that variable inverts the translation. These facts put electric and star terms in the
matrix net with a bound independent of the order of the gauge group.
-/

open Matrix ManyBody ManyBody.SpectralFlow Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

variable {G K V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V]

theorem regularRep_mulVec (u : G) (f : G → ℂ) (g : G) :
    (regularRep ℂ G u *ᵥ f) g = f (u⁻¹ * g) := by
  rw [regularRep_eq_permMatrix, permMatrix_mulVec]
  rfl

theorem star_regularRep (u : G) : star (regularRep ℂ G u) = regularRep ℂ G u⁻¹ := by
  rw [star_eq_conjTranspose, regularRep_eq_permMatrix, conjTranspose_permMatrix,
    regularRep_eq_permMatrix]
  congr 1
  ext x
  simp

/-- Independent translations trivial outside a region act in its local algebra. -/
theorem regularRep_mem_supportedOperators {u : V → G} {S : Finset V}
    (hu : ∀ v ∉ S, u v = 1) :
    regularRep ℂ (V → G) u ∈ supportedOperators (fun _ : V ↦ G) S := by
  refine ⟨fun g k ⟨v, hv, hne⟩ ↦ ?_, fun g k g' k' hg hk ho ho' ↦ ?_⟩
  · have h : g ≠ u * k := fun he ↦ hne (by rw [he, Pi.mul_apply, hu v hv, one_mul])
    simp [regularRep, h]
  · have h1 (a b : V → G) (h : ∀ v ∉ S, a v = b v) :
        a = u * b ↔ ∀ v ∈ S, a v = u v * b v := by
      refine ⟨fun he v _ ↦ by rw [he, Pi.mul_apply], fun he ↦ funext fun v ↦ ?_⟩
      rw [Pi.mul_apply]
      by_cases hv : v ∈ S
      · exact he v hv
      · rw [hu v hv, one_mul, h v hv]
    have h2 : g = u * k ↔ g' = u * k' := by
      rw [h1 g k ho, h1 g' k' ho']
      exact forall_congr' fun v ↦ forall_congr' fun hv ↦ by rw [hg v hv, hk v hv]
    simp [regularRep, h2]

/-- A translation shifts the value of a homomorphic label by the translated element's label. -/
theorem labelTest_mul_regularRep [Group K] [DecidableEq K] (q : G →* K) (u : G) (a : K) :
    labelTest q (q u * a) * regularRep ℂ G u = regularRep ℂ G u * labelTest q a := by
  ext g k
  rw [labelTest, labelTest, diagonal_mul, mul_diagonal]
  by_cases he : g = u * k
  · simp [he, map_mul, mul_comm]
  · simp [regularRep, he]

/-- Translations in the kernel of a label preserve every sector. -/
theorem commute_labelTest_regularRep [Group K] [DecidableEq K] (q : G →* K)
    {u : G} (hu : q u = 1) (a : K) : Commute (labelTest q a) (regularRep ℂ G u) := by
  have h := labelTest_mul_regularRep q u a
  rw [hu, one_mul] at h
  exact h

section Mean

variable [Group K] [Fintype K]

/-- The mean of translations parametrized by one finite group variable. -/
def meanTranslation (u : K → G) : Matrix G G ℂ :=
  (Fintype.card K : ℝ)⁻¹ • ∑ x, regularRep ℂ G (u x)

theorem meanTranslation_selfAdjoint {u : K → G} (hu : ∀ x, u x⁻¹ = (u x)⁻¹) :
    IsSelfAdjoint (meanTranslation u) := by
  unfold IsSelfAdjoint meanTranslation
  rw [star_smul, star_trivial, star_sum]
  simp only [star_regularRep, ← hu]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv K) fun x ↦ regularRep ℂ G (u x))

theorem norm_meanTranslation_le (u : K → G) : ‖meanTranslation u‖ ≤ 1 := by
  have h : 0 < (Fintype.card K : ℝ) := by positivity
  rw [meanTranslation, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ ↦
    (CStarRing.norm_of_mem_unitary (regularRep_mem_unitaryGroup G (u x))).le))
    (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ h.ne']

omit [Group K] in
theorem meanTranslation_mem_supportedOperators {u : K → V → G} {S : Finset V}
    (hu : ∀ x v, v ∉ S → u x v = 1) :
    meanTranslation u ∈ supportedOperators (fun _ : V ↦ G) S := by
  unfold meanTranslation
  rw [← Complex.coe_smul]
  exact (supportedOperators _ _).smul_mem (sum_mem fun x _ ↦
    regularRep_mem_supportedOperators (hu x)) _

theorem meanTranslation_mulVec {u : K → G} (hu : ∀ x, u x⁻¹ = (u x)⁻¹) (f : G → ℂ) (g : G) :
    (meanTranslation u *ᵥ f) g = (Fintype.card K : ℂ)⁻¹ * ∑ x, f (u x * g) := by
  rw [meanTranslation, ← Complex.coe_smul, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [regularRep_mulVec, ← hu]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv K) fun x ↦ f (u x * g))

/-- For a group action the mean is an orthogonal projection, including for nonfaithful actions. -/
theorem meanTranslation_projection {u : K → G} (hu : ∀ x, u x⁻¹ = (u x)⁻¹)
    (hm : ∀ x y, u (x * y) = u x * u y) : IsStarProjection (meanTranslation u) := by
  refine ⟨?_, meanTranslation_selfAdjoint hu⟩
  have h1 (x : K) : regularRep ℂ G (u x) * meanTranslation u = meanTranslation u := by
    rw [meanTranslation, Matrix.mul_smul, Matrix.mul_sum]
    simp only [← map_mul, ← hm]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft x) fun y ↦ regularRep ℂ G (u y))
  change meanTranslation u * meanTranslation u = meanTranslation u
  conv_lhs => lhs; rw [meanTranslation]
  rw [Matrix.smul_mul, Matrix.sum_mul, sum_congr rfl (fun x _ ↦ h1 x), sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end Mean

end LGT.GroupElement

end
