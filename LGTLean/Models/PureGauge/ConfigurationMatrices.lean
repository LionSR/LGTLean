/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Net.MatrixNet
import LGTLean.Net.SpectralFlow.SectorOrbit

/-!
# Translations of link configurations as local matrices

Setting: a finite group `G` and a finite set `V`, for instance the links of a lattice. Matrices
with rows and columns indexed by the configurations `V → G` act on functions of the configuration.
For a region `S ⊆ V`, the algebra `supportedOperators (fun _ ↦ G) S` consists of the matrices that
act only on the coordinates in `S`. The left translation by `u` is the permutation matrix
`λ(u) = regularRep ℂ (V → G) u`, with `(λ(u) f)(g) = f(u⁻¹ g)`.

The file proves that `λ(u)` belongs to the algebra of `S` if `u_v = 1` outside `S`. It then
considers means `|K|⁻¹ ∑_{x ∈ K} λ(u(x))` over a finite group `K`. If `u(x⁻¹) = u(x)⁻¹` the mean
is self-adjoint, its norm is always at most `1`, and if `u` is a homomorphism it is an orthogonal
projection. The electric terms and the vertex terms of lattice gauge theory with a finite gauge
group are such means. The bound on the norm does not depend on the order of the group.

## Main definitions

* `LGT.GroupElement.meanTranslation`

## Main results

* `LGT.GroupElement.regularRep_mem_supportedOperators`
* `LGT.GroupElement.meanTranslation_selfAdjoint`, `LGT.GroupElement.norm_meanTranslation_le`,
  `LGT.GroupElement.meanTranslation_projection`
-/

open Matrix ManyBody ManyBody.SpectralFlow Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

variable {G K V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V]

/-- The translation acts on functions by `(λ(u) f)(g) = f(u⁻¹ g)`. -/
theorem regularRep_mulVec (u : G) (f : G → ℂ) (g : G) :
    (regularRep ℂ G u *ᵥ f) g = f (u⁻¹ * g) := by
  rw [regularRep_eq_permMatrix, permMatrix_mulVec]
  rfl

/-- The adjoint of the translation by `u` is the translation by `u⁻¹`. -/
theorem star_regularRep (u : G) : star (regularRep ℂ G u) = regularRep ℂ G u⁻¹ := by
  rw [star_eq_conjTranspose, regularRep_eq_permMatrix, conjTranspose_permMatrix,
    regularRep_eq_permMatrix]
  congr 1
  ext x
  simp

/-- The translation by a configuration `u` with `u_v = 1` for `v ∉ S` belongs to the algebra of
the region `S`. -/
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

/-- For a homomorphism `q : G → K` let `P_a` be the projection onto the functions supported where
`q = a` (`labelTest q a`). Then `P_{q(u) a} λ(u) = λ(u) P_a`. -/
theorem labelTest_mul_regularRep [Group K] [DecidableEq K] (q : G →* K) (u : G) (a : K) :
    labelTest q (q u * a) * regularRep ℂ G u = regularRep ℂ G u * labelTest q a := by
  ext g k
  rw [labelTest, labelTest, diagonal_mul, mul_diagonal]
  by_cases he : g = u * k
  · simp [he, map_mul, mul_comm]
  · simp [regularRep, he]

/-- If `q(u) = 1`, then the translation by `u` commutes with the projections onto the sets
`q = a`. -/
theorem commute_labelTest_regularRep [Group K] [DecidableEq K] (q : G →* K)
    {u : G} (hu : q u = 1) (a : K) : Commute (labelTest q a) (regularRep ℂ G u) := by
  have h := labelTest_mul_regularRep q u a
  rw [hu, one_mul] at h
  exact h

section Mean

variable [Group K] [Fintype K]

/-- The mean `|K|⁻¹ ∑_{x ∈ K} λ(u(x))` of the translations by the elements `u(x)` of `G`. -/
def meanTranslation (u : K → G) : Matrix G G ℂ :=
  (Fintype.card K : ℝ)⁻¹ • ∑ x, regularRep ℂ G (u x)

/-- The mean of the translations by `u(x)` is self-adjoint if `u(x⁻¹) = u(x)⁻¹` for all `x`. -/
theorem meanTranslation_selfAdjoint {u : K → G} (hu : ∀ x, u x⁻¹ = (u x)⁻¹) :
    IsSelfAdjoint (meanTranslation u) := by
  unfold IsSelfAdjoint meanTranslation
  rw [star_smul, star_trivial, star_sum]
  simp only [star_regularRep, ← hu]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv K) fun x ↦ regularRep ℂ G (u x))

/-- A mean of translations has operator norm at most `1`. -/
theorem norm_meanTranslation_le (u : K → G) : ‖meanTranslation u‖ ≤ 1 := by
  have h : 0 < (Fintype.card K : ℝ) := by positivity
  rw [meanTranslation, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ ↦
    (CStarRing.norm_of_mem_unitary (regularRep_mem_unitaryGroup G (u x))).le))
    (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ h.ne']

omit [Group K] in
/-- If `u(x)_v = 1` for all `x` and all `v ∉ S`, then the mean of the translations belongs to the
algebra of the region `S`. -/
theorem meanTranslation_mem_supportedOperators {u : K → V → G} {S : Finset V}
    (hu : ∀ x v, v ∉ S → u x v = 1) :
    meanTranslation u ∈ supportedOperators (fun _ : V ↦ G) S := by
  unfold meanTranslation
  rw [← Complex.coe_smul]
  exact (supportedOperators _ _).smul_mem (sum_mem fun x _ ↦
    regularRep_mem_supportedOperators (hu x)) _

/-- If `u(x⁻¹) = u(x)⁻¹`, then the mean of the translations maps `f` to `g ↦ |K|⁻¹ ∑_x f(u(x) g)`.
-/
theorem meanTranslation_mulVec {u : K → G} (hu : ∀ x, u x⁻¹ = (u x)⁻¹) (f : G → ℂ) (g : G) :
    (meanTranslation u *ᵥ f) g = (Fintype.card K : ℂ)⁻¹ * ∑ x, f (u x * g) := by
  rw [meanTranslation, ← Complex.coe_smul, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [regularRep_mulVec, ← hu]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv K) fun x ↦ f (u x * g))

/-- If `u(x⁻¹) = u(x)⁻¹` and `u(x y) = u(x) u(y)`, then the mean of the translations by `u(x)` is
an orthogonal projection. The homomorphism `u` need not be injective. -/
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
