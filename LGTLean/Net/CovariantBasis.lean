/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Orthonormalizing a family of translates

For a Riesz basis, symmetric orthonormalization preserves all unitary symmetries
permuting the vectors. This includes the infinite lattice with several vectors per cell.
The proof works on the original Hilbert space. If `R` takes vectors to their coordinates
in the given basis, use the positive operator `√(R†R)` on the basis vectors. To check
the commutation with a symmetry, only its matrix elements in the given basis are needed.

This Hilbert space result belongs in QICLean.
-/

open Filter Topology
open scoped InnerProductSpace lp NNReal ComplexOrder

noncomputable section

namespace ManyBody

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : J → H} {c C : ℝ}

private theorem hasSum_sq (a : ℓ²(J, ℂ)) : HasSum (fun j ↦ ‖a j‖ ^ 2) (‖a‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) a

/-- **Synthesis of a Riesz basis.** Every vector has a unique expansion in the family
with square-summable coefficients. The series converges unconditionally. -/
theorem exists_synthesis_equiv (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ (s : Finset J) (a : J → ℂ), c * ∑ j ∈ s, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ s, a j • g j‖ ^ 2 ∧
      ‖∑ j ∈ s, a j • g j‖ ^ 2 ≤ C * ∑ j ∈ s, ‖a j‖ ^ 2)
    (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤) :
    ∃ S : ℓ²(J, ℂ) ≃L[ℂ] H, ∀ a, HasSum (fun j ↦ a j • g j) (S a) := by
  classical
  have hs : ∀ a : ℓ²(J, ℂ), Summable (fun j ↦ a j • g j) := by
    intro a
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 ((hasSum_sq a).summable.mul_left C)
      (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht ↦ ?_⟩
    have h₁ := hs t ht
    rw [← Finset.mul_sum, Real.norm_of_nonneg (by positivity)] at h₁
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h t a).2.trans_lt h₁)
  let T : ℓ²(J, ℂ) →ₗ[ℂ] H :=
    { toFun := fun a ↦ ∑' j, a j • g j
      map_add' := fun a b ↦ by
        simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
          ((hs a).hasSum.add (hs b).hasSum).tsum_eq
      map_smul' := fun r a ↦ by
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          using ((hs a).hasSum.const_smul r).tsum_eq }
  have ht : ∀ a : ℓ²(J, ℂ), c * ‖a‖ ^ 2 ≤ ‖T a‖ ^ 2 ∧ ‖T a‖ ^ 2 ≤ C * ‖a‖ ^ 2 := by
    intro a
    have h₁ : Tendsto (fun s : Finset J ↦ ∑ j ∈ s, ‖a j‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2)) :=
      hasSum_sq a
    have h₂ : Tendsto (fun s : Finset J ↦ ∑ j ∈ s, a j • g j) atTop (𝓝 (T a)) :=
      (hs a).hasSum
    exact ⟨le_of_tendsto_of_tendsto' (h₁.const_mul c) (h₂.norm.pow 2) (fun s ↦ (h s a).1),
      le_of_tendsto_of_tendsto' (h₂.norm.pow 2) (h₁.const_mul C) (fun s ↦ (h s a).2)⟩
  let S := T.mkContinuous (Real.sqrt C) fun a ↦ le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt hC]; exact (ht a).2) (by positivity)
  have hS : AntilipschitzWith (⟨(Real.sqrt c)⁻¹, by positivity⟩ : ℝ≥0) S := by
    refine S.antilipschitz_of_bound fun a ↦ ?_
    change ‖a‖ ≤ (Real.sqrt c)⁻¹ * ‖T a‖
    rw [le_inv_mul_iff₀ (by positivity)]
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hc.le]; exact (ht a).1) (norm_nonneg _)
  have he : ∀ j, S (lp.single 2 j 1) = g j := by
    intro j
    change ∑' k, (lp.single (E := fun _ : J ↦ ℂ) 2 j 1) k • g k = g j
    rw [tsum_eq_single j (fun k hk ↦ by rw [lp.single_apply_ne _ _ _ hk, zero_smul]),
      lp.single_apply_self, one_smul]
  have hr : S.toLinearMap.range = ⊤ := by
    rw [eq_top_iff, ← hd]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ ⟨_, he j⟩))
      (hS.isClosed_range S.uniformContinuous)
  exact ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.2 hS.injective) hr,
    fun a ↦ (hs a).hasSum⟩

omit [CompleteSpace H] in
/-- Matrix elements against a total family determine a vector. -/
theorem eq_of_inner_eq_of_total
    (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤)
    {x y : H} (h : ∀ j, ⟪x, g j⟫_ℂ = ⟪y, g j⟫_ℂ) : x = y := by
  have he : innerSL ℂ x = innerSL ℂ y := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd) ?_
    rintro _ ⟨j, rfl⟩
    exact h j
  exact ext_inner_right ℂ fun z ↦ DFunLike.congr_fun he z

open scoped InnerProduct

private theorem exists_covariant_basis_of_map {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (R : H →L[ℂ] K) (hi : Function.Injective R)
    [DecidableEq J] (hR : ∀ i j, ⟪R (g i), R (g j)⟫_ℂ = if i = j then 1 else 0)
    (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤) :
    ∃ b : HilbertBasis J ℂ H, ∀ (V : H ≃ₗᵢ[ℂ] H) (σ : Equiv.Perm J),
      (∀ j, V (g j) = g (σ j)) → ∀ j, V (b j) = b (σ j) := by
  let B := R† ∘L R
  let P := CFC.sqrt B
  have hB : 0 ≤ B := (ContinuousLinearMap.isPositive_adjoint_comp_self R).nonneg
  have hP : P† = P := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).adjoint_eq
  have hP₂ : P * P = B := CFC.sqrt_mul_sqrt_self B hB
  have hinner : ∀ x y, ⟪P x, P y⟫_ℂ = ⟪R x, R y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_left, hP,
      ← mul_apply_eq_comp, hP₂]
    exact ContinuousLinearMap.adjoint_inner_left R y (R x)
  have hδ : ∀ i j, ⟪B (g i), g j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j
    rw [← hR i j]
    exact ContinuousLinearMap.adjoint_inner_left R (g j) (R (g i))
  have ho : Orthonormal ℂ (fun j ↦ P (g j)) := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, hP, ← mul_apply_eq_comp, hP₂]
    exact hδ i j
  have hfull : (Submodule.span ℂ (Set.range (fun j ↦ P (g j))))ᗮ = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    have hx' : P x = 0 := by
      refine eq_of_inner_eq_of_total hd fun j ↦ ?_
      rw [inner_zero_left, ← hP, ContinuousLinearMap.adjoint_inner_left, inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self j))
    have h₁ := hinner x x
    rw [hx', inner_zero_left, eq_comm, inner_self_eq_zero] at h₁
    exact hi (h₁.trans (map_zero R).symm)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hfull, ?_⟩
  intro V σ hV j
  let U := V.toLinearIsometry.toContinuousLinearMap
  have hcomm : Commute B U := by
    change B * U = U * B
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd) ?_
    rintro _ ⟨i, rfl⟩
    change B (V (g i)) = V (B (g i))
    refine eq_of_inner_eq_of_total hd fun k ↦ ?_
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [← hV k, V.inner_map_map, hV i, hV k, hδ, hδ]
    simp only [Equiv.apply_eq_iff_eq]
  have hcomm' : Commute P U := by
    unfold P
    rw [CFC.sqrt_eq_cfc]
    exact hcomm.cfc_nnreal _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, ← hV]
  exact DFunLike.congr_fun hcomm'.eq.symm (g j)

/-- **Symmetric orthonormalization of a Riesz basis.** Every unitary symmetry of the
given family acts by the very same permutation on one common Hilbert basis. -/
theorem exists_covariant_hilbertBasis (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ (s : Finset J) (a : J → ℂ), c * ∑ j ∈ s, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ s, a j • g j‖ ^ 2 ∧
      ‖∑ j ∈ s, a j • g j‖ ^ 2 ≤ C * ∑ j ∈ s, ‖a j‖ ^ 2)
    (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤) :
    ∃ b : HilbertBasis J ℂ H, ∀ (V : H ≃ₗᵢ[ℂ] H) (σ : Equiv.Perm J),
      (∀ j, V (g j) = g (σ j)) → ∀ j, V (b j) = b (σ j) := by
  classical
  obtain ⟨S, hS⟩ := exists_synthesis_equiv hc hC h hd
  let R : H →L[ℂ] ℓ²(J, ℂ) := S.symm
  have hR : ∀ j, R (g j) = lp.single 2 j 1 := by
    intro j
    apply S.injective
    rw [(hS (lp.single 2 j 1)).tsum_eq.symm,
      tsum_eq_single j (fun k hk ↦ by rw [lp.single_apply_ne _ _ _ hk, zero_smul]),
      lp.single_apply_self, one_smul]
    exact S.apply_symm_apply _
  refine exists_covariant_basis_of_map R S.symm.injective (fun i j ↦ ?_) hd
  rw [hR, hR, lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

section Subspace

variable {B : Submodule ℂ H} (hg : ∀ j, g j ∈ B)
  (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = B)

include hg hd in
omit [CompleteSpace H] in
/-- The same total family in its closed span, now viewed as a Hilbert space. -/
theorem dense_span_subtype :
    (Submodule.span ℂ (Set.range (fun j ↦ (⟨g j, hg j⟩ : B)))).topologicalClosure = ⊤ := by
  let p := fun j ↦ (⟨g j, hg j⟩ : B)
  have he : (Submodule.span ℂ (Set.range p)).map B.subtype = Submodule.span ℂ (Set.range g) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  refine eq_top_iff.2 fun x _ ↦ ?_
  change x ∈ closure ((Submodule.span ℂ (Set.range p) : Submodule ℂ B) : Set B)
  rw [closure_subtype]
  change (x : H) ∈ ((Submodule.span ℂ (Set.range p)).map B.subtype).topologicalClosure
  rw [he, hd]
  exact x.property

include hd in
omit [CompleteSpace H] in
/-- A unitary permuting the vectors restricts to their closed span. -/
theorem exists_restrict_of_permutation (V : H ≃ₗᵢ[ℂ] H) (σ : Equiv.Perm J)
    (hV : ∀ j, V (g j) = g (σ j)) :
    ∃ W : B ≃ₗᵢ[ℂ] B, ∀ x : B, (W x : H) = V x := by
  have he : B.map V.toLinearEquiv.toLinearMap = B := by
    rw [← hd]
    have hr : V '' Set.range g = Set.range g := by
      rw [← Set.range_comp, show V ∘ g = g ∘ σ from funext hV]
      exact σ.surjective.range_comp g
    ext x
    change x ∈ V.toHomeomorph '' closure ((Submodule.span ℂ (Set.range g)) : Set H) ↔ _
    rw [V.toHomeomorph.image_closure]
    change x ∈ ((Submodule.span ℂ (Set.range g)).map
      V.toLinearEquiv.toLinearMap).topologicalClosure ↔ _
    rw [Submodule.map_span]
    change x ∈ (Submodule.span ℂ (V '' Set.range g)).topologicalClosure ↔ _
    rw [hr]
  exact ⟨(LinearIsometryEquiv.submoduleMap B V).trans (LinearIsometryEquiv.ofEq _ _ he),
    fun _ ↦ rfl⟩

end Subspace

end ManyBody

end
