/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LatticeRelabelling
import LGTLean.Models.YangMills.LocalCoreLimit
import LGTLean.Net.GappedLimitState
import LGTLean.Reduction.LocalLimits

/-!
# Spatial translations of the vacuum representation

Finite-volume ground states may transform by phases. Remove the phase before passing
to the limit. Then the translation on the Hilbert space of the infinite lattice acts
on every local vector by translating its observable.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open ProductVacuum RepFunctions

variable {D : ℕ} {κ : Type*}

private def moveLocal (σ : Equiv.Perm (IntLink D)) (X : localOperators D κ) :
    localOperators D κ := by
  refine ⟨relabelOperator σ X.val, mem_localOperators.2 ?_⟩
  obtain ⟨B, hB⟩ := mem_localOperators.1 X.property
  exact ⟨_, relabelOperator_mem σ hB⟩

/-- Translation of an operator of finite support. -/
def localShift (z : Fin D → ℤ) : localOperators D κ ≃ₗ[ℂ] localOperators D κ where
  toFun := moveLocal (linkShift z)
  invFun := moveLocal (linkShift z).symm
  left_inv X := by
    apply Subtype.ext
    change relabelOperator _ (relabelOperator _ X.val) = X.val
    rw [← relabelOperator_trans, Equiv.self_trans_symm, relabelOperator_refl]
  right_inv X := by
    apply Subtype.ext
    change relabelOperator _ (relabelOperator _ X.val) = X.val
    rw [← relabelOperator_trans, Equiv.symm_trans_self, relabelOperator_refl]
  map_add' X Y := by
    apply Subtype.ext
    ext1
    simp only [moveLocal, relabelOperator, ContinuousLinearMap.comp_apply, Submodule.coe_add,
      _root_.add_apply, map_add]
  map_smul' a X := by
    apply Subtype.ext
    ext1
    simp only [moveLocal, relabelOperator, ContinuousLinearMap.comp_apply, Submodule.coe_smul,
      _root_.smul_apply, map_smul, RingHom.id_apply]

theorem localShift_apply (z : Fin D → ℤ) (X : localOperators D κ) :
    (localShift z X).val = relabelOperator (linkShift z) X.val := rfl

theorem localShift_add (z w : Fin D → ℤ) (X : localOperators D κ) :
    localShift (z + w) X = localShift z (localShift w X) := by
  have he : linkShift (z + w) = (linkShift w).trans (linkShift z) := by
    ext ⟨x, j⟩
    · simp [linkShift, add_comm z]
    · rfl
  apply Subtype.ext
  rw [localShift_apply, he, relabelOperator_trans, localShift_apply, localShift_apply]

/-- Remove the phase of a finite-volume shift on the ground state. -/
def normalizedRelabel (V : Type*) {E : Type*} (σ : Equiv.Perm E) {phase : ℂ} (hlam : ‖phase‖ = 1) :
    ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) where
  toLinearMap := phase⁻¹ • (latticeRelabel V σ).toLinearMap
  norm_map' x := by
    change ‖phase⁻¹ • latticeRelabel V σ x‖ = ‖x‖
    rw [norm_smul, norm_inv, hlam, inv_one, one_mul, LinearIsometry.norm_map]

theorem normalizedRelabel_apply {V E : Type*} {σ : Equiv.Perm E} {phase : ℂ} (hlam : ‖phase‖ = 1)
    {x y : ℓ²((V → Unit) × (E → κ), ℂ)} (hxy : latticeRelabel V σ x = phase • y) :
    normalizedRelabel V σ hlam x = y := by
  change phase⁻¹ • latticeRelabel V σ x = y
  rw [hxy, inv_smul_smul₀ (norm_ne_zero_iff.1 (by rw [hlam]; exact one_ne_zero))]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D₀}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c a ρ : ℝ} {β : ℂ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ)

/-- The local vectors have dense range in the vacuum representation. -/
theorem IsLinkBasis.denseRange_localVacuumVector : DenseRange (hb.localVacuumVector hs) := by
  refine (dense_gnsVector_local (hb.infiniteVolumeFunctional hs)).mono ?_
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨⟨X.val, mem_localOperators.2 hX⟩, rfl⟩

/-- A shift that agrees locally with permutations of the finite lattices is implemented
by a unitary in the vacuum representation. The same unitary transports local limits. -/
theorem IsLinkBasis.exists_vacuumTranslation {I : Type*} {l : Filter I} [l.NeBot]
    {V E : I → Type*} {η : ∀ i, E i ↪ IntLink D}
    {Ω : ∀ i, ℓ²((V i → Unit) × (E i → κ), ℂ)}
    (hu : ∀ X, Tendsto (fun i ↦ ‖localVector o (η i) (Ω i) X‖) l
      (𝓝 ‖hb.localVacuumVector hs X‖))
    (z : Fin D → ℤ) {σ : ∀ i, Equiv.Perm (E i)} {lam : I → ℂ}
    (hlam : ∀ i, ‖lam i‖ = 1) (hΩ : ∀ i, latticeRelabel (V i) (σ i) (Ω i) = lam i • Ω i)
    (hσ : ∀ t, ∀ᶠ i in l, ∃ e, η i e = t ∧ η i (σ i e) = linkShift z t) :
    ∃ U : (hb.infiniteVolumeFunctional hs).GNS ≃ₗᵢ[ℂ] (hb.infiniteVolumeFunctional hs).GNS,
      (∀ X, U (hb.localVacuumVector hs X) = hb.localVacuumVector hs (localShift z X)) ∧
      ∀ {y x}, TendstoLocally l (fun i ↦ localVector o (η i) (Ω i)) (hb.localVacuumVector hs) y x →
        TendstoLocally l (fun i ↦ localVector o (η i) (Ω i)) (hb.localVacuumVector hs)
          (fun i ↦ normalizedRelabel (V i) (σ i) (hlam i) (y i)) (U x) := by
  refine exists_unitary_of_local_symmetry hu (hb.denseRange_localVacuumVector hs)
    (localShift z) (fun i ↦ normalizedRelabel (V i) (σ i) (hlam i)) ?_
  intro X
  obtain ⟨B, hB⟩ := mem_localOperators.1 X.property
  filter_upwards [(Finset.eventually_all B).2 fun t _ ↦ hσ t] with i hi
  refine normalizedRelabel_apply _ ?_
  change latticeRelabel _ _ (latticeOperator o _ _ X.val (Ω i)) =
    _ • latticeOperator o _ _ (localShift z X).val (Ω i)
  rw [latticeRelabel_latticeOperator o hB hi, hΩ, map_smul, localShift_apply]

end LGT.YangMills

end
