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
# The translations in the vacuum representation of the infinite lattice

On the links of `ℤ^D` the local operators are those of finite support on the square-summable
functions of the labels of the links. At uniform strong coupling the ground states of finite
lattices define a state on them, whose GNS representation is a Hilbert space with the dense set of
vectors `X Ω` (`localVacuumVector`), `X` a local operator and `Ω` the vacuum.

Consider finite lattices embedded in `ℤ^D`, with ground states `Ω_i` and permutations `σ_i` of their
links that agree with the translation by `z` on every link of `ℤ^D` for large `i`, and let `Ω_i` be
multiplied by a phase `λ_i` under `σ_i`. Then there is a unitary operator `U` on the vacuum
representation with `U (X Ω) = (τ_z X) Ω`, where `τ_z X` is the translated operator. If vectors
`y_i` of the finite lattices converge locally to `x`, then the translated vectors, with the phase
`λ_i` removed, converge locally to `U x`.

## Main definitions

* `LGT.YangMills.localShift`: the translation `τ_z` of local operators.
* `LGT.YangMills.normalizedRelabel`: a permutation of the links with a phase removed.

## Main results

* `LGT.YangMills.IsLinkBasis.exists_vacuumTranslation`: the unitary translation.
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

/-- The translation by `z ∈ ℤ^D` of the local operators on the links, as a linear equivalence. -/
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

/-- The translations of local operators form a representation of `ℤ^D`. -/
theorem localShift_add (z w : Fin D → ℤ) (X : localOperators D κ) :
    localShift (z + w) X = localShift z (localShift w X) := by
  have he : linkShift (z + w) = (linkShift w).trans (linkShift z) := by
    ext ⟨x, j⟩
    · simp [linkShift, add_comm z]
    · rfl
  apply Subtype.ext
  rw [localShift_apply, he, relabelOperator_trans, localShift_apply, localShift_apply]

/-- The isometry given by a permutation `σ` of the links, multiplied by the inverse of a phase. -/
def normalizedRelabel (V : Type*) {E : Type*} (σ : Equiv.Perm E) {phase : ℂ} (hlam : ‖phase‖ = 1) :
    ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) where
  toLinearMap := phase⁻¹ • (latticeRelabel V σ).toLinearMap
  norm_map' x := by
    change ‖phase⁻¹ • latticeRelabel V σ x‖ = ‖x‖
    rw [norm_smul, norm_inv, hlam, inv_one, one_mul, LinearIsometry.norm_map]

/-- If the permutation `σ` of the links maps `x` to the phase times `y`, then the normalized
isometry maps `x` to `y`. -/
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

/-- The vectors `X Ω`, for the local operators `X`, are dense in the vacuum representation. -/
theorem IsLinkBasis.denseRange_localVacuumVector : DenseRange (hb.localVacuumVector hs) := by
  refine (dense_gnsVector_local (hb.infiniteVolumeFunctional hs)).mono ?_
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨⟨X.val, mem_localOperators.2 hX⟩, rfl⟩

/-- **The translation in the vacuum representation.** Let vectors `Ω_i` of finite lattices embedded
in `ℤ^D` satisfy `‖X Ω_i‖ → ‖X Ω‖` for all local `X`, and let permutations `σ_i` of their links
multiply `Ω_i` by phases and agree with the translation by `z` on every link of `ℤ^D` for large `i`.
Then there is a unitary `U` with `U (X Ω) = (τ_z X) Ω`, and it maps the local limit of vectors `y_i`
to the local limit of the vectors translated by `σ_i`, with the phase removed. -/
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
