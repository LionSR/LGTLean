/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeDynamics
import LGTLean.Reduction.BandSpan

/-!
# The generator of the pure gauge theory as an operator on functions of the links

The self-adjoint Hamiltonian of the pure gauge theory on a finite lattice is the generator of the
unitary group of its algebraic Hamiltonian. This file describes its graph: on the square-summable
functions `ψ` of the labels of the links it is `(H ψ)(x) = Σ_e a_e C(x_e) ψ(x) + (B ψ)(x)`, with the
magnetic energy `B` as a bounded operator, on the domain of all `ψ` for which this function is
square-summable (`LGT.YangMills.IsLinkBasis.mem_generator_graph_iff`). This is the form in which the
levels and the glueballs are stated.

The first part, for a diagonal operator and a bounded one, mentions no gauge theory and belongs in
QICLean (`ManyBody.IsDiagonalAddTerms.mem_generator_graph_iff`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- **The graph of the generator of a diagonal operator plus a bounded one**: the pairs `(ψ, φ)` of
square-summable functions with `φ(k) = ω(k) ψ(k) + (T ψ)(k)`. -/
theorem IsDiagonalAddTerms.mem_generator_graph_iff {κ M τ : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M}
    {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U H) {x z : ℓ²(κ, ℂ)} :
    (x, z) ∈ U.generator.graph ↔ ∀ k, z k = ω k * x k + extendL2 b (∑ a, T a) x k := by
  have hA := U.isSelfAdjoint_generator
  have hTs : IsSelfAdjoint (extendL2 b (∑ a, T a)) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (h.isSymmetric_sum _)
  have h1 : ∀ x z : ℓ²(κ, ℂ), (x, z) ∈ U.generator.graph →
      ∀ k, z k = ω k * x k + extendL2 b (∑ a, T a) x k := fun x z hxz k ↦ by
    have h2 : (LGT.toL2 b (b k), LGT.toL2 b (H (b k))) ∈ U.generator.graph :=
      hU.mem_generator_graph (subset_closure ⟨b k, rfl⟩)
    have h3 := hA.mem_graph_iff_inner.1 hxz _ _ h2
    rw [h.apply_basis', map_add, map_smul, ← extendL2_toL2 (h.isL2Bounded_sum _),
      toL2_basis_eq_ketL2, inner_ketL2, inner_add_left, inner_smul_left, inner_ketL2,
      Complex.conj_ofReal] at h3
    have h4 : ⟪extendL2 b (∑ a, T a) (ketL2 k), x⟫_ℂ = extendL2 b (∑ a, T a) x k := by
      rw [← inner_ketL2 k (extendL2 b (∑ a, T a) x)]
      exact h.isSymmetric_sum _ (ketL2 k) x
    rw [← h3, h4]
  refine ⟨h1 x z, fun hxz ↦ hA.mem_graph_iff_inner.2 fun x' z' h' ↦ ?_⟩
  exact LGT.inner_energy_comm hTs (h1 x' z' h') hxz

end ManyBody

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {a : E → ℝ} (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ)

/-- The functions of the labels of the links, without the label of the empty matter. -/
def linkFunctions (o : κ) (V E : Type*) :
    ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ConfigL2 E κ :=
  embedL2 (placeLinks o V (Function.Embedding.refl E))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem placeLinks_refl (o : κ) (q : (V → Unit) × (E → κ)) :
    placeLinks o V (Function.Embedding.refl E) q = q.2 :=
  funext fun e ↦ extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) (Function.Embedding.refl E) q.2 e

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem linkFunctions_apply (o : κ) (f : ℓ²((V → Unit) × (E → κ), ℂ)) (q : (V → Unit) × (E → κ)) :
    linkFunctions o V E f q.2 = f q := by
  rw [linkFunctions, ← placeLinks_refl o q]
  exact embedL2_apply_map _ _ _

/-- **The graph of the Hamiltonian of the pure gauge theory**, on the functions of the links. -/
theorem IsLinkBasis.mem_generator_graph_iff {U : UnitaryFlow ℓ²((V → Unit) × (E → κ), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β))
    {x z : ℓ²((V → Unit) × (E → κ), ℂ)} : (x, z) ∈ U.generator.graph ↔
      ∀ k : E → κ, linkFunctions o V E z k = ((∑ e, a e * ev (k e) : ℝ) : ℂ) *
        linkFunctions o V E x k +
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (linkFunctions o V E x) k := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a
  have h2 : (linkFunctions o V E).toContinuousLinearMap ∘L extendL2 (pureBasis b V E)
      (∑ p, loopTerm (noMatter V D) β plaq p) =
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ∘L
          (linkFunctions o V E).toContinuousLinearMap := by
    refine clm_ext_basis (pureBasis b V E) fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      extendL2_toL2 (hH.isL2Bounded_sum _), LinearMap.sum_apply, _root_.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h3 := hb.magneticOperator_stateEmb (V := V) (η := Function.Embedding.refl E) plaq β p
      (pureBasis b V E k)
    have h4 : (plaq p).2.steps.map (Prod.map (Function.Embedding.refl E) id) =
        (plaq p).2.steps := List.map_id _
    rw [h4] at h3
    exact h3.symm
  have h5 : ∀ q : (V → Unit) × (E → κ), extendL2 (pureBasis b V E)
      (∑ p, loopTerm (noMatter V D) β plaq p) x q =
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (linkFunctions o V E x) q.2 := fun q ↦ by
    rw [← linkFunctions_apply o]
    exact congrArg (fun f : ConfigL2 E κ ↦ f q.2) (DFunLike.congr_fun h2 x)
  rw [hH.mem_generator_graph_iff hUH]
  refine ⟨fun h k ↦ ?_, fun h q ↦ ?_⟩
  · have h6 := h (fun _ ↦ (), k)
    rw [h5, ← linkFunctions_apply o, ← linkFunctions_apply o x] at h6
    exact h6
  · rw [h5, ← linkFunctions_apply o, ← linkFunctions_apply o x]
    exact h q.2

end YangMills

end LGT

end
