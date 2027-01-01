/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InvariantGroundState
import LGTLean.Models.YangMills.LocalCoreLimit

/-!
# The resolvents of the Hamiltonian of a finite lattice

For the pure gauge theory on a finite lattice, with the self-adjoint Hamiltonian `H` as the
generator of its unitary group and `J` the identification of its states with the functions of the
links:

* the graph of `H - E₀ - e` (`LGT.YangMills.IsLinkBasis.mem_rotate_graph_iff`);
* the resolvents preserve the gauge-invariant states
  (`LGT.YangMills.IsLinkBasis.resolventI_mem_invariant`);
* a Wilson loop on the links of `ℤ^d`, as an operator on the lattice, is the Wilson loop of the
  lattice (`LGT.YangMills.IsLinkBasis.linkFunctions_latticeOperator_loop`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open CompactGroup FluxTail ProductVacuum RepFunctions

section Lattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {a : E → ℝ} (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Every function of the links is that of a state of the lattice. -/
theorem linkFunctions_surjective (o : κ) (V E : Type*) :
    Function.Surjective (linkFunctions o V E) := fun Ψ ↦ by
  let e : ((V → Unit) × (E → κ)) ≃ (E → κ) := Equiv.uniqueProd (E → κ) (V → Unit)
  refine ⟨embedL2 e.symm.toEmbedding Ψ, lp.ext (funext fun k ↦ ?_)⟩
  have h3 := linkFunctions_apply o (embedL2 e.symm.toEmbedding Ψ) (default, k)
  exact h3.trans (embedL2_apply_map e.symm.toEmbedding Ψ k)

/-- **The graph of `H - E₀ - e`**, on the functions of the links. -/
theorem IsLinkBasis.mem_rotate_graph_iff {U : UnitaryFlow ℓ²((V → Unit) × (E → κ), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β)) (E₀ e : ℝ)
    {x z : ℓ²((V → Unit) × (E → κ), ℂ)} :
    (x, z) ∈ ((U.rotate E₀).rotate e).generator.graph ↔
      ∀ k : E → κ, linkFunctions o V E z k = ((∑ e, a e * ev (k e) : ℝ) : ℂ) *
        linkFunctions o V E x k +
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (linkFunctions o V E x) k -
            ((E₀ + e : ℝ) : ℂ) * linkFunctions o V E x k := by
  have h1 : ∀ k, linkFunctions o V E (z + (e : ℂ) • x + (E₀ : ℂ) • x) k =
      linkFunctions o V E z k + ((E₀ + e : ℝ) : ℂ) * linkFunctions o V E x k := fun k ↦ by
    rw [map_add, map_add, map_smul, map_smul]
    change linkFunctions o V E z k + (e : ℂ) * linkFunctions o V E x k +
      (E₀ : ℂ) * linkFunctions o V E x k = _
    push_cast
    ring
  constructor
  · intro h k
    have h2 := UnitaryFlow.mem_generator_graph_of_rotate E₀
      (UnitaryFlow.mem_generator_graph_of_rotate e h)
    have h3 := (hb.mem_generator_graph_iff plaq β hUH).1 h2 k
    rw [h1] at h3
    rw [← h3, add_sub_cancel_right]
  · intro h
    have h2 : (x, z + (e : ℂ) • x + (E₀ : ℂ) • x) ∈ U.generator.graph :=
      (hb.mem_generator_graph_iff plaq β hUH).2 fun k ↦ by rw [h1, h, sub_add_cancel]
    have h3 := UnitaryFlow.mem_generator_graph_rotate e
      (UnitaryFlow.mem_generator_graph_rotate E₀ h2)
    rwa [add_sub_cancel_right, add_sub_cancel_right] at h3

/-- **A Wilson loop of the infinite lattice as an operator on a finite lattice.** -/
theorem IsLinkBasis.linkFunctions_latticeOperator_loop {𝔼 : Type*} [DecidableEq 𝔼] (η : E ↪ 𝔼)
    {v : V} (p : Λ.Path v v) (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    linkFunctions o V E (latticeOperator o V η
      (hb.loopOperator (p.steps.map (Prod.map η id))) f) =
        hb.loopOperator p.steps (linkFunctions o V E f) := by
  classical
  have hB : ∀ t ∈ (p.steps.map (Prod.map η id)).map Prod.fst, t ∈ Set.range η := fun t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hs
    exact ⟨s'.1, rfl⟩
  have key : (linkFunctions o V E).toContinuousLinearMap ∘L latticeOperator o V η
      (hb.loopOperator (p.steps.map (Prod.map η id))) =
        hb.loopOperator p.steps ∘L (linkFunctions o V E).toContinuousLinearMap := by
    refine clm_ext_basis (pureBasis b V E) fun k ↦ ?_
    have h1 := embedL2_latticeOperator (o := o) (V := V) (η := η)
      (B := ((p.steps.map (Prod.map η id)).map Prod.fst).toFinset)
      (fun t ht ↦ hB t (List.mem_toFinset.1 ht))
      (hb.loopOperator_mem fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht))
      (toL2 (pureBasis b V E) (pureBasis b V E k))
    have h2 := hb.loopOperator_stateEmb (η := η) p (pureBasis b V E k)
    have h3 := hb.loopOperator_stateEmb (η := Function.Embedding.refl E) p (pureBasis b V E k)
    have h4 : p.steps.map (Prod.map (Function.Embedding.refl E) id) = p.steps := List.map_id _
    rw [h4] at h3
    have h5 := (embedL2 (placeLinks o V η)).injective (h1.trans h2)
    change linkFunctions o V E (latticeOperator o V η _ (toL2 (pureBasis b V E) _)) = _
    rw [h5]
    exact h3.symm
  exact DFunLike.congr_fun key f

end Lattice

section Irrep

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι' : Type*} [Fintype ι'] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι' → lieAlgebra D}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {C : ι → ℝ}
  {o : Σ J, d J × d J} {c : ℝ}

/-- **The resolvents of the Hamiltonian preserve the gauge-invariant states.** -/
theorem IsLinkBasis.resolventI_mem_invariant (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) {V E P : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {a : E → ℝ}
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    {U : UnitaryFlow ℓ²((V → Unit) × (E → Σ J, d J × d J), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β)) (E₀ e : ℝ)
    (hA : IsSelfAdjoint ((U.rotate E₀).rotate e).generator) {m : ℝ} (hm : m ≠ 0)
    {w : ℓ²((V → Unit) × (E → Σ J, d J × d J), ℂ)}
    (hw : linkFunctions o V E w ∈ invariantLinks b Λ) :
    linkFunctions o V E (hA.resolventI hm w) ∈ invariantLinks b Λ := by
  refine mem_invariantLinks.2 fun g ↦ ?_
  set x := hA.resolventI hm w with hx
  have h1 := (hb.mem_rotate_graph_iff plaq β hUH E₀ e).1 (hA.resolventI_mem_graph hm w)
  rw [← hx] at h1
  obtain ⟨x₂, hx₂⟩ := linkFunctions_surjective o V E (linksGaugeL2 b Λ g (linkFunctions o V E x))
  -- the gauge transformation commutes with the Hamiltonian
  have hdiag : ∀ k l : E → Σ J, d J × d J, linksGaugeL2 b Λ g (ketL2 l) k ≠ 0 →
      ((∑ e, a e * C (k e).1 : ℝ) : ℂ) = ((∑ e, a e * C (l e).1 : ℝ) : ℂ) := fun k l hkl ↦ by
    rw [linksGaugeL2_ketL2 hb] at hkl
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [fst_eq_of_repr_leftRight_ne_zero hR _ _
        (Finset.prod_ne_zero_iff.1 hkl e (Finset.mem_univ _))]
  set B := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hB
  have hcomm : ∀ f, linksGaugeL2 b Λ g (B f) = B (linksGaugeL2 b Λ g f) := fun f ↦ by
    have h2 : Commute (linksGaugeL2 b Λ g) B :=
      Commute.sum_right _ _ _ fun p _ ↦ commute_linksGaugeL2_magneticOperator hb g (β p) (plaq p)
    exact DFunLike.congr_fun h2.eq f
  set Jx := linkFunctions o V E x with hJx
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = linkFunctions o V E (w - (m * Complex.I) • x) := ⟨_, rfl⟩
  rw [← hφ] at h1
  set y : ConfigL2 E (Σ J, d J × d J) := φ - B Jx + ((E₀ + e : ℝ) : ℂ) • Jx with hy
  have h2 : ∀ k, y k = ((∑ e, a e * C (k e).1 : ℝ) : ℂ) * Jx k := fun k ↦ by
    change φ k - B Jx k + ((E₀ + e : ℝ) : ℂ) * Jx k = _
    rw [h1]
    ring
  have h3 := apply_eq_mul_of_forall_ne_zero hdiag h2
  have h4 : (x₂, w - (m * Complex.I) • x₂) ∈ ((U.rotate E₀).rotate e).generator.graph := by
    refine (hb.mem_rotate_graph_iff plaq β hUH E₀ e).2 fun k ↦ ?_
    rw [hx₂, ← h3, ← hB, ← hcomm]
    have h5 : linkFunctions o V E (w - (m * Complex.I) • x₂) =
        linksGaugeL2 b Λ g φ := by
      rw [hφ, map_sub, map_smul, hx₂, map_sub, map_smul, map_sub, map_smul,
        mem_invariantLinks.1 hw g]
    rw [h5, hy, map_add, map_sub, map_smul]
    change _ = linksGaugeL2 b Λ g φ k - linksGaugeL2 b Λ g (B Jx) k +
      ((E₀ + e : ℝ) : ℂ) * linksGaugeL2 b Λ g Jx k + linksGaugeL2 b Λ g (B Jx) k -
        ((E₀ + e : ℝ) : ℂ) * linksGaugeL2 b Λ g Jx k
    ring
  have h5 := hA.resolventI_apply_add hm h4
  rw [sub_add_cancel] at h5
  rw [← hx₂, ← h5]

end Irrep

end YangMills

end LGT

end
