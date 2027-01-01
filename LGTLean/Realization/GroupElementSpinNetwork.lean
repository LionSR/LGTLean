/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementLinkFourier

/-!
# Spin-network states of a finite gauge group

Let `G` be a finite group with a complete family `D_J` of unitary irreducible representations,
and consider the pure gauge theory on a finite lattice with links in the group-element basis.
A **spin-network state** is given by a labelling `j : E → ι` of the links by irreducible
representations and, at every vertex `v`, an **intertwiner** `T_v`: a tensor with one index for
every link end at `v`, invariant under the group acting by the contragredient `D^∨_{j_e}` on the
outgoing links and by `D_{j_e}` on the incoming links. Its wave function is the contraction

`Ψ_{j,T}(g) = Π_e √(dim j_e / |G|) · Σ_{m, n} Π_v T_v(indices at v) Π_e D^{j_e}_{m_e n_e}(g_e)`,

the row index `m_e` of the link `e` being contracted with the tensor at its source and the
column index `n_e` with the tensor at its target (`LGT.GroupElement.spinNetwork_apply`); in the
representation basis of all links (`LGT.GroupElement.linkFourier`) it is the product vector
`⊗_v T_v` in the sector `j`.

This file proves:

* spin-network states are gauge invariant, for every family of representations
  (`LGT.GroupElement.spinNetwork_mem_invariants`);
* they span the gauge-invariant wave functions
  (`LGT.GroupElement.invariants_gaugeRep_eq_span_spinNetwork`);
* they are orthogonal for different labellings, and for one labelling their inner product is the
  product over the vertices of the inner products of the intertwiners
  (`LGT.GroupElement.star_spinNetwork_dotProduct_of_ne`,
  `LGT.GroupElement.star_spinNetwork_dotProduct`); with orthonormal bases of the intertwiners at
  every vertex they form an orthonormal basis of the gauge-invariant subspace
  (`LGT.GroupElement.spinNetworkBasis`);
* the dimension of the gauge-invariant subspace is `Σ_j Π_v dim Inv_v(j)`
  (`LGT.GroupElement.finrank_invariants_gaugeRep`), and so is that of the physical subspace of
  `LGT.GroupElement.pureSystem` (`LGT.GroupElement.finrank_physical_pureSystem_eq_sum_prod`).

The proof uses that the gauge group `Π_v G` acts vertex by vertex: in the sector `j`, after
regrouping the indices of all links by their vertices (`LGT.vertexEquiv`), the gauge action on
coefficient arrays is the Kronecker product over the vertices of the representations
`LGT.vertexRep` (`LGT.sectorGauge_eq_submatrix`). The invariants of such a product are spanned by
products of invariants, with dimension the product of dimensions
(`LGT.invariants_sectorGauge_eq_span`, `LGT.finrank_invariants_sectorGauge`). The link ends, the
vertex representations and the intertwiners are defined for any group in
`LGTLean/Rep/VertexRepresentation.lean`.

## Conventions

Links are oriented by `src` and `dst`; a loop at `v` contributes two link ends at `v`. The
transformation `k` multiplies `g_e` by `k_{s(e)}` on the left and `k_{t(e)}⁻¹` on the right
(`docs/plan.md`, section 2.4), so the row index of `D(g_e)` carries the contragredient at the
source and the column index carries `D` at the target, as in
`LGT.GroupElement.gaugeRep_linkFourier`. An intertwiner at `v` is thus an invariant vector of
`⊗_{e out} V_{j_e}^* ⊗ ⊗_{e in} V_{j_e}`, written in coordinates; for unitary `D` the
contragredient is the complex conjugate representation.

## Sources

The spin-network basis is stated by Baez, arXiv:gr-qc/9411007, `main.tex`, lines 305–320 (Lemma
`lem2.5` and the paragraph after it), for a compact Lie group. Haegeman et al.,
arXiv:1407.1025v2, line 171, relate the tensor-network form of the projector onto the
gauge-invariant subspace to spin networks (citing Baez); the representation
basis and the gauge transformation are those of Zohar and Burrello, arXiv:1409.3085v2,
`Fourier` (lines 93–101) and `gaugetr` (lines 356–370); Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 490–512, describe the decomposition of the Hilbert space into sectors of
the Gauss law, of which the gauge-invariant subspace is the sector of trivial charges.

**Scope restriction (finite groups):** spin networks are defined for compact groups, with a sum
over infinitely many labellings; this file treats finite groups in the group-element basis, as
`LGT.FiniteFourier`. Recorded in `docs/paper-gaps/zb14_finite_fourier_scope.tex`; for every compact
group they form a Hilbert basis of the gauge-invariant functions in `L²(G^E)`
(`LGTLean/Realization/CompactSpinNetwork.lean`). Spin networks in the representation basis, for
any group and in particular `SU(2)` with all spins, are in
`LGTLean/Realization/RepresentationBasisSpinNetwork.lean`.

## Main definitions

* `LGT.GroupElement.spinNetwork` — the spin-network state of a labelling and a family of vertex
  tensors.
* `LGT.GroupElement.spinNetworkBasis` — the orthonormal basis of spin-network states.
-/

open Matrix

noncomputable section

namespace LGT

namespace GroupElement

open FiniteFourier

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} {V E : Type*} (Λ : Lattice V E)

variable [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)
  [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]

/-! ### Spin-network states -/

variable [Fintype G] [Fintype ι] [DecidableEq ι]

/-- **The spin-network state** of a labelling `j` of the links and a family `T` of vertex
tensors: in the representation basis of all links, the product vector `⊗_v T_v` in the sector `j`
(the wave function is `LGT.GroupElement.spinNetwork_apply`). -/
def spinNetwork (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) : (E → G) → ℂ :=
  linkFourier D (Pi.single j fun a ↦ ∏ v, T v (vertexEquiv Λ j a v))

omit [DecidableEq V] in
/-- **The wave function of a spin-network state**: the contraction of `⊗_e D^{j_e}(g_e)` with the
vertex tensors, the row index of every link at its source and the column index at its target,
times the normalization `Π_e √(dim j_e / |G|)` of the representation states. -/
theorem spinNetwork_apply (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) (g : E → G) :
    spinNetwork Λ D j T g =
      (∏ e, coeff G d (j e)) * ∑ a : ∀ e, d (j e) × d (j e),
        (∏ v, T v (vertexEquiv Λ j a v)) * ∏ e, D (j e) (g e) (a e).1 (a e).2 := by
  rw [spinNetwork, linkFourier_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      fourierProd_apply, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · simp

/-- **Spin-network states are gauge invariant**: for every labelling and every family of
intertwiners, for any family of representations `D`. -/
theorem spinNetwork_mem_invariants (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D j v) : spinNetwork Λ D j T ∈ (gaugeRep Λ).invariants := by
  intro k
  rw [spinNetwork, gaugeRep_linkFourier]
  congr 1
  funext j'
  by_cases hj : j' = j
  · subst hj
    rw [Pi.single_eq_same]
    exact prod_mem_invariants_sectorGauge Λ D j' hT k
  · rw [Pi.single_eq_of_ne hj, mulVec_zero]

/-- **Spin-network states are gauge invariant**, as wave functions constant on gauge orbits:
`Ψ_{j,T}(k · g) = Ψ_{j,T}(g)`. -/
theorem spinNetwork_gaugeAct (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D j v) (k : V → G) (g : E → G) :
    spinNetwork Λ D j T (gaugeAct (Λ := Λ) k g) = spinNetwork Λ D j T g :=
  (mem_invariants_gaugeRep_iff Λ _).mp (spinNetwork_mem_invariants Λ D j hT) k g

variable {D}

/-- **Spin-network states span the gauge-invariant wave functions**: every gauge-invariant
wave function is a combination of spin-network states with intertwiners at every vertex. -/
theorem invariants_gaugeRep_eq_span_spinNetwork (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    (gaugeRep (G := G) Λ).invariants =
      Submodule.span ℂ {f | ∃ (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ),
        (∀ v, T v ∈ intertwiners Λ D j v) ∧ f = spinNetwork Λ D j T} := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨x, rfl⟩ := (linkFourierEquiv hU hD).surjective f
    rw [linkFourierEquiv_apply, linkFourier_mem_invariants_iff Λ hU hD.2] at hf
    rw [← Finset.univ_sum_single x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hj := hf j
    rw [invariants_sectorGauge_eq_span] at hj
    have h := Submodule.apply_mem_span_image_of_mem_span
      ((linkFourier D).comp (LinearMap.single ℂ _ j)) hj
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨j, T, hT, rfl⟩
  · rintro _ ⟨j, T, hT, rfl⟩
    exact spinNetwork_mem_invariants Λ D j hT

/-! ### Inner products -/

omit [DecidableEq ι] in
/-- The inner product of two wave functions in the representation basis:
`⟨F x | F y⟩ = Σ_{j, a} x_j(a)^* y_j(a)`. -/
theorem star_linkFourier_dotProduct (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D))
    (x y : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    star (linkFourier D x) ⬝ᵥ linkFourier D y = ∑ j, ∑ a, star (x j a) * y j a := by
  rw [linkFourier_apply]
  simp only [star_sum, star_smul, sum_dotProduct, smul_dotProduct,
    star_fourierProd_dotProduct_linkFourier hU hD, smul_eq_mul]

omit [DecidableEq V] in
/-- **Spin-network states of different labellings are orthogonal.** -/
theorem star_spinNetwork_dotProduct_of_ne (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) {j j' : E → ι} (hj : j ≠ j')
    (T : ∀ v, VertexIdx Λ d j v → ℂ) (T' : ∀ v, VertexIdx Λ d j' v → ℂ) :
    star (spinNetwork Λ D j T) ⬝ᵥ spinNetwork Λ D j' T' = 0 := by
  rw [spinNetwork, spinNetwork, star_linkFourier_dotProduct hU hD]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_of_ne hj, Pi.zero_apply, mul_zero]
  · rw [Pi.single_eq_of_ne hi, Pi.zero_apply, star_zero, zero_mul]

/-- **The inner product of two spin-network states of one labelling is the product over the
vertices of the inner products of the intertwiners**: `⟨Ψ_{j,T} | Ψ_{j,T'}⟩ = Π_v ⟨T_v | T'_v⟩`. -/
theorem star_spinNetwork_dotProduct (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (j : E → ι)
    (T T' : ∀ v, VertexIdx Λ d j v → ℂ) :
    star (spinNetwork Λ D j T) ⬝ᵥ spinNetwork Λ D j T' = ∏ v, star (T v) ⬝ᵥ T' v := by
  rw [spinNetwork, spinNetwork, star_linkFourier_dotProduct hU hD, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, star_prod, ← Finset.prod_mul_distrib, dotProduct,
      Pi.star_apply]
    rw [Fintype.prod_sum (fun v b ↦ star (T v b) * T' v b)]
    exact Fintype.sum_equiv (vertexEquiv Λ j) _ _ fun _ ↦ rfl
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-! ### Dimension -/

/-- The invariant wave functions are, through the representation basis of all links, the families
of invariant coefficient arrays of the sectors. -/
def invariantsEquiv (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    (gaugeRep (G := G) Λ).invariants ≃ₗ[ℂ]
      ∀ j : E → ι, (mulVecRepresentation (sectorGauge D Λ j)).invariants where
  toFun f j := ⟨(linkFourierEquiv hU hD).symm f j, by
    have h := f.property
    rw [← (linkFourierEquiv hU hD).apply_symm_apply f.val, linkFourierEquiv_apply,
      linkFourier_mem_invariants_iff Λ hU hD.2] at h
    exact h j⟩
  invFun x := ⟨linkFourier D fun j ↦ x j,
    (linkFourier_mem_invariants_iff Λ hU hD.2 _).mpr fun j ↦ (x j).property⟩
  map_add' f f' := by
    funext j
    ext1
    simp
  map_smul' c f := by
    funext j
    ext1
    simp
  left_inv f := by
    ext1
    exact (linkFourierEquiv hU hD).apply_symm_apply f.val
  right_inv x := by
    funext j
    ext1
    have h := (linkFourierEquiv hU hD).symm_apply_apply fun j ↦ (x j : _)
    rw [linkFourierEquiv_apply] at h
    exact congrFun h j

omit [DecidableEq ι] in
/-- **The dimension of the gauge-invariant subspace**: `Σ_j Π_v dim Inv_v(j)`, the sum over the
labellings of the links by irreducible representations of the products over the vertices of the
numbers of independent intertwiners. -/
theorem finrank_invariants_gaugeRep (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    Module.finrank ℂ (gaugeRep (G := G) Λ).invariants =
      ∑ j : E → ι, ∏ v, Module.finrank ℂ (intertwiners Λ D j v) := by
  rw [(invariantsEquiv Λ hU hD).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact finrank_invariants_sectorGauge Λ D j

omit [DecidableEq ι] in
/-- **The dimension of the physical subspace of the pure gauge theory** of a finite group in the
group-element basis is `Σ_j Π_v dim Inv_v(j)`, for any link representation `D₀`. -/
theorem finrank_physical_pureSystem_eq_sum_prod (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) {n : Type*} [Fintype n] [DecidableEq n]
    (D₀ : G →* Matrix n n ℂ) :
    Module.finrank ℂ (pureSystem (𝕜 := ℂ) D₀ Λ).physical =
      ∑ j : E → ι, ∏ v, Module.finrank ℂ (intertwiners Λ D j v) := by
  rw [finrank_physical_pureSystem, finrank_invariants_gaugeRep Λ hU hD]

/-! ### The orthonormal basis of spin-network states -/

omit [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι] [Fintype E] [DecidableEq E]
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype G] in
/-- An orthonormal family of vectors of `ℂ^X` is linearly independent. -/
theorem linearIndependent_of_star_dotProduct {κ X : Type*} [Fintype X] [DecidableEq κ]
    {u : κ → X → ℂ} (hu : ∀ i i', star (u i) ⬝ᵥ u i' = if i = i' then 1 else 0) :
    LinearIndependent ℂ u := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (star (u i) ⬝ᵥ ·) hs
  simpa [dotProduct_sum, dotProduct_smul, hu, hi] using h

variable {κ : (E → ι) → V → Type*} [∀ j v, Fintype (κ j v)] [∀ j v, DecidableEq (κ j v)]

omit [∀ j v, Fintype (κ j v)] in
/-- **Spin-network states built from orthonormal intertwiners are orthonormal**: for orthonormal
families `B_{j,v}` of tensors at every vertex, the spin-network states
`Ψ_{j,i} = Ψ_{j, (B_{j,v}(i_v))_v}` satisfy `⟨Ψ_{j,i} | Ψ_{j',i'}⟩ = δ_{(j,i),(j',i')}`. -/
theorem star_spinNetwork_dotProduct_eq_ite (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (B : ∀ j v, κ j v → VertexIdx Λ d j v → ℂ)
    (hB : ∀ j v i i', star (B j v i) ⬝ᵥ B j v i' = if i = i' then 1 else 0)
    (p p' : Σ j : E → ι, ∀ v, κ j v) :
    star (spinNetwork Λ D p.1 fun v ↦ B p.1 v (p.2 v)) ⬝ᵥ
        spinNetwork Λ D p'.1 (fun v ↦ B p'.1 v (p'.2 v)) = if p = p' then 1 else 0 := by
  obtain ⟨j, i⟩ := p
  obtain ⟨j', i'⟩ := p'
  by_cases hj : j = j'
  · subst hj
    rw [star_spinNetwork_dotProduct Λ hU hD]
    simp only [hB, Fintype.prod_boole, Sigma.mk.inj_iff, heq_eq_eq, true_and, ← funext_iff]
  · rw [star_spinNetwork_dotProduct_of_ne Λ hU hD hj]
    exact (ite_eq_right_iff.mpr fun h ↦ (hj (congrArg Sigma.fst h)).elim).symm

/-- **The spin-network basis of the gauge-invariant subspace**: given at every vertex `v` and for
every labelling `j` an orthonormal basis `b_{j,v}` of the intertwiners `Inv_v(j)`, the spin-network
states `Ψ_{j,i}`, one for every labelling `j` and every choice `i_v` of a basis intertwiner at each
vertex, form an orthonormal basis of the gauge-invariant wave functions
(`LGT.GroupElement.spinNetworkBasis_apply`,
`LGT.GroupElement.star_spinNetwork_dotProduct_eq_ite`). -/
def spinNetworkBasis (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D))
    (b : ∀ j v, Module.Basis (κ j v) ℂ (intertwiners Λ D j v))
    (hb : ∀ j v i i', star (b j v i : VertexIdx Λ d j v → ℂ) ⬝ᵥ (b j v i' : _) =
      if i = i' then 1 else 0) :
    Module.Basis (Σ j : E → ι, ∀ v, κ j v) ℂ (gaugeRep (G := G) Λ).invariants :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun p ↦ ⟨spinNetwork Λ D p.1 fun v ↦ b p.1 v (p.2 v),
      spinNetwork_mem_invariants Λ D p.1 fun v ↦ (b p.1 v (p.2 v)).property⟩)
    (LinearIndependent.of_comp (Submodule.subtype _)
      (linearIndependent_of_star_dotProduct
        (star_spinNetwork_dotProduct_eq_ite Λ hU hD.2 (fun j v i ↦ (b j v i : _)) hb)))
    (by
      rw [finrank_invariants_gaugeRep Λ hU hD, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun v _ ↦ (Module.finrank_eq_card_basis (b j v)).symm)

/-- The vectors of the spin-network basis are the spin-network states of the basis
intertwiners. -/
theorem spinNetworkBasis_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D))
    (b : ∀ j v, Module.Basis (κ j v) ℂ (intertwiners Λ D j v))
    (hb : ∀ j v i i', star (b j v i : VertexIdx Λ d j v → ℂ) ⬝ᵥ (b j v i' : _) =
      if i = i' then 1 else 0) (p : Σ j : E → ι, ∀ v, κ j v) :
    (spinNetworkBasis Λ hU hD b hb p : (E → G) → ℂ) =
      spinNetwork Λ D p.1 fun v ↦ b p.1 v (p.2 v) := by
  simp [spinNetworkBasis]

end GroupElement

end LGT
