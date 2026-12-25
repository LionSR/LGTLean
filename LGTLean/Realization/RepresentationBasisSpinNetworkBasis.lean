/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrthonormalCoordinateBasis
import LGTLean.Realization.RepresentationBasisSpinNetwork

/-!
# The orthonormal spin-network basis in the representation basis

The gauge-invariant states of the pure gauge theory with link space `⊕_J V_J ⊗ V_J^*` are spanned
by the spin-network states (`LGT.RepBasis.physical_eq_span_spinNetwork`). This file gives an
orthonormal basis of them, for any gauge group and any family of representations.

The inner product is the one in which the states `|J, a, b⟩` of an orthonormal basis of every
block are orthonormal on every link (`ManyBody.basisInner` of `LGT.RepBasis.blockLabelBasis`). The
blocks of `LGT.RepBasis` are written in a basis of `V_J` that need not be orthonormal: for `SU(2)`
these are monomials, and the orthonormal states are `(ρ_J(a)/ρ_J(b)) E_{ab}` with `ρ_J(a)` the norm
of a monomial (`LGT.SU2Irreps.blockBasis_apply`). Since the factor is a product of one factor for
each end of the link, it regroups by vertices, and the inner product of two spin-network states
with the same labelling is the product over the vertices of the pairings
`Σ_x conj(T(x)/W_v(x)) T'(x)/W_v(x)` of their vertex tensors, `W_v` the product of the factors of
the link ends at `v`; states with different labellings are orthogonal
(`LGT.RepBasis.basisInner_spinNetwork`). Gram–Schmidt orthonormalization of the intertwiners at
every vertex for this pairing gives the orthonormal spin-network basis.

## Sources

As for `LGTLean/Realization/RepresentationBasisSpinNetwork.lean`: the spin-network basis is not
stated as a theorem in the local sources (Haegeman et al., arXiv:1407.1025v2, line 171, citing Baez,
arXiv:gr-qc/9411007); the representation basis is that of Zohar and Burrello, arXiv:1409.3085v2,
`Fourier` (lines 93–101).

## Main definitions

* `LGT.RepBasis.blockLabelBasis` — the states `⊗_e |j_e, a_e, b_e⟩` for bases of the blocks.
* `LGT.RepBasis.vertexWeight` — the product `W_v` of the factors of the link ends at a vertex.

## Main results

* `LGT.RepBasis.basisInner_spinNetwork` — the inner product of two spin-network states.
* `LGT.RepBasis.exists_basis_physical_spinNetwork` — **the gauge-invariant states have an
  orthonormal basis of spin-network states**.
-/

open Matrix ManyBody Module
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ} {D : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling D Dj)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

variable (V E) in
/-- **The states `⊗_e |j_e, a_e, b_e⟩`** of the pure gauge theory for a basis `bJ J` of every
block, a basis of the state space. For the matrix units this is `LGT.RepBasis.labelBasis`. -/
def blockLabelBasis (bJ : ∀ J, Basis (d J × d J) ℂ (Matrix (d J) (d J) ℂ)) :
    Basis (Σ j : E → ι, ∀ e, d (j e) × d (j e)) ℂ (PureSpace d V E) :=
  (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ).reindex
    ((Equiv.uniqueProd _ _).trans (labelEquiv d E))

variable {bJ : ∀ J, Basis (d J × d J) ℂ (Matrix (d J) (d J) ℂ)} {ρ : ∀ J, d J → ℂ}
  (hb : ∀ J p, bJ J p = Matrix.single p.1 p.2 (ρ J p.1 / ρ J p.2)) (hρ : ∀ J a, ρ J a ≠ 0)

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V]
  [DecidableEq E] in
/-- The states are the products over the links of the vectors of the basis `⊕_J bJ J` of the link
space. -/
theorem blockLabelBasis_eq_tprod (bJ : ∀ J, Basis (d J × d J) ℂ (Matrix (d J) (d J) ℂ))
    (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    blockLabelBasis V E bJ ⟨j, a⟩ = basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ fun e ↦ DFinsupp.basis bJ ⟨j e, a e⟩ := by
  rw [blockLabelBasis, Basis.reindex_apply]
  change (basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ DFinsupp.basis bJ) _ = _
  rw [Basis.tensorProduct_apply', basisVecBasis_apply, Basis.piTensorProduct_apply]
  rfl

include hb in
omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- The states are rescaled products of matrix units. -/
theorem blockLabelBasis_apply (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    blockLabelBasis V E bJ ⟨j, a⟩ =
      (∏ e, ρ (j e) (a e).1 / ρ (j e) (a e).2) • labelBasis d V E ⟨j, a⟩ := by
  classical
  have h2 : ∀ e, DFinsupp.basis bJ ⟨j e, a e⟩ =
      (ρ (j e) (a e).1 / ρ (j e) (a e).2) • unitBasis d ⟨j e, a e⟩ := fun e ↦ by
    rw [dfinsuppBasis_apply, hb, unitBasis_apply, ← DFinsupp.single_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]
  rw [blockLabelBasis_eq_tprod, labelBasis_apply, ← TensorProduct.tmul_smul,
    ← MultilinearMap.map_smul_univ]
  simp only [h2]

/-! ### The weights of the link ends at a vertex -/

variable {Λ} in
/-- **The weight of the vertex indices**: the product over the link ends at `v` of `ρ_J(a)` at an
outgoing and of `ρ_J(b)⁻¹` at an incoming link. -/
def vertexWeight (ρ : ∀ J, d J → ℂ) (j : E → ι) (v : V) (x : VertexIdx Λ d j v) : ℂ :=
  (∏ e : {e // Λ.src e = v}, ρ (j e) (x (.inl e))) *
    ∏ e : {e // Λ.dst e = v}, (ρ (j e) (x (.inr e)))⁻¹

include hρ in
omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq E] [Fintype V] in
theorem vertexWeight_ne_zero (j : E → ι) (v : V) (x : VertexIdx Λ d j v) :
    vertexWeight ρ j v x ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hρ _ _)
    (Finset.prod_ne_zero_iff.2 fun _ _ ↦ inv_ne_zero (hρ _ _))

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq E] in
/-- The factors of the links regroup by vertices. -/
theorem prod_vertexWeight (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    ∏ v, vertexWeight ρ j v (vertexEquiv Λ j a v) =
      ∏ e, ρ (j e) (a e).1 / ρ (j e) (a e).2 := by
  simp only [vertexWeight, Finset.prod_mul_distrib, div_eq_mul_inv]
  congr 1
  · exact prod_prod_fiber Λ.src fun e _ ↦ ρ (j e) (a e).1
  · exact prod_prod_fiber Λ.dst fun e _ ↦ (ρ (j e) (a e).2)⁻¹

/-! ### The inner product of spin-network states -/

include hb hρ in
omit [DecidableEq ι] in
/-- The coefficients of a spin-network state in the orthonormal states. -/
theorem blockLabelBasis_repr_spinNetwork (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) :
    (blockLabelBasis V E bJ).repr (spinNetwork d V E Λ j T) =
      ∑ a, Finsupp.single ⟨j, a⟩ (∏ v, (vertexWeight ρ j v (vertexEquiv Λ j a v))⁻¹ *
        T v (vertexEquiv Λ j a v)) := by
  rw [← LinearEquiv.eq_symm_apply, map_sum, spinNetwork, sectorEmb_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : ∏ v, vertexWeight ρ j v (vertexEquiv Λ j a v) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ vertexWeight_ne_zero Λ hρ j v _
  rw [Basis.repr_symm_single, blockLabelBasis_apply hb, ← prod_vertexWeight Λ, smul_smul,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_right_comm, inv_mul_cancel₀ hw, one_mul]

include hb hρ in
omit [DecidableEq ι] [DecidableEq V] in
/-- A spin-network state has no component in the sectors of other labellings. -/
theorem blockLabelBasis_repr_spinNetwork_of_ne {j : E → ι} (T : ∀ v, VertexIdx Λ d j v → ℂ)
    {p : Σ j : E → ι, ∀ e, d (j e) × d (j e)} (hp : p.1 ≠ j) :
    (blockLabelBasis V E bJ).repr (spinNetwork d V E Λ j T) p = 0 := by
  classical
  rw [blockLabelBasis_repr_spinNetwork Λ hb hρ, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a _ ↦ Finsupp.single_eq_of_ne fun h ↦ hp (congrArg Sigma.fst h)

include hb hρ in
omit [DecidableEq ι] in
/-- **The inner product of two spin-network states**: zero for different labellings, and for the
same labelling the product over the vertices of the weighted pairings of the vertex tensors. -/
theorem basisInner_spinNetwork (j : E → ι) (T T' : ∀ v, VertexIdx Λ d j v → ℂ) :
    basisInner (blockLabelBasis V E bJ) (spinNetwork d V E Λ j T) (spinNetwork d V E Λ j T') =
      ∏ v, star ((vertexWeight ρ j v)⁻¹ * T v) ⬝ᵥ ((vertexWeight ρ j v)⁻¹ * T' v) := by
  classical
  have hs : ((blockLabelBasis V E bJ).repr (spinNetwork d V E Λ j T)).support ⊆
      Finset.univ.map (Function.Embedding.sigmaMk j) := fun p hp ↦ by
    by_cases h : p.1 = j
    · obtain ⟨j', a⟩ := p
      obtain rfl : j' = j := h
      exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩
    · exact absurd (blockLabelBasis_repr_spinNetwork_of_ne Λ hb hρ T h)
        (Finsupp.mem_support_iff.1 hp)
  have hc : ∀ (T : ∀ v, VertexIdx Λ d j v → ℂ) a,
      (blockLabelBasis V E bJ).repr (spinNetwork d V E Λ j T) ⟨j, a⟩ =
        ∏ v, ((vertexWeight ρ j v)⁻¹ * T v : VertexIdx Λ d j v → ℂ) (vertexEquiv Λ j a v) :=
    fun T a ↦ by
    rw [blockLabelBasis_repr_spinNetwork Λ hb hρ, Finsupp.finsetSum_apply,
      Finset.sum_eq_single a (fun a' _ h ↦ by simp [h]) (by simp), Finsupp.single_eq_same]
    rfl
  rw [basisInner_eq_sum _ hs, Finset.sum_map]
  simp only [Function.Embedding.sigmaMk_apply, hc, star_prod, ← Finset.prod_mul_distrib]
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.prod_sum, ← (vertexEquiv Λ j).sum_comp]

include hb hρ in
omit [DecidableEq ι] [DecidableEq V] in
/-- Spin-network states with different labellings are orthogonal. -/
theorem basisInner_spinNetwork_of_ne {j j' : E → ι} (h : j ≠ j')
    (T : ∀ v, VertexIdx Λ d j v → ℂ) (T' : ∀ v, VertexIdx Λ d j' v → ℂ) :
    basisInner (blockLabelBasis V E bJ) (spinNetwork d V E Λ j T) (spinNetwork d V E Λ j' T') =
      0 := by
  classical
  rw [basisInner_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpj : p.1 = j := by
    by_contra h'
    exact Finsupp.mem_support_iff.1 hp (blockLabelBasis_repr_spinNetwork_of_ne Λ hb hρ T h')
  change _ * _ = _
  rw [blockLabelBasis_repr_spinNetwork_of_ne Λ hb hρ T' (hpj ▸ h), mul_zero]

/-! ### The orthonormal basis -/

include hρ in
omit [DecidableEq ι] [Fintype V] in
/-- **The intertwiners at a vertex have a basis orthonormal for the weighted pairing**:
Gram–Schmidt orthonormalization (`Submodule.exists_basis_star_dotProduct_eq_ite`) of the
intertwiners divided by the weights. -/
theorem exists_basis_intertwiners (j : E → ι) (v : V) :
    ∃ b : Basis (Fin (finrank ℂ (intertwiners Λ D j v))) ℂ (intertwiners Λ D j v), ∀ i i',
      star ((vertexWeight ρ j v)⁻¹ * (b i : VertexIdx Λ d j v → ℂ)) ⬝ᵥ
        ((vertexWeight ρ j v)⁻¹ * (b i' : VertexIdx Λ d j v → ℂ)) = if i = i' then 1 else 0 := by
  let e : (VertexIdx Λ d j v → ℂ) ≃ₗ[ℂ] (VertexIdx Λ d j v → ℂ) :=
    LinearEquiv.piCongrRight fun x ↦
      LinearEquiv.smulOfNeZero ℂ ℂ _ (inv_ne_zero (vertexWeight_ne_zero Λ hρ j v x))
  have he : ∀ T, e T = (vertexWeight ρ j v)⁻¹ * T := fun _ ↦ rfl
  let f := e.submoduleMap (intertwiners Λ D j v)
  obtain ⟨b, hb⟩ := Submodule.exists_basis_star_dotProduct_eq_ite
    ((intertwiners Λ D j v).map e.toLinearMap)
  refine ⟨(b.map f.symm).reindex (finCongr f.finrank_eq.symm), fun i i' ↦ ?_⟩
  have h : ∀ i, (vertexWeight ρ j v)⁻¹ *
      (((b.map f.symm).reindex (finCongr f.finrank_eq.symm) i : intertwiners Λ D j v) :
        VertexIdx Λ d j v → ℂ) = (b ((finCongr f.finrank_eq.symm).symm i)).1 := fun i ↦ by
    rw [Basis.reindex_apply, Basis.map_apply]
    exact (he _).symm.trans (congrArg Subtype.val (f.apply_symm_apply _))
  rw [h, h, hb]
  simp

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] in
/-- **Spin-network states are multilinear in the vertex tensors.** -/
theorem spinNetwork_sum_smul (j : E → ι) {κ : V → Type*} [∀ v, Fintype (κ v)] (c : ∀ v, κ v → ℂ)
    (T : ∀ v, κ v → VertexIdx Λ d j v → ℂ) :
    spinNetwork d V E Λ j (fun v ↦ ∑ i, c v i • T v i) =
      ∑ i : ∀ v, κ v, (∏ v, c v (i v)) • spinNetwork d V E Λ j fun v ↦ T v (i v) := by
  classical
  simp only [spinNetwork, ← map_smul, ← map_sum]
  congr 1
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib]

include hb hρ in
/-- **The gauge-invariant states have an orthonormal basis of spin-network states**, one for
every labelling `j` of the links and every choice of a basis intertwiner at each vertex, for any
group and any family of representations. The inner product is the one in which the states
`⊗_e |j_e, a_e, b_e⟩` of the bases `bJ` are orthonormal. -/
theorem exists_basis_physical_spinNetwork :
    ∃ B : Basis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) ℂ
        (pureSystem C Λ).physical,
      (∀ p p', basisInner (blockLabelBasis V E bJ) (B p : PureSpace d V E) (B p') =
        if p = p' then 1 else 0) ∧
      ∀ p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v)),
        ∃ T : ∀ v, VertexIdx Λ d p.1 v → ℂ, (∀ v, T v ∈ intertwiners Λ D p.1 v) ∧
          (B p : PureSpace d V E) = spinNetwork d V E Λ p.1 T := by
  classical
  choose b hbo using exists_basis_intertwiners (D := D) Λ hρ
  let F : (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) → (pureSystem C Λ).physical :=
    fun p ↦ ⟨spinNetwork d V E Λ p.1 fun v ↦ (b p.1 v (p.2 v)).1,
      spinNetwork_mem_physical C Λ p.1 (T := fun v ↦ (b p.1 v (p.2 v)).1)
        fun v ↦ (b p.1 v (p.2 v)).2⟩
  have hF : ∀ p p', basisInner (blockLabelBasis V E bJ) (F p : PureSpace d V E) (F p') =
      if p = p' then 1 else 0 := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    by_cases hj : j = j'
    · subst hj
      refine (basisInner_spinNetwork Λ hb hρ j _ _).trans ?_
      rw [Finset.prod_congr rfl fun v _ ↦ hbo j v (i v) (i' v), Fintype.prod_ite_zero]
      simp [funext_iff]
    · rw [ite_eq_right fun h ↦ hj (congrArg Sigma.fst h)]
      exact basisInner_spinNetwork_of_ne Λ hb hρ hj _ _
  have hli : LinearIndependent ℂ F :=
    LinearIndependent.of_comp (pureSystem C Λ).physical.subtype
      (linearIndependent_of_basisInner (blockLabelBasis V E bJ) hF)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range F) := by
    rintro ⟨Ψ, hΨ⟩ -
    suffices h : Ψ ∈ (Submodule.span ℂ (Set.range F)).map (Submodule.subtype _) by
      obtain ⟨Φ, hΦ, rfl⟩ := h
      exact hΦ
    rw [Submodule.map_span, ← Set.range_comp]
    rw [physical_eq_span_spinNetwork] at hΨ
    refine Submodule.span_le.2 ?_ hΨ
    rintro _ ⟨j, T, hT, rfl⟩
    have hexp : T = fun v ↦ ∑ i, (b j v).repr ⟨T v, hT v⟩ i • (b j v i : VertexIdx Λ d j v → ℂ) :=
      funext fun v ↦ by
        have h := congrArg Subtype.val ((b j v).sum_repr ⟨T v, hT v⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
    rw [SetLike.mem_coe, hexp, spinNetwork_sum_smul]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, i⟩, rfl⟩)
  refine ⟨Basis.mk hli hspan, fun p p' ↦ ?_, fun p ↦ ⟨fun v ↦ (b p.1 v (p.2 v)).1,
    fun v ↦ (b p.1 v (p.2 v)).2, ?_⟩⟩
  · rw [Basis.mk_apply, Basis.mk_apply, hF]
  · rw [Basis.mk_apply]

end RepBasis

end LGT
