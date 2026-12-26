/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLatticeL2
import LGTLean.Realization.RepresentationBasisSpinNetworkBasis

/-!
# Spin networks form a Hilbert basis of the gauge-invariant functions in `L²(G^E)`

Let `G` be a compact group with Haar measure `μ` of total mass one and a complete family `D^J` of
unitary irreducible representations (`LGT.CompactGroup.IrrepFamily`; one exists for every group,
`LGT.CompactGroup.dualFamily`), and let `Λ` be a finite lattice with links `E` and vertices `V`,
loops and multiple links allowed. A **spin network** is given by a labelling `j : E → ι` of the
links by irreducible representations and an intertwiner `T_v ∈ Inv_v(j)` at every vertex, an
invariant vector of `⊗_{e out of v} V_{j_e}^* ⊗ ⊗_{e into v} V_{j_e}` (`LGT.intertwiners`). Its
function on the configurations `U ∈ G^E` is

`Ψ_{j,T}(U) = ∏_e √(dim j_e) · Σ_{m,n} ∏_v T_v(m, n at v) ∏_e D^{j_e}_{m_e n_e}(U_e)`

(`LGT.CompactGroup.IrrepFamily.coeFn_latticeL2_spinNetwork`), the row index `m_e` contracted with
the tensor at the source of `e` and the column index `n_e` with the tensor at its target. This file
proves:

* `⟪Ψ_{j,T}, Ψ_{j',T'}⟫ = δ_{j j'} ∏_v ⟨T_v, T'_v⟩` in `L²(G^E)`
  (`LGT.CompactGroup.IrrepFamily.inner_latticeL2_spinNetwork`,
  `LGT.CompactGroup.IrrepFamily.inner_latticeL2_spinNetwork_of_ne`);
* **for every choice of orthonormal bases of the intertwiner spaces `Inv_v(j)`, the spin networks
  of the basis intertwiners form a Hilbert basis of the closed subspace of gauge-invariant functions
  in `L²(G^E)`** (`LGT.CompactGroup.IrrepFamily.spinNetworkHilbertBasis`), indexed by the
  labellings `j` of the links and one basis intertwiner at every vertex;
* such bases exist, so that `L²(G^E)^{G^V}` has a Hilbert basis of spin networks indexed by
  `Σ_j ∏_v {1, …, dim Inv_v(j)}`
  (`LGT.CompactGroup.IrrepFamily.exists_hilbertBasis_spinNetwork`).

The group is any compact topological group and no truncation is made. The orthonormality is that of
the representation basis; the completeness combines the spanning of the gauge-invariant finitely
supported wave functions by spin networks (`LGT.RepBasis.physical_eq_span_spinNetwork`) with their
density in the gauge-invariant functions
(`LGT.CompactGroup.IrrepFamily.topologicalClosure_map_physical`), which rests on the Peter–Weyl
theorem.

## Sources

The representation basis on one link is arXiv:1409.3085v2 (Zohar, Burrello), `Fourier`, lines
76–101; the left and right actions are lines 103–110 and the gauge transformation with the physical
states lines 356–370.

The theorem is Baez, arXiv:gr-qc/9411007, Lemma `lem2.5` and the paragraph after it (`main.tex`,
lines 305–320): for a compact Lie group and a finite directed graph, `L²(𝒜/𝒢)` is
`⊕_ρ ⊗_v Inv(v, ρ)`, and the states `Ψ_{ρ,ι}` with `ι_v` in an orthonormal basis of `Inv(v, ρ)`
form an orthonormal basis. Here the group is any compact topological group, the bundle is
trivialized, and `L²(𝒜/𝒢)` is the space of gauge-invariant functions in `L²(G^E)`, as in the source
(lines 231–234). The source puts `ρ_e` at the source of the edge and `ρ_e^*` at its target; here
the row index of `D^{j_e}`, which transforms in the dual, is at the source. Haegeman et al.,
arXiv:1407.1025v2, line 171, relate the projector onto the gauge-invariant subspace to spin
networks.

## Main definitions

* `LGT.CompactGroup.IrrepFamily.spinNetworkHilbertBasis` — the Hilbert basis of spin networks for
  given orthonormal bases of the intertwiners.
-/

open Matrix MeasureTheory ManyBody Module
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace RepBasis

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]

/-- The coupling to a link variable without components. The gauge transformations of the pure
gauge theory `LGT.RepBasis.pureSystem` do not depend on the coupling, and statements that involve
only them are proved with this one. -/
private def emptyCoupling {G : Type*} [Group G] [∀ J, DecidableEq (d J)]
    (D : ∀ J, G →* Matrix (d J) (d J) ℂ) : Coupling D (1 : G →* Matrix Empty Empty ℂ) where
  nbr _ := ∅
  φ m := m.elim
  ψ m := m.elim
  φ' m := m.elim
  ψ' m := m.elim
  φ_eq _ _ _ m := m.elim
  ψ_eq _ _ _ m := m.elim
  φ'_eq _ _ _ m := m.elim
  ψ'_eq _ _ _ m := m.elim

end RepBasis

namespace CompactGroup

/-- A family of vectors of a subspace `P` of a Hilbert space whose closed span is `P` is complete in
`P`: only zero in `P` is orthogonal to it. -/
theorem orthogonal_span_eq_bot_of_topologicalClosure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : Submodule ℂ H} {κ : Type*} (v : κ → P)
    (h : (Submodule.span ℂ (Set.range fun i ↦ (v i : H))).topologicalClosure = P) :
    (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  have hmem : (f : H) ∈ (Submodule.span ℂ (Set.range fun i ↦ (v i : H)))ᗮ := by
    have hr : (Set.range fun i ↦ (v i : H)) = P.subtype '' Set.range v := by
      rw [← Set.range_comp]
      rfl
    rw [hr, ← Submodule.map_span]
    rintro _ ⟨g, hg, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hf g hg
  rw [← Submodule.orthogonal_closure, h] at hmem
  exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hmem _ f.property))

namespace IrrepFamily

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] (D : IrrepFamily G d) (μ : Measure G) [IsProbabilityMeasure μ]
  {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-! ### Spin networks as functions on `G^E` -/

omit [IsTopologicalGroup G] in
/-- **The function of a spin network** on the configurations `U ∈ G^E`: the contraction of
`⊗_e √(dim j_e) D^{j_e}(U_e)` with the vertex tensors, the row index of every link at its source and
the column index at its target. -/
theorem coeFn_latticeL2_spinNetwork (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) :
    D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun U ↦ (∏ e, sqrtDim d (j e)) * ∑ a : ∀ e, d (j e) × d (j e),
        (∏ v, T v (vertexEquiv Λ j a v)) * ∏ e, D.rep (j e) (U e) (a e).1 (a e).2 := by
  rw [RepBasis.spinNetwork, SectorBasis.sectorEmb_apply, map_sum]
  simp only [map_smul, latticeL2_labelBasis]
  have h : ∀ᵐ U ∂Measure.pi fun _ : E ↦ μ, ∀ a : ∀ e, d (j e) × d (j e),
      ((∏ v, T v (vertexEquiv Λ j a v)) • D.labelState μ ⟨j, a⟩ :
        Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) U =
      (∏ v, T v (vertexEquiv Λ j a v)) *
        ∏ e, sqrtDim d (j e) * D.rep (j e) (U e) (a e).1 (a e).2 :=
    Filter.eventually_all.2 fun a ↦ by
      filter_upwards [Lp.coeFn_smul (∏ v, T v (vertexEquiv Λ j a v)) (D.labelState μ ⟨j, a⟩),
        D.coeFn_labelState μ ⟨j, a⟩] with U h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun a ↦
    ((∏ v, T v (vertexEquiv Λ j a v)) • D.labelState μ ⟨j, a⟩ :
      Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)), h] with U h1 h2
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h2, Finset.prod_mul_distrib]
  ring

variable [μ.IsMulLeftInvariant]

omit [Fintype V] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace G] [Group G] [Fintype E] in
private theorem stdBasis_eq_single_div (J : ι) (m n : d J) :
    Matrix.stdBasis ℂ (d J) (d J) (m, n) = Matrix.single m n ((1 : ℂ) / 1) := by
  rw [Matrix.stdBasis_eq_single, div_one]

/-- **Spin networks of different labellings are orthogonal** in `L²(G^E)`. -/
theorem inner_latticeL2_spinNetwork_of_ne {j j' : E → ι} (hj : j ≠ j')
    (T : ∀ v, VertexIdx Λ d j v → ℂ) (T' : ∀ v, VertexIdx Λ d j' v → ℂ) :
    ⟪D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T),
      D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j' T')⟫_ℂ = 0 := by
  rw [inner_latticeL2]
  exact RepBasis.basisInner_spinNetwork_of_ne Λ (w := fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    stdBasis_eq_single_div hj T T'

/-- **The inner product of two spin networks of one labelling in `L²(G^E)` is the product over the
vertices of the inner products of the intertwiners**:
`⟪Ψ_{j,T}, Ψ_{j,T'}⟫ = ∏_v Σ_x conj(T_v(x)) T'_v(x)`. -/
theorem inner_latticeL2_spinNetwork [DecidableEq V] (j : E → ι)
    (T T' : ∀ v, VertexIdx Λ d j v → ℂ) :
    ⟪D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T),
      D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T')⟫_ℂ = ∏ v, star (T v) ⬝ᵥ T' v := by
  rw [inner_latticeL2]
  refine (RepBasis.basisInner_spinNetwork Λ (w := fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    stdBasis_eq_single_div j T T').trans (Finset.prod_congr rfl fun v _ ↦ ?_)
  have h : vertexWeight Λ (d := d) (fun _ _ ↦ (1 : ℂ)) j v = 1 := by
    funext x
    simp [vertexWeight]
  rw [h, one_mul, one_mul]

variable [DecidableEq V]

/-- **Spin networks with intertwiners at every vertex are gauge invariant** functions in
`L²(G^E)`. -/
theorem latticeL2_spinNetwork_mem_gaugeInvariantL2 (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D.rep j v) :
    D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T) ∈ gaugeInvariantL2 μ Λ := by
  classical
  exact (D.latticeL2_mem_gaugeInvariantL2_iff μ (RepBasis.emptyCoupling D.rep) Λ _).2
    (RepBasis.spinNetwork_mem_physical _ Λ j hT)

/-- **The gauge-invariant functions in `L²(G^E)` are the closed span of the spin networks.** -/
theorem gaugeInvariantL2_eq_topologicalClosure_span :
    gaugeInvariantL2 μ Λ = (Submodule.span ℂ {f | ∃ (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ),
      (∀ v, T v ∈ intertwiners Λ D.rep j v) ∧
        f = D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ j T)}).topologicalClosure := by
  classical
  rw [← D.topologicalClosure_map_physical μ (RepBasis.emptyCoupling D.rep) Λ,
    RepBasis.physical_eq_span_spinNetwork, Submodule.map_span]
  congr 2
  ext f
  constructor
  · rintro ⟨_, ⟨j, T, hT, rfl⟩, rfl⟩
    exact ⟨j, T, hT, rfl⟩
  · rintro ⟨j, T, hT, rfl⟩
    exact ⟨_, ⟨j, T, hT, rfl⟩, rfl⟩

/-! ### The Hilbert basis -/

section Basis

variable {κ : (E → ι) → V → Type*} (b : ∀ j v, Basis (κ j v) ℂ (intertwiners Λ D.rep j v))

/-- **The spin network of a choice of basis intertwiners**, as a gauge-invariant function in
`L²(G^E)`: a labelling `j` of the links and one vector of the given basis of `Inv_v(j)` at every
vertex. -/
def basisSpinNetwork (p : Σ j : E → ι, ∀ v, κ j v) : gaugeInvariantL2 μ Λ :=
  ⟨D.latticeL2 V μ (RepBasis.spinNetwork d V E Λ p.1 fun v ↦ b p.1 v (p.2 v)),
    D.latticeL2_spinNetwork_mem_gaugeInvariantL2 μ Λ p.1 fun v ↦ (b p.1 v (p.2 v)).property⟩

/-- **The gauge-invariant functions are the closed span of the spin networks of any bases of the
intertwiners.** -/
theorem topologicalClosure_span_basisSpinNetwork :
    (Submodule.span ℂ (Set.range fun p ↦
      (D.basisSpinNetwork μ Λ b p : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)))).topologicalClosure =
      gaugeInvariantL2 μ Λ := by
  classical
  refine Eq.trans ?_ (D.topologicalClosure_map_physical μ (RepBasis.emptyCoupling D.rep) Λ)
  rw [RepBasis.physical_eq_span_spinNetwork_basis _ Λ b, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **Spin networks of bases of the intertwiners are complete**: a gauge-invariant function in
`L²(G^E)` orthogonal to all of them vanishes. -/
theorem orthogonal_span_basisSpinNetwork :
    (Submodule.span ℂ (Set.range (D.basisSpinNetwork μ Λ b)))ᗮ = ⊥ :=
  orthogonal_span_eq_bot_of_topologicalClosure _ (D.topologicalClosure_span_basisSpinNetwork μ Λ b)

variable [∀ j v, DecidableEq (κ j v)] (hb : ∀ j v i i',
  star (b j v i : VertexIdx Λ d j v → ℂ) ⬝ᵥ (b j v i' : VertexIdx Λ d j v → ℂ) =
    if i = i' then 1 else 0)

include hb in
/-- **Spin networks of orthonormal intertwiners are orthonormal** in `L²(G^E)`. -/
theorem orthonormal_basisSpinNetwork : Orthonormal ℂ (D.basisSpinNetwork μ Λ b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j, i⟩ ⟨j', i'⟩
  rw [Submodule.coe_inner, basisSpinNetwork, basisSpinNetwork]
  by_cases hj : j = j'
  · subst hj
    simp only [inner_latticeL2_spinNetwork, hb, Fintype.prod_boole, Sigma.mk.inj_iff, heq_eq_eq,
      true_and, ← funext_iff]
  · rw [D.inner_latticeL2_spinNetwork_of_ne μ Λ hj, ite_eq_right fun h ↦ hj (congrArg Sigma.fst h)]

/-- **The spin networks form a Hilbert basis of the gauge-invariant functions in `L²(G^E)`**, for
every compact group `G`, every finite lattice and every choice of orthonormal bases of the
intertwiner spaces `Inv_v(j)`: one basis vector for every labelling `j : E → ι` of the links by
irreducible representations and every choice of a basis intertwiner at each vertex. -/
def spinNetworkHilbertBasis :
    HilbertBasis (Σ j : E → ι, ∀ v, κ j v) ℂ (gaugeInvariantL2 μ Λ) :=
  HilbertBasis.mkOfOrthogonalEqBot (D.orthonormal_basisSpinNetwork μ Λ b hb)
    (D.orthogonal_span_basisSpinNetwork μ Λ b)

/-- The vectors of the Hilbert basis are the spin networks of the basis intertwiners. -/
@[simp]
theorem coe_spinNetworkHilbertBasis :
    ⇑(D.spinNetworkHilbertBasis μ Λ b hb) = D.basisSpinNetwork μ Λ b :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Basis

/-- **The gauge-invariant functions in `L²(G^E)` have a Hilbert basis of spin networks**: for a
compact group `G` and a finite lattice there is a Hilbert basis of the closed subspace of
gauge-invariant functions, indexed by the labellings `j : E → ι` of the links by irreducible
representations together with one of `dim Inv_v(j)` intertwiners at every vertex, whose vectors are
the spin networks
`U ↦ ∏_e √(dim j_e) Σ_{m,n} ∏_v T_v(m, n at v) ∏_e D^{j_e}_{m_e n_e}(U_e)` with intertwiners
`T_v ∈ Inv_v(j)`. -/
theorem exists_hilbertBasis_spinNetwork :
    ∃ B : HilbertBasis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D.rep j v))) ℂ
        (gaugeInvariantL2 μ Λ),
      ∀ p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D.rep j v)),
        ∃ T : ∀ v, VertexIdx Λ d p.1 v → ℂ, (∀ v, T v ∈ intertwiners Λ D.rep p.1 v) ∧
          (B p : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) =ᵐ[Measure.pi fun _ : E ↦ μ]
            fun U ↦ (∏ e, sqrtDim d (p.1 e)) * ∑ a : ∀ e, d (p.1 e) × d (p.1 e),
              (∏ v, T v (vertexEquiv Λ p.1 a v)) *
                ∏ e, D.rep (p.1 e) (U e) (a e).1 (a e).2 := by
  have h := fun (j : E → ι) (v : V) ↦ Submodule.exists_basis_star_mul_dotProduct_eq_ite
    (intertwiners Λ D.rep j v) (μ := 1) (fun _ ↦ one_ne_zero)
  choose b hb using h
  simp only [one_mul] at hb
  refine ⟨D.spinNetworkHilbertBasis μ Λ b hb, fun p ↦
    ⟨fun v ↦ b p.1 v (p.2 v), fun v ↦ (b p.1 v (p.2 v)).property, ?_⟩⟩
  rw [coe_spinNetworkHilbertBasis]
  exact D.coeFn_latticeL2_spinNetwork μ Λ p.1 _

end IrrepFamily

end CompactGroup

end LGT

end
