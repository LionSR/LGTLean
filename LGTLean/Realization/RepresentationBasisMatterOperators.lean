/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisMatterSpinNetwork
import LGTLean.Rep.FactorizedSectors

/-!
# Gauge-invariant operators in the representation basis, with infinitely many matter multiplets

The gauge theory with matter in the representation basis (`LGT.RepBasis.matterSystem`), for matter
that need not be finite-dimensional. The matter space at `v` has a basis `|q, x⟩` sorted into finite
multiplets `q`, on each of which the gauge group acts by a representation `R_{v,q}`; there may be
infinitely many multiplets, as for a bosonic mode with its occupation numbers. Matter of finite
dimension is one multiplet, and is treated, with the gauge-invariant states and the dimensions, in
`LGTLean/Realization/RepresentationBasisMatterSpinNetwork.lean`.

The states `|q, j; x⟩` are sorted into the sectors of the multiplets `q_v` and the link labels `j_e`
(`LGT.RepBasis.multipletBasis`), and a gauge transformation keeps every sector and acts at the
vertex `v` by `R_{v,q_v} ⊗ ⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}`
(`LGT.RepBasis.gauge_multipletBasis`). Hence, by `LGTLean/Rep/FactorizedSectors.lean`:

* an operator commutes with every gauge transformation exactly when each of its blocks is a
  combination of products of intertwiners at the vertices
  (`LGT.RepBasis.commute_multipletGauge_iff_block_mem_span`), for every linear operator;
* the gauge-invariant operators with finitely many nonzero blocks are spanned by the operator spin
  networks with matter (`LGT.RepBasis.commute_multipletGauge_iff_mem_span_sectorSpinNetwork`).

The strings `ψ† U(p) ψ` between two vertices are particular operators of this kind.

## Sources

Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812: the
gauge-invariant operators are said to be traces of products of group elements along closed loops
and along open loops bounded by two fermionic operators. The representation basis and the gauge
transformation are those of Zohar and Burrello, arXiv:1409.3085v2, `Fourier` (lines 93–101) and
`gaugetr` (lines 356–370). The operator form of spin networks is not stated in the local sources.

**Scope restriction (operators with finitely many nonzero blocks):** the sources do not specify the
class of operators; the spanning statement is for the operators with finitely many nonzero blocks,
the characterization of the blocks for every linear operator. Recorded in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.
-/

open Matrix ManyBody
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

/-! ### The basis sorted by sectors -/

variable {Q : V → Type*} {XM : ∀ v, Q v → Type*} (Λ : Lattice V E)

variable (d XM) in
/-- **The indices at a vertex** in the sector of matter labels `q` and link labels `j`: an index
of the matter multiplet `q_v` and one index for every link end at `v`. -/
abbrev MultipletVertexIdx (s : (∀ v, Q v) × (E → ι)) (v : V) : Type _ :=
  XM v (s.1 v) × VertexIdx Λ d s.2 v

variable (d) in
/-- The indices of the matter multiplets and of the links in a sector, regrouped by vertices. -/
def multipletVertexEquiv (s : (∀ v, Q v) × (E → ι)) :
    (∀ v, XM v (s.1 v)) × (∀ e, d (s.2 e) × d (s.2 e)) ≃ ∀ v, MultipletVertexIdx d XM Λ s v :=
  ((Equiv.refl _).prodCongr (vertexEquiv Λ s.2)).trans (Equiv.arrowProdEquivProdArrow V _ _).symm

variable (d) in
/-- The configurations of matter and links, sorted into sectors, with the indices of every sector
grouped by vertices. -/
def multipletLabelEquiv :
    (∀ v, Σ q, XM v q) × (E → Σ J, d J × d J) ≃
      Σ s : (∀ v, Q v) × (E → ι), ∀ v, MultipletVertexIdx d XM Λ s v where
  toFun p := ⟨(fun v ↦ (p.1 v).1, fun e ↦ (p.2 e).1),
    multipletVertexEquiv d Λ (fun v ↦ (p.1 v).1, fun e ↦ (p.2 e).1)
      (fun v ↦ (p.1 v).2, fun e ↦ (p.2 e).2)⟩
  invFun y := (fun v ↦ ⟨y.1.1 v, ((multipletVertexEquiv d Λ y.1).symm y.2).1 v⟩,
    fun e ↦ ⟨y.1.2 e, ((multipletVertexEquiv d Λ y.1).symm y.2).2 e⟩)
  left_inv _ := rfl
  right_inv y := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (multipletVertexEquiv d Λ y.1).apply_symm_apply y.2

variable [Fintype V] [Fintype E] (bM : ∀ v, Module.Basis (Σ q, XM v q) ℂ (MM v))

variable (d) in
/-- **The basis `|q, j; x⟩`** of the theory with matter: the product of a basis vector of the
multiplet `q_v` at every vertex and a matrix unit of the block `j_e` on every link, with the
indices grouped by vertices. -/
def multipletBasis : Module.Basis (Σ s : (∀ v, Q v) × (E → ι), ∀ v, MultipletVertexIdx d XM Λ s v) ℂ
    (MatterSpace d E MM) :=
  (stateBasis d MM bM fun J ↦ Matrix.stdBasis ℂ (d J) (d J)).reindex (multipletLabelEquiv d Λ)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem multipletBasis_apply (s : (∀ v, Q v) × (E → ι))
    (p : (∀ v, XM v (s.1 v)) × (∀ e, d (s.2 e) × d (s.2 e))) :
    multipletBasis d Λ bM ⟨s, multipletVertexEquiv d Λ s p⟩ =
      (PiTensorProduct.tprod ℂ fun v ↦ bM v ⟨s.1 v, p.1 v⟩) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ unitBasis d ⟨s.2 e, p.2 e⟩ := by
  have h : multipletLabelEquiv d Λ (fun v ↦ ⟨s.1 v, p.1 v⟩, fun e ↦ ⟨s.2 e, p.2 e⟩) =
      ⟨s, multipletVertexEquiv d Λ s p⟩ := rfl
  rw [multipletBasis, ← h, Module.Basis.reindex_apply, Equiv.symm_apply_apply, stateBasis,
    Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  rfl

/-! ### The gauge action -/

variable [∀ v q, Fintype (XM v q)] [∀ v q, DecidableEq (XM v q)]
  (C : Coupling D Dj) (m : ∀ v, Matter Dj (Module.End ℂ (MM v)))
  (R : ∀ v q, G →* Matrix (XM v q) (XM v q) ℂ)

variable (D) in
/-- **The representation at a vertex** in the sector `(q, j)`: that of the matter multiplet `q_v`
times `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}`. -/
def multipletVertexRep (s : (∀ v, Q v) × (E → ι)) (v : V) :
    G →* Matrix (MultipletVertexIdx d XM Λ s v) (MultipletVertexIdx d XM Λ s v) ℂ :=
  kroneckerHom (R v (s.1 v)) (vertexRep Λ D s.2 v)

variable {bM m R}

/-- **A gauge transformation keeps every sector and acts vertex by vertex** by
`LGT.RepBasis.multipletVertexRep`. -/
theorem gauge_multipletBasis
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩) (k : V → G) :
    SectorBasis.IsSectorAction (multipletBasis d Λ bM)
      ((matterSystem C Λ m).gauge k : Module.End ℂ (MatterSpace d E MM))
      fun s ↦ piKroneckerHom (multipletVertexRep D Λ R s) k := by
  intro s x
  obtain ⟨p, rfl⟩ := (multipletVertexEquiv d Λ s).surjective x
  rw [← (multipletVertexEquiv d Λ s).sum_comp, Fintype.sum_prod_type, multipletBasis_apply,
    matterSystem, GaugeSystem.tensor_gauge_tprod]
  have hlink : ∀ e, ((C.gaugeLink.leftRight (k (Λ.src e), k (Λ.dst e)) :
      (Module.End ℂ (Space d))ˣ) : Module.End ℂ (Space d)) (unitBasis d ⟨s.2 e, p.2 e⟩) =
        ∑ a, (dualHom (D (s.2 e)) (k (Λ.src e)) ⊗ₖ D (s.2 e) (k (Λ.dst e))) a (p.2 e) •
          unitBasis d ⟨s.2 e, a⟩ := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    exact leftHom_rightHom_unitBasis _ _ _ _
  simp only [hlink, hR]
  rw [MultilinearMap.map_sum, MultilinearMap.map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, TensorProduct.smul_tmul_smul,
    multipletBasis_apply]
  congr 1
  have h := congrFun₂ (sectorGauge_eq_submatrix Λ D s.2 k) a (p.2)
  rw [sectorGauge_apply, piKronecker_apply] at h
  simp only [RingHom.id_apply]
  rw [h]
  simp [multipletVertexRep, multipletVertexEquiv, Equiv.arrowProdEquivProdArrow,
    Finset.prod_mul_distrib]

/-! ### Gauge-invariant operators -/

/-- **An operator of the theory with matter is gauge invariant exactly when each of its blocks**
`⟨q, j; x| O |q', j'; x'⟩` **is a combination of products `Π_v T_v(x_v, x'_v)` of intertwiners**
`T_v` from the vertex representation of `(q', j')` to that of `(q, j)`
(`LGT.RepBasis.multipletVertexRep`). This holds for every linear operator, any
group and any family of representations. -/
theorem commute_multipletGauge_iff_block_mem_span
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩)
    (O : Module.End ℂ (MatterSpace d E MM)) :
    (∀ k : V → G, Commute ((matterSystem C Λ m).gauge k : Module.End ℂ _) O) ↔
      ∀ s s', SectorBasis.block (multipletBasis d Λ bM) s s' O ∈
        Submodule.span ℂ {M | ∃ T : ∀ v,
            Matrix (MultipletVertexIdx d XM Λ s v) (MultipletVertexIdx d XM Λ s' v) ℂ,
          (∀ v, T v ∈ repIntertwiners (multipletVertexRep D Λ R s v)
            (multipletVertexRep D Λ R s' v)) ∧ M = Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v)} :=
  commute_gauge_iff_block_mem_span (gauge_multipletBasis Λ C hR) O

/-- **Operator spin networks with matter span the gauge-invariant operators**: the operators with
finitely many nonzero blocks that commute with every gauge transformation are the finite
combinations of the operators `Σ_{x, x'} Π_v T_v(x_v, x'_v) |q, j; x⟩⟨q', j'; x'|` with an
intertwiner `T_v` of the matter and the link ends at every vertex. -/
theorem commute_multipletGauge_iff_mem_span_sectorSpinNetwork
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩)
    (O : Module.End ℂ (MatterSpace d E MM)) :
    (O ∈ SectorBasis.finiteBlockOperators (multipletBasis d Λ bM) ∧
        ∀ k : V → G, Commute ((matterSystem C Λ m).gauge k : Module.End ℂ _) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : (∀ v, Q v) × (E → ι)) (T : ∀ v,
            Matrix (MultipletVertexIdx d XM Λ s v) (MultipletVertexIdx d XM Λ s' v) ℂ),
          (∀ v, T v ∈ repIntertwiners (multipletVertexRep D Λ R s v)
            (multipletVertexRep D Λ R s' v)) ∧
              O' = sectorSpinNetwork (multipletBasis d Λ bM) s s' T} :=
  commute_gauge_iff_mem_span_sectorSpinNetwork (gauge_multipletBasis Λ C hR) O

end RepBasis

end LGT
