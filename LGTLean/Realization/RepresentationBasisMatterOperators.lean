/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Rep.FactorizedSectors

/-!
# Gauge-invariant operators in the representation basis, with matter

The gauge theory of any group `G` on a finite lattice, every link carrying the link space
`⊕_J V_J ⊗ V_J^*` in the representation basis, one block for every member `D_J` of a family of
matrix representations of `G`, and every vertex carrying matter
(`LGT.RepBasis.matterSystem`). For `SU(2)` with all spins this is the untruncated theory on
finitely supported wave functions (`LGTLean/Models/SU2Lattice/OperatorSpinNetwork.lean`).

The matter space at `v` has a basis `|q, x⟩` sorted into finite multiplets `q`, on each of which the
gauge group acts by a representation `R_{v,q}`; there may be infinitely many multiplets, as for a
bosonic mode with its occupation numbers. Matter of finite dimension is one multiplet
(`LGT.RepBasis.oneMultiplet`), with no hypothesis on the gauge action. The states
`|q, j; x⟩` are sorted into the sectors of the multiplets `q_v` and the link labels `j_e`
(`LGT.RepBasis.matterBasis`), and a gauge transformation keeps every sector and acts at the vertex
`v` by `R_{v,q_v} ⊗ ⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` (`LGT.RepBasis.gauge_matterBasis`).
Hence, by `LGTLean/Rep/FactorizedSectors.lean`:

* an operator commutes with every gauge transformation exactly when each of its blocks is a
  combination of products of intertwiners at the vertices
  (`LGT.RepBasis.commute_matterGauge_iff_sectorBlock_mem_span`), for every linear operator;
* the gauge-invariant operators with finitely many nonzero blocks are spanned by the operator spin
  networks with matter (`LGT.RepBasis.commute_matterGauge_iff_mem_span_sectorSpinNetwork`,
  `LGT.RepBasis.commute_finiteMatterGauge_iff_mem_span_sectorSpinNetwork`).

The strings `ψ† U(p) ψ` between two vertices are particular operators of this kind. The pure theory
is `LGTLean/Realization/RepresentationBasisOperatorSpinNetwork.lean`.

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

/-- **The gauge theory in the representation basis with matter**: the link of the coupling `C` on
every link and the matter `m v` at every vertex `v`. -/
def matterSystem (C : Coupling D Dj) (Λ : Lattice V E) (m : ∀ v, Matter Dj (Module.End ℂ (MM v))) :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun v ↦ Module.End ℂ (MM v))
      (Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) :=
  GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) m

/-! ### The basis sorted by sectors -/

variable {Q : V → Type*} {XM : ∀ v, Q v → Type*} (Λ : Lattice V E)

variable (d XM) in
/-- **The indices at a vertex** in the sector of matter labels `q` and link labels `j`: an index
of the matter multiplet `q_v` and one index for every link end at `v`. -/
abbrev MatterVertexIdx (s : (∀ v, Q v) × (E → ι)) (v : V) : Type _ :=
  XM v (s.1 v) × VertexIdx Λ d s.2 v

variable (d) in
/-- The indices of the matter multiplets and of the links in a sector, regrouped by vertices. -/
def matterVertexEquiv (s : (∀ v, Q v) × (E → ι)) :
    (∀ v, XM v (s.1 v)) × (∀ e, d (s.2 e) × d (s.2 e)) ≃ ∀ v, MatterVertexIdx d XM Λ s v :=
  ((Equiv.refl _).prodCongr (vertexEquiv Λ s.2)).trans (Equiv.arrowProdEquivProdArrow V _ _).symm

variable (d) in
/-- The configurations of matter and links, sorted into sectors, with the indices of every sector
grouped by vertices. -/
def matterLabelEquiv :
    (∀ v, Σ q, XM v q) × (E → Σ J, d J × d J) ≃
      Σ s : (∀ v, Q v) × (E → ι), ∀ v, MatterVertexIdx d XM Λ s v where
  toFun p := ⟨(fun v ↦ (p.1 v).1, fun e ↦ (p.2 e).1),
    matterVertexEquiv d Λ (fun v ↦ (p.1 v).1, fun e ↦ (p.2 e).1)
      (fun v ↦ (p.1 v).2, fun e ↦ (p.2 e).2)⟩
  invFun y := (fun v ↦ ⟨y.1.1 v, ((matterVertexEquiv d Λ y.1).symm y.2).1 v⟩,
    fun e ↦ ⟨y.1.2 e, ((matterVertexEquiv d Λ y.1).symm y.2).2 e⟩)
  left_inv _ := rfl
  right_inv y := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (matterVertexEquiv d Λ y.1).apply_symm_apply y.2

variable [Fintype V] [Fintype E] (bM : ∀ v, Module.Basis (Σ q, XM v q) ℂ (MM v))

variable (d) in
/-- **The basis `|q, j; x⟩`** of the theory with matter: the product of a basis vector of the
multiplet `q_v` at every vertex and a matrix unit of the block `j_e` on every link, with the
indices grouped by vertices. -/
def matterBasis : Module.Basis (Σ s : (∀ v, Q v) × (E → ι), ∀ v, MatterVertexIdx d XM Λ s v) ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  (stateBasis d MM bM fun J ↦ Matrix.stdBasis ℂ (d J) (d J)).reindex (matterLabelEquiv d Λ)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem matterBasis_apply (s : (∀ v, Q v) × (E → ι))
    (p : (∀ v, XM v (s.1 v)) × (∀ e, d (s.2 e) × d (s.2 e))) :
    matterBasis d Λ bM ⟨s, matterVertexEquiv d Λ s p⟩ =
      (PiTensorProduct.tprod ℂ fun v ↦ bM v ⟨s.1 v, p.1 v⟩) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ unitBasis d ⟨s.2 e, p.2 e⟩ := by
  have h : matterLabelEquiv d Λ (fun v ↦ ⟨s.1 v, p.1 v⟩, fun e ↦ ⟨s.2 e, p.2 e⟩) =
      ⟨s, matterVertexEquiv d Λ s p⟩ := rfl
  rw [matterBasis, ← h, Module.Basis.reindex_apply, Equiv.symm_apply_apply, stateBasis,
    Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  rfl

/-! ### The gauge action -/

variable [∀ v q, Fintype (XM v q)] [∀ v q, DecidableEq (XM v q)]
  (C : Coupling D Dj) (m : ∀ v, Matter Dj (Module.End ℂ (MM v)))
  (R : ∀ v q, G →* Matrix (XM v q) (XM v q) ℂ)

variable (D) in
/-- **The representation at a vertex** in the sector `(q, j)`: that of the matter multiplet `q_v`
times `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}`. -/
def matterVertexRep (s : (∀ v, Q v) × (E → ι)) (v : V) :
    G →* Matrix (MatterVertexIdx d XM Λ s v) (MatterVertexIdx d XM Λ s v) ℂ :=
  kroneckerHom (R v (s.1 v)) (vertexRep Λ D s.2 v)

variable {bM m R}

/-- **A gauge transformation keeps every sector and acts vertex by vertex** by
`LGT.RepBasis.matterVertexRep`. -/
theorem gauge_matterBasis
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩)
    (k : V → G) (s : (∀ v, Q v) × (E → ι)) (x : ∀ v, MatterVertexIdx d XM Λ s v) :
    ((matterSystem C Λ m).gauge k : Module.End ℂ _) (matterBasis d Λ bM ⟨s, x⟩) =
      ∑ x', piKroneckerHom (matterVertexRep D Λ R s) k x' x • matterBasis d Λ bM ⟨s, x'⟩ := by
  obtain ⟨p, rfl⟩ := (matterVertexEquiv d Λ s).surjective x
  rw [← (matterVertexEquiv d Λ s).sum_comp, Fintype.sum_prod_type, matterBasis_apply,
    matterSystem, GaugeSystem.tensor_gauge_tprod]
  have hlink : ∀ e, ((C.gaugeLink.leftRight (k (Λ.src e), k (Λ.dst e)) :
      (Module.End ℂ (Space d))ˣ) : Module.End ℂ (Space d)) (unitBasis d ⟨s.2 e, p.2 e⟩) =
        ∑ a, (dualHom (D (s.2 e)) (k (Λ.src e)) ⊗ₖ D (s.2 e) (k (Λ.dst e))) a (p.2 e) •
          unitBasis d ⟨s.2 e, a⟩ := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
    exact leftHom_rightHom_unitBasis D _ _ _ _
  simp only [hlink, hR]
  rw [MultilinearMap.map_sum, MultilinearMap.map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, TensorProduct.smul_tmul_smul,
    matterBasis_apply]
  congr 1
  have h := congrFun₂ (sectorGauge_eq_submatrix Λ D s.2 k) a (p.2)
  rw [sectorGauge_apply, piKronecker_apply] at h
  rw [h]
  simp [matterVertexRep, matterVertexEquiv, Equiv.arrowProdEquivProdArrow,
    Finset.prod_mul_distrib]

/-! ### Gauge-invariant operators -/

/-- **An operator of the theory with matter is gauge invariant exactly when each of its blocks**
`⟨q, j; x| O |q', j'; x'⟩` **is a combination of products `Π_v T_v(x_v, x'_v)` of intertwiners**
`T_v` from the vertex representation of `(q', j')` to that of `(q, j)`
(`LGT.RepBasis.matterVertexRep`). This holds for every linear operator, any group and any family of
representations. -/
theorem commute_matterGauge_iff_sectorBlock_mem_span
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩)
    (O : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) :
    (∀ k : V → G, Commute ((matterSystem C Λ m).gauge k : Module.End ℂ _) O) ↔
      ∀ s s', sectorBlock (matterBasis d Λ bM) s s' O ∈
        Submodule.span ℂ {M | ∃ T : ∀ v,
            Matrix (MatterVertexIdx d XM Λ s v) (MatterVertexIdx d XM Λ s' v) ℂ,
          (∀ v, T v ∈ intertwiningMatrices (matterVertexRep D Λ R s v)
            (matterVertexRep D Λ R s' v)) ∧ M = Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v)} :=
  commute_gauge_iff_sectorBlock_mem_span _ (gauge_matterBasis Λ C hR) O

/-- **Operator spin networks with matter span the gauge-invariant operators**: the operators with
finitely many nonzero blocks that commute with every gauge transformation are the finite
combinations of the operators `Σ_{x, x'} Π_v T_v(x_v, x'_v) |q, j; x⟩⟨q', j'; x'|` with an
intertwiner `T_v` of the matter and the link ends at every vertex. -/
theorem commute_matterGauge_iff_mem_span_sectorSpinNetwork
    (hR : ∀ v g q x, ((m v).charge g : Module.End ℂ (MM v)) (bM v ⟨q, x⟩) =
      ∑ x', R v q g x' x • bM v ⟨q, x'⟩)
    (O : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) :
    (O ∈ finiteBlockOperators (matterBasis d Λ bM) ∧
        ∀ k : V → G, Commute ((matterSystem C Λ m).gauge k : Module.End ℂ _) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : (∀ v, Q v) × (E → ι)) (T : ∀ v,
            Matrix (MatterVertexIdx d XM Λ s v) (MatterVertexIdx d XM Λ s' v) ℂ),
          (∀ v, T v ∈ intertwiningMatrices (matterVertexRep D Λ R s v)
            (matterVertexRep D Λ R s' v)) ∧
              O' = sectorSpinNetwork (matterBasis d Λ bM) s s' T} :=
  commute_gauge_iff_mem_span_sectorSpinNetwork _ (gauge_matterBasis Λ C hR) O

/-! ### Finite-dimensional matter -/

section FiniteDimensional

variable {κ : V → Type*} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
  (bκ : ∀ v, Module.Basis (κ v) ℂ (MM v))

/-- The matrices of the gauge transformations of the matter in a finite basis. -/
def chargeMatrix (m : ∀ v, Matter Dj (Module.End ℂ (MM v))) (v : V) :
    G →* Matrix (κ v) (κ v) ℂ :=
  (LinearMap.toMatrixAlgEquiv (bκ v) : Module.End ℂ (MM v) →* Matrix (κ v) (κ v) ℂ).comp
    ((Units.coeHom _).comp (m v).charge)

/-- A finite basis of the matter as one multiplet. -/
def oneMultiplet (v : V) : Module.Basis (Σ _ : Unit, κ v) ℂ (MM v) :=
  (bκ v).reindex (Equiv.uniqueSigma fun _ : Unit ↦ κ v).symm

omit [DecidableEq V] [Fintype V] in
theorem charge_oneMultiplet (v : V) (g : G) (q : Unit) (x : κ v) :
    ((m v).charge g : Module.End ℂ (MM v)) (oneMultiplet bκ v ⟨q, x⟩) =
      ∑ x', chargeMatrix bκ m v g x' x • oneMultiplet bκ v ⟨q, x'⟩ := by
  have h : ∀ y, oneMultiplet bκ v ⟨q, y⟩ = bκ v y := fun y ↦ by
    rw [oneMultiplet, Module.Basis.reindex_apply]
    rfl
  simp only [h]
  rw [← (bκ v).sum_repr (((m v).charge g : Module.End ℂ (MM v)) (bκ v x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [chargeMatrix, LinearMap.toMatrixAlgEquiv_apply]

/-- **The gauge-invariant operators of a theory with finite-dimensional matter**, such as fermions
with finitely many modes at every vertex, in any basis of the matter: the operators with finitely
many nonzero blocks that commute with every gauge transformation are the finite combinations of
operator spin networks. The group, its representations and the gauge action on the matter are
arbitrary. The Jordan–Wigner strings of fermions change the fields and not the gauge
transformations, so the statement holds for them as it stands. -/
theorem commute_finiteMatterGauge_iff_mem_span_sectorSpinNetwork
    (O : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) :
    (O ∈ finiteBlockOperators (matterBasis d Λ (oneMultiplet bκ)) ∧
        ∀ k : V → G, Commute ((matterSystem C Λ m).gauge k : Module.End ℂ _) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : (V → Unit) × (E → ι)) (T : ∀ v,
            Matrix (MatterVertexIdx d (fun v _ ↦ κ v) Λ s v)
              (MatterVertexIdx d (fun v _ ↦ κ v) Λ s' v) ℂ),
          (∀ v, T v ∈ intertwiningMatrices
            (matterVertexRep D Λ (fun v _ ↦ chargeMatrix bκ m v) s v)
            (matterVertexRep D Λ (fun v _ ↦ chargeMatrix bκ m v) s' v)) ∧
              O' = sectorSpinNetwork (matterBasis d Λ (oneMultiplet bκ)) s s' T} :=
  commute_matterGauge_iff_mem_span_sectorSpinNetwork Λ C
    (fun v g q x ↦ charge_oneMultiplet bκ v g q x) O

end FiniteDimensional

end RepBasis

end LGT
