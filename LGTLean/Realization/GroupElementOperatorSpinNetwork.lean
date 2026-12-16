/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeSum
import LGTLean.Realization.GroupElementIntertwinerBasis
import LGTLean.Realization.GroupElementInvariantOperators

/-!
# Operator spin networks of a finite gauge group

Let `G` be a finite group with a complete family `D_J` of unitary irreducible representations,
and consider the pure gauge theory on a finite lattice `Λ` with links in the group-element basis.
An operator is a matrix `O = Σ O(g, g') |g⟩⟨g'|` on the configurations of the links, and it is
gauge invariant when `O(k · g, k · g') = O(g, g')` for every gauge transformation `k`
(`LGT.GroupElement.invariantOperators`), equivalently when it commutes with every `Θ_k`
(`LGT.GroupElement.mem_invariantOperators_iff_mulVec`).

**Operators as states of the ket and the reversed bra.** The conjugation `Θ_k O Θ_k⁻¹` moves
both configurations; on the bra the transformation `g' ↦ k_{s(e)} g' k_{t(e)}⁻¹` is, for
`g'⁻¹`, the transformation of the reversed link. Hence `O` is gauge invariant exactly when the
wave function `x ↦ O(g, g')` with `x = (g, g'⁻¹)` is gauge invariant on the lattice
`Λ.sum Λ.reverse`, which has a ket copy of every link and a reversed bra copy
(`LGT.GroupElement.operatorEquiv`, `LGT.GroupElement.operatorEquiv_mem_invariants_iff`). Its
Hilbert–Schmidt inner product `tr(O† O')` is the inner product of these wave functions
(`LGT.GroupElement.trace_conjTranspose_mul_eq_star_dotProduct`). The spin-network theory of
`LGTLean/Realization/GroupElementSpinNetwork.lean` on `Λ.sum Λ.reverse` then applies.

**The representation basis on both sides.** A labelling of `Λ.sum Λ.reverse` is a pair `(j, j')`
of labellings of the ket and the bra, and the representation state of `Λ.sum Λ.reverse` of
indices `b` is the ket-bra `|j, a⟩⟨j', a'|`, the indices `(m, n)` of the reversed copy of a link
being the indices `(n, m)` of the bra (`LGT.GroupElement.ketBraIdxEquiv`,
`LGT.GroupElement.fourierProd_ketBra`, from `D(h⁻¹)_{mn} = conj D(h)_{nm}`). The coefficients of
the wave function of `O` are the matrix elements `⟨j, a| O |j', a'⟩`, the block `M_{j j'}` of `O`
(`LGT.GroupElement.repBlock`). The sector action of `Λ.sum Λ.reverse` for `(j, j')` is
`S_j(k) ⊗ S_{j'}^∨(k)`, with `S = LGT.GroupElement.sectorGauge` and `^∨` the contragredient
(`LGT.GroupElement.sectorGauge_sum_reverse`): the conjugation acts on the ket labels by the sector
action of `j` and on the bra labels by the dual of that of `j'`. Vertex by vertex, the
representation at `v` is `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e} ⊗ ⊗_{e out} D_{j'_e} ⊗
⊗_{e in} D^∨_{j'_e}`, the vertex representation of `j` times the contragredient of that of `j'`.
Hence `O` is gauge invariant exactly when

* every block intertwines the sector actions, `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)`
  (`LGT.GroupElement.mem_invariantOperators_iff_repBlock`);
* equivalently, every block, as a tensor with its indices regrouped by vertices, is invariant
  under the product over the vertices of the doubled vertex representations
  (`LGT.GroupElement.mem_invariantOperators_iff_vertexRep`).

**Operator spin networks.** For a pair of labellings `(j, j')` and intertwiners `T_v` of the
doubled vertex representations, the operator spin network
`Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|` (`LGT.GroupElement.operatorSpinNetwork`,
`LGT.GroupElement.operatorSpinNetwork_eq_sum`) is gauge invariant; these operators span the
gauge-invariant operators (`LGT.GroupElement.invariantOperators_eq_span_operatorSpinNetwork`),
which therefore have dimension `Σ_{j, j'} Π_v dim Inv_v(j, j')`
(`LGT.GroupElement.finrank_invariantOperators`), and with orthonormal intertwiners they form a
Hilbert–Schmidt orthonormal basis
(`LGT.GroupElement.exists_basis_invariantOperators_operatorSpinNetwork`).

**Comparison with the count of orbits.** The space of gauge-invariant operators is the commutant
of the gauge transformations of `LGT.GroupElement.pureMatrixSystem`
(`LGT.GroupElement.finrank_centralizer_pureGauge_eq`), whose dimension was computed as the
number of gauge orbits of pairs of configurations and by Burnside's lemma in
`LGTLean/Realization/GroupElementInvariantOperators.lean`. Thus
`Σ_{j, j'} Π_v dim Inv_v(j, j')` is the number of orbits on pairs
(`LGT.GroupElement.sum_prod_finrank_intertwiners_eq_card_quotient`), and times `|G|^{|V|}` it is
`Σ_k |Fix(k)|²` (`LGT.GroupElement.sum_prod_finrank_intertwiners_mul`).

## Sources

The gauge-invariant operators of a finite group are those of
`LGTLean/Realization/GroupElementInvariantOperators.lean` (arXiv:1503.02312v2, file
`progrep.tex`, lines 807–812; the twirl of arXiv:1407.1025v2, lines 119–123). The operator form of
spin networks is not stated in the local sources: Haegeman et al., arXiv:1407.1025v2, line 171,
relate the tensor-network form of the projector onto the gauge-invariant subspace to spin
networks. The representation basis and the gauge transformation are those of Zohar and Burrello,
arXiv:1409.3085v2, `Fourier` (lines 93–101) and `gaugetr` (lines 356–370).

**Scope restriction (finite groups):** spin networks are defined for compact groups, with a sum
over infinitely many labellings; this file treats finite groups, as `LGT.FiniteFourier`.
Recorded in `docs/paper-gaps/zb14_finite_fourier_scope.tex`.

## Main definitions

* `LGT.GroupElement.invariantOperators` — the gauge-invariant operators.
* `LGT.GroupElement.ketBraConfigEquiv`, `LGT.GroupElement.operatorEquiv` — operators as wave
  functions of the ket and the reversed bra.
* `LGT.GroupElement.ketBraIdxEquiv` — the indices of the ket and of the reversed bra.
* `LGT.GroupElement.repBlock` — the block `⟨j, a| O |j', a'⟩` of an operator in the representation
  basis.
* `LGT.GroupElement.operatorSpinNetwork` — the operator spin network of a pair of labellings and
  intertwiners of the doubled vertex representations.
-/

open Matrix Module
open scoped Kronecker

noncomputable section

namespace LGT

namespace GroupElement

open FiniteFourier

/-! ### Operators as wave functions of the ket and the reversed bra -/

section Operators

variable {G : Type*} [Group G] {V E : Type*} (Λ : Lattice V E)

variable (G E) in
/-- **The configurations of the ket and the bra**: a configuration `x` of the links of
`Λ.sum Λ.reverse` is the pair `(g, g')` with `g_e = x(e)` on the ket copy of every link and
`g'_e = x(ē)⁻¹` on its reversed bra copy `ē`. -/
def ketBraConfigEquiv : (E ⊕ E → G) ≃ (E → G) × (E → G) where
  toFun x := (fun e ↦ x (.inl e), fun e ↦ (x (.inr e))⁻¹)
  invFun p := Sum.elim p.1 fun e ↦ (p.2 e)⁻¹
  left_inv x := by
    funext y
    cases y <;> simp
  right_inv p := by
    ext e <;> simp

/-- **A gauge transformation of the ket and the reversed bra** acts on both configurations by
`LGT.GroupElement.gaugeAct`: reversing the bra copy of a link turns
`g' ↦ k_{s(e)} g' k_{t(e)}⁻¹` into `g'⁻¹ ↦ k_{t(e)} g'⁻¹ k_{s(e)}⁻¹`. -/
theorem ketBraConfigEquiv_gaugeAct (k : V → G) (x : E ⊕ E → G) :
    ketBraConfigEquiv G E (gaugeAct (Λ := Λ.sum Λ.reverse) k x) =
      (gaugeAct (Λ := Λ) k (ketBraConfigEquiv G E x).1,
        gaugeAct (Λ := Λ) k (ketBraConfigEquiv G E x).2) := by
  ext e <;> simp [ketBraConfigEquiv, gaugeAct, Lattice.sum, Lattice.reverse, mul_assoc]

/-- **An operator as a wave function of the ket and the reversed bra**: the matrix
`O = Σ O(g, g') |g⟩⟨g'|` is the function `x ↦ O(g, g')` of the configurations
`x ↔ (g, g')` of `Λ.sum Λ.reverse` (`LGT.GroupElement.ketBraConfigEquiv`). -/
def operatorEquiv : Matrix (E → G) (E → G) ℂ ≃ₗ[ℂ] ((E ⊕ E → G) → ℂ) where
  toFun O x := O (ketBraConfigEquiv G E x).1 (ketBraConfigEquiv G E x).2
  invFun F g g' := F ((ketBraConfigEquiv G E).symm (g, g'))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv O := by
    ext g g'
    simp
  right_inv F := by
    funext x
    simp

theorem operatorEquiv_apply (O : Matrix (E → G) (E → G) ℂ) (x : E ⊕ E → G) :
    operatorEquiv O x = O (ketBraConfigEquiv G E x).1 (ketBraConfigEquiv G E x).2 :=
  rfl

theorem operatorEquiv_symm_apply (F : (E ⊕ E → G) → ℂ) (g g' : E → G) :
    (operatorEquiv (G := G) (E := E)).symm F g g' = F ((ketBraConfigEquiv G E).symm (g, g')) :=
  rfl

/-- **The gauge-invariant operators**: the matrices on the group-element states of the links
whose entries are invariant under the simultaneous gauge action on both configurations,
`O(k · g, k · g') = O(g, g')`, that is, the operators commuting with every gauge transformation
(`LGT.GroupElement.mem_invariantOperators_iff_mulVec`). -/
def invariantOperators : Submodule ℂ (Matrix (E → G) (E → G) ℂ) where
  carrier := {O | ∀ (k : V → G) (g g' : E → G),
    O (gaugeAct (Λ := Λ) k g) (gaugeAct (Λ := Λ) k g') = O g g'}
  add_mem' hO hO' k g g' := by simp [hO k g g', hO' k g g']
  zero_mem' _ _ _ := rfl
  smul_mem' c O hO k g g' := by simp [hO k g g']

theorem mem_invariantOperators_iff (O : Matrix (E → G) (E → G) ℂ) :
    O ∈ invariantOperators Λ ↔ ∀ (k : V → G) (g g' : E → G),
      O (gaugeAct (Λ := Λ) k g) (gaugeAct (Λ := Λ) k g') = O g g' :=
  Iff.rfl

/-- **Gauge-invariant operators commute with the gauge transformations**: `O` is gauge invariant
exactly when `O Θ_k f = Θ_k O f` for every gauge transformation `k` and wave function `f`. -/
theorem mem_invariantOperators_iff_mulVec [Fintype E] [DecidableEq E] [Fintype G]
    (O : Matrix (E → G) (E → G) ℂ) :
    O ∈ invariantOperators Λ ↔
      ∀ (k : V → G) (f : (E → G) → ℂ), O *ᵥ gaugeRep Λ k f = gaugeRep Λ k (O *ᵥ f) := by
  classical
  have hsingle : ∀ (k : V → G) (h : E → G),
      gaugeRep Λ k (Pi.single h 1) = Pi.single (gaugeAct (Λ := Λ) k h) 1 := fun k h ↦ by
    funext g
    rw [gaugeRep_apply]
    by_cases hg : g = gaugeAct (Λ := Λ) k h
    · subst hg
      simp [gaugeAct_gaugeAct, gaugeAct_one]
    · have : gaugeAct (Λ := Λ) k⁻¹ g ≠ h := fun h' ↦ hg (by
        rw [← h', gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one])
      simp [this, hg]
  constructor
  · intro hO k f
    funext g
    let σ : (E → G) ≃ (E → G) :=
      ⟨gaugeAct (Λ := Λ) k, gaugeAct (Λ := Λ) k⁻¹,
        fun h ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one],
        fun h ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]⟩
    simp only [mulVec, dotProduct, gaugeRep_apply]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have := hO k (gaugeAct (Λ := Λ) k⁻¹ g) h
    simp only [σ, Equiv.coe_fn_mk, gaugeAct_gaugeAct, mul_inv_cancel, inv_mul_cancel,
      gaugeAct_one] at this ⊢
    rw [this]
  · intro hO k g g'
    have h := congrFun (hO k (Pi.single g' 1)) (gaugeAct (Λ := Λ) k g)
    rw [hsingle, mulVec_single_one, gaugeRep_apply, gaugeAct_gaugeAct, inv_mul_cancel,
      gaugeAct_one, mulVec_single_one] at h
    exact h

/-- **An operator is gauge invariant exactly when its wave function of the ket and the reversed
bra is gauge invariant** for the lattice `Λ.sum Λ.reverse`. -/
theorem operatorEquiv_mem_invariants_iff (O : Matrix (E → G) (E → G) ℂ) :
    operatorEquiv O ∈ (gaugeRep (Λ.sum Λ.reverse)).invariants ↔ O ∈ invariantOperators Λ := by
  rw [mem_invariants_gaugeRep_iff, mem_invariantOperators_iff]
  constructor
  · intro h k g g'
    have := h k ((ketBraConfigEquiv G E).symm (g, g'))
    rwa [operatorEquiv_apply, operatorEquiv_apply, ketBraConfigEquiv_gaugeAct,
      Equiv.apply_symm_apply] at this
  · intro h k x
    rw [operatorEquiv_apply, operatorEquiv_apply, ketBraConfigEquiv_gaugeAct]
    exact h k _ _

/-- **The gauge-invariant operators are the gauge-invariant wave functions of the ket and the
reversed bra.** -/
def invariantOperatorsEquiv :
    invariantOperators (G := G) Λ ≃ₗ[ℂ] (gaugeRep (G := G) (Λ.sum Λ.reverse)).invariants :=
  LinearEquiv.ofSubmodules operatorEquiv _ _ (by
    ext F
    rw [Submodule.mem_map_equiv, ← operatorEquiv_mem_invariants_iff, LinearEquiv.apply_symm_apply])

end Operators

/-! ### The representation basis on both sides -/

section Fourier

variable {G : Type*} [Group G] [Fintype G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {V E : Type*} [Fintype E] [DecidableEq E] (Λ : Lattice V E)

variable (d) in
/-- **The indices of the ket and the bra**: a pair of indices `b_x` of `D_{J_x}` on every link `x`
of `Λ.sum Λ.reverse`, for the labelling `J = (j, j')`, is the index `a_e = b_e` of the ket
representation state `|j, a⟩` and the index `a'_e = (n, m)` of the bra `⟨j', a'|` when
`b_ē = (m, n)` on the reversed copy `ē` of `e`: reversing the link exchanges its row and column
indices. -/
def ketBraIdxEquiv (j j' : E → ι) :
    (∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) ≃
      (∀ e, d (j e) × d (j e)) × (∀ e, d (j' e) × d (j' e)) where
  toFun b := (fun e ↦ b (.inl e), fun e ↦ (b (.inr e)).swap)
  invFun p
    | .inl e => p.1 e
    | .inr e => (p.2 e).swap
  left_inv b := by
    funext x
    cases x <;> rfl
  right_inv p := rfl

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ}

omit [DecidableEq E] in
/-- **A representation state of the ket and the reversed bra is a ket-bra of representation
states**: `⟨(g, g') | (j, j'), b⟩ = ⟨g | j, a⟩ conj⟨g' | j', a'⟩` with `(a, a')` the ket and bra
indices of `b`, by `D(h⁻¹)_{mn} = conj D(h)_{nm}` for unitary `D`. -/
theorem fourierProd_ketBra (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (j j' : E → ι)
    (b : ∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) (g g' : E → G) :
    fourierProd D (Sum.elim j j') b ((ketBraConfigEquiv G E).symm (g, g')) =
      fourierProd D j (ketBraIdxEquiv d j j' b).1 g *
        star (fourierProd D j' (ketBraIdxEquiv d j j' b).2 g') := by
  simp only [fourierProd_apply, Fintype.prod_sum_type, star_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have key : ∀ (J : ι) (h : G) (m n : d J), D J h⁻¹ m n = star (D J h n m) := fun J h m n ↦ by
    rw [map_inv_eq_conjTranspose hU]
    rfl
  simp only [ketBraConfigEquiv, ketBraIdxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Sum.elim_inr, star_mul', star_coeff]
  congr 1
  exact key (j' e) (g' e) _ _

/-- **The coefficient of the wave function of an operator is its matrix element** between
representation states: `⟨(j, j'), b | operatorEquiv O⟩ = ⟨j, a| O |j', a'⟩`. -/
theorem star_fourierProd_dotProduct_operatorEquiv (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (j j' : E → ι) (b : ∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x))
    (O : Matrix (E → G) (E → G) ℂ) :
    star (fourierProd D (Sum.elim j j') b) ⬝ᵥ operatorEquiv O =
      star (fourierProd D j (ketBraIdxEquiv d j j' b).1) ⬝ᵥ
        (O *ᵥ fourierProd D j' (ketBraIdxEquiv d j j' b).2) := by
  rw [dotProduct, ← (ketBraConfigEquiv G E).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Pi.star_apply, fourierProd_ketBra hU, operatorEquiv_apply, Equiv.apply_symm_apply,
    dotProduct, mulVec, Finset.mul_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
  ring

variable (D) in
/-- **The block `(j, j')` of an operator in the representation basis**: the matrix
`⟨j, a| O |j', a'⟩` between the representation states of the labellings `j` of the ket and `j'` of
the bra. -/
def repBlock (O : Matrix (E → G) (E → G) ℂ) (j j' : E → ι) :
    Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ :=
  Matrix.of fun a a' ↦ star (fourierProd D j a) ⬝ᵥ (O *ᵥ fourierProd D j' a')

omit [Fintype G] in
variable (D) in
/-- **The vertex action on the ket and the reversed bra is the sector action on the ket times the
contragredient of the sector action on the bra**: for the labelling `(j, j')` of
`Λ.sum Λ.reverse`, `sectorGauge` is `S_j(k) ⊗ S_{j'}^∨(k)` with `S = sectorGauge` of `Λ`, read
through the ket and bra indices (`LGT.GroupElement.ketBraIdxEquiv`). Accordingly, at every vertex
the representation `LGT.GroupElement.vertexRep` of `Λ.sum Λ.reverse` is
`⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e} ⊗ ⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}`, the vertex
representation of `j` times the contragredient of that of `j'`. -/
theorem sectorGauge_sum_reverse (j j' : E → ι) (k : V → G) :
    sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j') k =
      (sectorGauge D Λ j k ⊗ₖ dualHom (sectorGauge D Λ j') k).submatrix (ketBraIdxEquiv d j j')
        (ketBraIdxEquiv d j j') := by
  ext b b'
  simp only [sectorGauge_apply, piKronecker_apply, kroneckerMap_apply, submatrix_apply,
    dualHom_apply, transpose_apply, Fintype.prod_sum_type, Pi.inv_apply]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [inv_inv]
  exact mul_comm (G := ℂ) _ _

omit [Fintype G] [DecidableEq E] in
/-- **The action of `S ⊗ R^∨` on a matrix written as a vector**:
`(S ⊗ R^∨(h)) vec(M) = vec(S M R(h⁻¹))`, the contragredient acting on the column index. -/
theorem kronecker_dualHom_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m m ℂ) (R : G →* Matrix n n ℂ) (h : G) (M : Matrix m n ℂ) :
    (S ⊗ₖ dualHom R h) *ᵥ (fun p : m × n ↦ M p.1 p.2) =
      fun p ↦ (S * M * R h⁻¹) p.1 p.2 := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, dualHom_apply,
    transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **The wave function of an operator in the representation basis**: its coefficient at the
state `|(j, j'), b⟩` of `Λ.sum Λ.reverse` is the matrix element `⟨j, a| O |j', a'⟩`. -/
theorem operatorEquiv_eq_linkFourier (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (O : Matrix (E → G) (E → G) ℂ) :
    operatorEquiv O =
      linkFourier D fun J b ↦ star (fourierProd D J b) ⬝ᵥ operatorEquiv (G := G) (E := E) O := by
  obtain ⟨y, hy⟩ := (linkFourierEquiv (E := E ⊕ E) hU hD).surjective (operatorEquiv O)
  rw [← hy, linkFourierEquiv_apply]
  congr 1
  funext J b
  rw [star_fourierProd_dotProduct_linkFourier hU hD.2]

omit [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] in
/-- A statement about all labellings of the ket and the reversed bra is a statement about all
pairs of labellings `(j, j')`. -/
theorem forall_sum_elim_iff {P : (E ⊕ E → ι) → Prop} :
    (∀ J, P J) ↔ ∀ j j' : E → ι, P (Sum.elim j j') := by
  refine ⟨fun h j j' ↦ h _, fun h J ↦ ?_⟩
  have := h (J ∘ Sum.inl) (J ∘ Sum.inr)
  rwa [Sum.elim_comp_inl_inr] at this

omit [Fintype ι] [DecidableEq ι] in
/-- **Gauge invariance of an operator in the representation basis, sector by sector**: `O` is
gauge invariant exactly when, for every pair of labellings `(j, j')`, its block
`⟨j, a| O |j', a'⟩`, as a tensor of the ket and the reversed bra, is invariant under the sector
action of `Λ.sum Λ.reverse`, which is `S_j ⊗ S_{j'}^∨`
(`LGT.GroupElement.sectorGauge_sum_reverse`). -/
theorem mem_invariantOperators_iff_sectorGauge [Finite ι]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (O : Matrix (E → G) (E → G) ℂ) :
    O ∈ invariantOperators Λ ↔ ∀ j j' : E → ι,
      (fun b ↦ repBlock D O j j' (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2) ∈
        (mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j'))).invariants := by
  have := Fintype.ofFinite ι
  have key : ∀ j j' : E → ι, (fun b ↦ star (fourierProd D (Sum.elim j j') b) ⬝ᵥ operatorEquiv O) =
      fun b ↦ repBlock D O j j' (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2 :=
    fun j j' ↦ funext fun b ↦ star_fourierProd_dotProduct_operatorEquiv hU j j' b O
  rw [← operatorEquiv_mem_invariants_iff, operatorEquiv_eq_linkFourier hU hD,
    linkFourier_mem_invariants_iff _ hU hD.2, forall_sum_elim_iff]
  exact forall₂_congr fun j j' ↦ by rw [key]

omit [Fintype ι] [DecidableEq ι] in
/-- **Gauge-invariant operators intertwine the sector actions**: `O` is gauge invariant exactly
when every block `M_{j j'} = (⟨j, a| O |j', a'⟩)` of `O` in the representation basis satisfies
`S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` for every gauge transformation `k`, with
`S = LGT.GroupElement.sectorGauge`: the conjugation `Θ_k O Θ_k⁻¹` acts on the ket labels by
`S_j(k)` and on the bra labels by the contragredient of `S_{j'}(k)`. -/
theorem mem_invariantOperators_iff_repBlock [Finite ι]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (O : Matrix (E → G) (E → G) ℂ) :
    O ∈ invariantOperators Λ ↔ ∀ (j j' : E → ι) (k : V → G),
      sectorGauge D Λ j k * repBlock D O j j' = repBlock D O j j' * sectorGauge D Λ j' k := by
  rw [mem_invariantOperators_iff_sectorGauge Λ hU hD]
  refine forall₂_congr fun j j' ↦ ?_
  set M := repBlock D O j j'
  have hvec : ∀ k : V → G, mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j')) k
        (fun b ↦ M (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2) =
      (fun p ↦ (sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹) p.1 p.2) ∘
        ketBraIdxEquiv d j j' := fun k ↦ by
    rw [mulVecRepresentation_apply, sectorGauge_sum_reverse, submatrix_mulVec_equiv,
      ← kronecker_dualHom_mulVec]
    congr 2
  have hM : ∀ k : V → G, sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹ = M ↔
      sectorGauge D Λ j k * M = M * sectorGauge D Λ j' k := fun k ↦ by
    constructor
    · intro h
      calc sectorGauge D Λ j k * M
          = sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹ * sectorGauge D Λ j' k := by
            rw [Matrix.mul_assoc (sectorGauge D Λ j k * M), ← map_mul, inv_mul_cancel, map_one,
              Matrix.mul_one]
        _ = M * sectorGauge D Λ j' k := by rw [h]
    · intro h
      rw [h, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  simp only [Representation.mem_invariants, hvec]
  refine forall_congr' fun k ↦ ?_
  rw [← hM]
  change _ ∘ _ = (fun p ↦ M p.1 p.2) ∘ ketBraIdxEquiv d j j' ↔ _
  rw [(ketBraIdxEquiv d j j').surjective.injective_comp_right.eq_iff]
  constructor
  · intro h
    ext a a'
    exact congrFun h (a, a')
  · intro h
    rw [h]

variable [DecidableEq V] [Fintype V]

omit [Fintype ι] [DecidableEq ι] in
/-- **Gauge invariance of an operator in the representation basis, vertex by vertex**: `O` is
gauge invariant exactly when, for every pair of labellings `(j, j')`, its block
`⟨j, a| O |j', a'⟩`, with the indices of the ket and the reversed bra regrouped by vertices
(`LGT.GroupElement.vertexEquiv` of `Λ.sum Λ.reverse`), is invariant under the product over the
vertices of the doubled vertex representations `LGT.GroupElement.vertexRep` of `Λ.sum Λ.reverse`
for the labelling `(j, j')`, the representation `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` of the
ket times its analogue `⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` for the bra. -/
theorem mem_invariantOperators_iff_vertexRep [Finite ι]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (O : Matrix (E → G) (E → G) ℂ) :
    O ∈ invariantOperators Λ ↔ ∀ j j' : E → ι,
      (fun c ↦ repBlock D O j j'
          (ketBraIdxEquiv d j j' ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)).1
          (ketBraIdxEquiv d j j' ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)).2) ∈
        (mulVecRepresentation
          (piKroneckerHom fun v ↦ vertexRep (Λ.sum Λ.reverse) D (Sum.elim j j') v)).invariants := by
  rw [mem_invariantOperators_iff_sectorGauge Λ hU hD]
  refine forall₂_congr fun j j' ↦ ?_
  rw [invariants_sectorGauge_eq_map, Submodule.mem_map_equiv]
  rfl

/-! ### Operator spin networks -/

variable (D) in
/-- **The operator spin network** of a pair of labellings `(j, j')` of the links and a family `T`
of tensors at the vertices of `Λ.sum Λ.reverse`: the operator whose wave function of the ket
and the reversed bra is the spin-network state `Ψ_{(j, j'), T}`. In the representation basis it
is `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|` (`LGT.GroupElement.operatorSpinNetwork_eq_sum`). -/
def operatorSpinNetwork (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) :
    Matrix (E → G) (E → G) ℂ :=
  operatorEquiv.symm (spinNetwork (Λ.sum Λ.reverse) D (Sum.elim j j') T)

omit [DecidableEq V] in
/-- **An operator spin network in the representation basis**: the operator
`Σ_{a, a'} (Π_v T_v(c_v)) |j, a⟩⟨j', a'|`, the tensor at `v` evaluated on the indices `c_v` of
the ket and the bra at `v`, the indices of the link ends of the ket and of the reversed bra at
`v` (`LGT.GroupElement.vertexEquiv`, `LGT.GroupElement.ketBraIdxEquiv`). -/
theorem operatorSpinNetwork_eq_sum (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) :
    operatorSpinNetwork Λ D j j' T =
      ∑ a, ∑ a', (∏ v, T v (vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')
          ((ketBraIdxEquiv d j j').symm (a, a')) v)) •
        vecMulVec (fourierProd D j a) (star (fourierProd D j' a')) := by
  ext g g'
  rw [operatorSpinNetwork, operatorEquiv_symm_apply, spinNetwork, linkFourier_apply,
    Finset.sum_apply, Finset.sum_eq_single (Sum.elim j j')]
  · simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      fourierProd_ketBra hU]
    rw [← (ketBraIdxEquiv d j j').symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Pi.star_apply]
  · intro J _ hJ
    simp [Pi.single_eq_of_ne hJ]
  · simp

/-- **Operator spin networks are gauge invariant**, for intertwiners of the doubled vertex
representations at every vertex. -/
theorem operatorSpinNetwork_mem_invariantOperators (j j' : E → ι)
    {T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) :
    operatorSpinNetwork Λ D j j' T ∈ invariantOperators Λ := by
  rw [← operatorEquiv_mem_invariants_iff, operatorSpinNetwork, LinearEquiv.apply_symm_apply]
  exact spinNetwork_mem_invariants _ D _ hT

/-- **Operator spin networks span the gauge-invariant operators**: every gauge-invariant operator
is a combination of operator spin networks of pairs of labellings `(j, j')` with intertwiners of
the doubled vertex representations at every vertex. -/
theorem invariantOperators_eq_span_operatorSpinNetwork
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (hD : Function.Bijective (groupAlgebraMap D)) :
    invariantOperators (G := G) Λ =
      Submodule.span ℂ {O | ∃ (j j' : E → ι)
        (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ),
        (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) ∧
          O = operatorSpinNetwork Λ D j j' T} := by
  refine le_antisymm (fun O hO ↦ ?_) (Submodule.span_le.mpr ?_)
  · have h := (operatorEquiv_mem_invariants_iff Λ O).mpr hO
    rw [invariants_gaugeRep_eq_span_spinNetwork _ hU hD] at h
    have h' := Submodule.apply_mem_span_image_of_mem_span
      (operatorEquiv (G := G) (E := E)).symm.toLinearMap h
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨J, T, hT, rfl⟩, rfl⟩
    obtain ⟨⟨j, j'⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow E E ι).symm.surjective J
    exact ⟨j, j', T, hT, rfl⟩
  · rintro _ ⟨j, j', T, hT, rfl⟩
    exact operatorSpinNetwork_mem_invariantOperators Λ j j' hT

omit [DecidableEq ι] in
/-- **The dimension of the space of gauge-invariant operators**:
`Σ_{j, j'} Π_v dim Inv_v(j, j')`, the sum over the pairs of labellings of the ket and the bra of
the products over the vertices of the numbers of independent intertwiners of the doubled vertex
representations. -/
theorem finrank_invariantOperators (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    finrank ℂ (invariantOperators (G := G) Λ) =
      ∑ j : E → ι, ∑ j' : E → ι,
        ∏ v, finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) := by
  rw [(invariantOperatorsEquiv Λ).finrank_eq, finrank_invariants_gaugeRep _ hU hD,
    ← (Equiv.sumArrowEquivProdArrow E E ι).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] [DecidableEq V] [Fintype V] in
/-- **The Hilbert–Schmidt inner product of operators is the inner product of their wave functions
of the ket and the reversed bra**: `tr(O† O') = ⟨operatorEquiv O | operatorEquiv O'⟩`. -/
theorem trace_conjTranspose_mul_eq_star_dotProduct (O O' : Matrix (E → G) (E → G) ℂ) :
    (Oᴴ * O').trace = star (operatorEquiv O) ⬝ᵥ operatorEquiv O' := by
  rw [dotProduct, ← (ketBraConfigEquiv G E).symm.sum_comp, Fintype.sum_prod_type, trace,
    Finset.sum_comm]
  simp [Matrix.mul_apply, operatorEquiv_apply]

/-- **The gauge-invariant operators have a Hilbert–Schmidt orthonormal basis of operator spin
networks**: for a finite group with a complete family of unitary irreducible representations
there is a basis of the gauge-invariant operators, indexed by the pairs of labellings `(j, j')`
together with a choice of one of `dim Inv_v(j, j')` intertwiners at every vertex, orthonormal
for `⟨O | O'⟩ = tr(O† O')`, whose every vector is an operator spin network with intertwiners of
the doubled vertex representations. -/
theorem exists_basis_invariantOperators_operatorSpinNetwork
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (hD : Function.Bijective (groupAlgebraMap D)) :
    ∃ b : Basis (Σ p : (E → ι) × (E → ι),
        ∀ v, Fin (finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim p.1 p.2) v))) ℂ
        (invariantOperators (G := G) Λ),
      (∀ q q', ((b q : Matrix (E → G) (E → G) ℂ)ᴴ * (b q' : Matrix (E → G) (E → G) ℂ)).trace =
          if q = q' then 1 else 0) ∧
        ∀ q : Σ p : (E → ι) × (E → ι),
            ∀ v, Fin (finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim p.1 p.2) v)),
          ∃ T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim q.1.1 q.1.2) v → ℂ,
            (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim q.1.1 q.1.2) v) ∧
              (b q : Matrix (E → G) (E → G) ℂ) = operatorSpinNetwork Λ D q.1.1 q.1.2 T := by
  let σ : (Σ p : (E → ι) × (E → ι),
        ∀ v, Fin (finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim p.1 p.2) v))) ≃
      Σ J : E ⊕ E → ι, ∀ v, Fin (finrank ℂ (intertwiners (Λ.sum Λ.reverse) D J v)) :=
    Equiv.sigmaCongrLeft (β := fun J : E ⊕ E → ι ↦
      ∀ v, Fin (finrank ℂ (intertwiners (Λ.sum Λ.reverse) D J v)))
      (Equiv.sumArrowEquivProdArrow E E ι).symm
  have hb : ∀ q, ((((orthonormalSpinNetworkBasis (Λ.sum Λ.reverse) hU hD).map
      (invariantOperatorsEquiv Λ).symm).reindex σ.symm q : invariantOperators (G := G) Λ) :
        Matrix (E → G) (E → G) ℂ) =
      operatorEquiv.symm (orthonormalSpinNetworkBasis (Λ.sum Λ.reverse) hU hD (σ q) :
        (E ⊕ E → G) → ℂ) := fun q ↦ by
    rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
    rfl
  refine ⟨((orthonormalSpinNetworkBasis (Λ.sum Λ.reverse) hU hD).map
    (invariantOperatorsEquiv Λ).symm).reindex σ.symm, fun q q' ↦ ?_, fun q ↦ ?_⟩
  · rw [hb, hb, trace_conjTranspose_mul_eq_star_dotProduct, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, star_orthonormalSpinNetworkBasis_dotProduct]
    exact if_congr σ.injective.eq_iff rfl rfl
  · refine ⟨fun v ↦ intertwinerBasis (Λ.sum Λ.reverse) D _ v (q.2 v),
      fun v ↦ (intertwinerBasis (Λ.sum Λ.reverse) D _ v (q.2 v)).2, ?_⟩
    rw [hb, orthonormalSpinNetworkBasis_apply]
    rfl

end Fourier

/-! ### Comparison with the count of orbits -/

section Count

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n]
  [DecidableEq n] (D₀ : G →* Matrix n n ℂ)

/-- The configurations of the links as the configurations of the pure gauge theory, with the one
state `()` at every vertex. -/
def pureConfigEquiv : (E → G) ≃ (E → G) × (V → Unit) where
  toFun g := (g, fun _ ↦ ())
  invFun q := q.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The gauge-invariant operators are the commutant of the gauge transformations of the pure
gauge theory** (`LGT.GroupElement.pureMatrixSystem`), read through the configurations of the
links. -/
theorem map_centralizer_pureGauge :
    (Subalgebra.centralizer ℂ (Set.range fun k : V → G ↦
        ((pureMatrixSystem (𝕜 := ℂ) D₀ Λ).gauge k).val)).toSubmodule.map
      (reindexLinearEquiv ℂ ℂ (pureConfigEquiv (G := G) (V := V) (E := E)).symm
        (pureConfigEquiv (G := G) (V := V) (E := E)).symm).toLinearMap =
      invariantOperators (G := G) Λ := by
  ext O
  rw [Submodule.mem_map_equiv, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
    Set.forall_mem_range, mem_invariantOperators_iff]
  simp only [symm_reindexLinearEquiv, coe_reindexLinearEquiv, reindex_apply, Equiv.symm_symm]
  refine forall_congr' fun k ↦ ?_
  rw [← SemiconjBy, ← Commute, commute_gauge_iff (trivial_charge_single D₀)]
  constructor
  · intro h g g'
    exact h (pureConfigEquiv g) (pureConfigEquiv g')
  · intro h q q'
    exact h q.1 q'.1

/-- The dimension of the space of gauge-invariant operators is that of the commutant of the gauge
transformations of the pure gauge theory. -/
theorem finrank_centralizer_pureGauge_eq :
    finrank ℂ (Subalgebra.centralizer ℂ (Set.range fun k : V → G ↦
        ((pureMatrixSystem (𝕜 := ℂ) D₀ Λ).gauge k).val)) =
      finrank ℂ (invariantOperators (G := G) Λ) := by
  rw [← Subalgebra.finrank_toSubmodule]
  exact (LinearEquiv.ofSubmodules _ _ _ (map_centralizer_pureGauge Λ D₀)).finrank_eq

variable {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {D : ∀ J, G →* Matrix (d J) (d J) ℂ}

omit [DecidableEq G] in
/-- **The operator spin networks count the gauge orbits of pairs of configurations**:
`Σ_{j, j'} Π_v dim Inv_v(j, j')` is the number of orbits of the gauge group on pairs of
configurations of the links (`LGT.GroupElement.finrank_centralizer_gauge`). -/
theorem sum_prod_finrank_intertwiners_eq_card_quotient
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (hD : Function.Bijective (groupAlgebraMap D)) :
    ∑ j : E → ι, ∑ j' : E → ι,
        ∏ v, finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) =
      Nat.card (Quotient (configPairSetoid G Λ fun _ : V ↦ Unit)) := by
  classical
  rw [← finrank_invariantOperators Λ hU hD,
    ← finrank_centralizer_pureGauge_eq Λ (1 : G →* Matrix Unit Unit ℂ)]
  exact finrank_centralizer_gauge (trivial_charge_single _)

omit [DecidableEq G] in
/-- **Burnside's count of the operator spin networks**:
`(Σ_{j, j'} Π_v dim Inv_v(j, j')) |G|^{|V|} = Σ_k |Fix(k)|²`, with `Fix(k)` the link
configurations fixed by the gauge transformation `k`
(`LGT.GroupElement.finrank_centralizer_pureGauge_mul`). -/
theorem sum_prod_finrank_intertwiners_mul (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    (∑ j : E → ι, ∑ j' : E → ι,
        ∏ v, finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v)) *
        Fintype.card G ^ Fintype.card V =
      ∑ k : V → G, Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} ^ 2 := by
  classical
  rw [← finrank_invariantOperators Λ hU hD,
    ← finrank_centralizer_pureGauge_eq Λ (1 : G →* Matrix Unit Unit ℂ)]
  exact finrank_centralizer_pureGauge_mul _ Λ

end Count

end GroupElement

end LGT
