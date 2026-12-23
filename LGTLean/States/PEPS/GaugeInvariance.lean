/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.States.PEPS.FinsumMatrix
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic
import TNLean.Network.DependentBond.DependentBondNetwork

/-!
# Gauge-invariant projected entangled pair states

A gauge-invariant projected entangled pair state on a lattice has a tensor `A_v` at every vertex,
with a physical leg for the matter and one virtual leg for every link end at the vertex, and a
tensor `B_e` on every link, with a physical leg for the gauge field and two virtual legs. Its
coefficient on a matter configuration `σ` and a link configuration `τ` is the contraction of the
vertex tensors at `σ` with the matrices `B_e(τ_e)` on the links:
`⟨σ, τ | Ψ⟩ = Σ_β Π_e B_e(τ_e)_{β(e,head), β(e,tail)} Π_v A_v(β|_v, σ_v)`.
The lattice is a directed multigraph, with self-links and parallel links allowed.

The physical and the virtual index sets may be infinite. A group such as `U(1)` or `SU(2)` has
infinitely many irreducible representations, and without a truncation the physical and virtual
spaces of a link contain all of them. The contraction is a finite-support sum, and the
statements hold under the following conditions, which involve one tensor or operator at a time.

* **The matrix `B_e(t)` has finitely many nonzero entries** for every link state `t`. The link
  tensor of the sources has a single nonzero entry for every `t` (`eqBten2`, lines 434–437 of
  arXiv:1511.08426), so this holds for it without truncation. Every coefficient of the state is
  then a finite sum.
* **The operators on the sites and links are row finite.** The gauge transformations of a compact
  group in the representation basis are block diagonal with finite blocks, so this holds for them.
* **The matrices on the virtual legs are row finite or column finite**, on the side on which they
  are summed; again this holds for block-diagonal matrices with finite blocks.

No condition is placed on the vertex tensors. The coefficients form a function on all
configurations, a formal state: infinitely many of them may be nonzero.
`LGTLean/States/PEPS/StateVector.lean` treats the states with finitely many nonzero
coefficients as vectors of the state space of the lattice. For finite index sets every condition
holds, the contraction is that of TNLean (`TNLean.Network.DependentBondNetwork.network`,
`LGT.PEPS.gpeps_eq_network`), and the statements with finite sums are instances of the general
ones.

The state is invariant under every gauge transformation as soon as the tensors satisfy the
local conditions of Zohar and Burrello:

* on a link, a transformation by `g` at the source end of the link (`Θᴸ_g`) moves into a matrix
  on the virtual leg at the source end, and one at the target end (`Θᴿ_g`) into a matrix on the
  virtual leg at the target end;
* at a vertex, the transformation of the matter by `g` moves into the inverse matrices on all
  the virtual legs at the vertex.

The proof is pure bookkeeping: the matrices that the links put on their virtual legs are
cancelled by those that the vertices put on the same legs. It needs no group structure on the
virtual matrices, no unitarity and no injectivity: only that the matrices on the two sides of
each virtual leg are inverse to each other. The core statement `LGT.PEPS.applyProduct_gpeps` is
stated for arbitrary operators on the sites and links, and the gauge statement is its special
case; `LGT.PEPS.applyProduct_gpeps_of_rowFinite` and `LGT.PEPS.rowGaugeOp_gpeps` are the forms for
arbitrary index sets.

Sources: Zohar and Burrello, arXiv:1511.08426, `eqsym1` (lines 306–311), `eqsym2` (lines
403–411) and the verification at lines 414–432, on the square lattice; Blanik, Garre-Rubio,
Molnár, Pérez-García, Zohar and Cirac, arXiv:2410.18947, `eqB` (lines 447–455) and `eq:13`
(lines 482–483), with the remark at lines 484–486 that these are the conditions of Zohar and
Burrello. On an arbitrary lattice the sufficiency is the same computation; the sources state it
for the square lattice.

**Scope restriction (finite sums):** the conditions above are hypotheses that arXiv:1511.08426 does
not state. They hold for the link tensors that the source constructs and for block-diagonal
transformations with finite blocks. Without them a coefficient of the state, or of its image, is an
infinite sum, which needs a topology. See `docs/paper-gaps/zb15_finite_alphabets.tex`.

## Main definitions

* `LGT.PEPS.contraction` — the contraction of vertex tensors with link matrices.
* `LGT.PEPS.gpeps` — the coefficients of the state.
* `LGT.PEPS.applyProduct` — a product of operators on the sites and links, on coefficients.
* `LGT.PEPS.endpointAction` — matrices on the virtual legs at a vertex.
* `LGT.PEPS.rowGaugeOp` — a gauge transformation given by row-finite matrices.
* `LGT.PEPS.gaugeOp` — a gauge transformation on finite index sets.

## Main results

* `LGT.PEPS.contraction_physicalMap`, `LGT.PEPS.contraction_linkMap`,
  `LGT.PEPS.contraction_endpointAction` — operators on the physical legs move into the tensors, and
  matrices on the virtual legs at the vertices move onto the links; for arbitrary index sets.
* `LGT.PEPS.applyProduct_gpeps_of_rowFinite` — sufficiency of the local conditions, for arbitrary
  index sets and arbitrary operators.
* `LGT.PEPS.rowGaugeOp_gpeps` — **gauge invariance** of the state under every gauge
  transformation, for arbitrary index sets.
* `LGT.PEPS.network_physicalMap`, `LGT.PEPS.gpeps_edgeMap`, `LGT.PEPS.network_endpointAction`
  — the same for finite index sets.
* `LGT.PEPS.applyProduct_gpeps_eq` — operators on the sites and links move into the tensors.
* `LGT.PEPS.applyProduct_gpeps` — sufficiency of the local conditions, for finite index sets.
* `LGT.PEPS.gaugeOp_gpeps` — **gauge invariance** of the state, for finite index sets.
-/

open TNLean.Network.DependentBondNetwork Function

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] (Λ : Lattice V E) (D : E → Type*)
  {P : V → Type*} {K : E → Type*}

/-! ### The contraction -/

/-- The product of the entries of the link matrices at a configuration of the virtual legs. The
row of a link matrix is the label of the leg at the target of the link. -/
def bondProd (B : (e : E) → Matrix (D e) (D e) ℂ) (β : EndpointConfig D) : ℂ :=
  ∏ e, B e (β (e, true)) (β (e, false))

/-- The contraction of the vertex tensors `A` with the link matrices `B`: a finite-support sum
over the configurations of the virtual legs, whose alphabets may be infinite. For finite
alphabets it is the contraction of TNLean (`LGT.PEPS.contraction_eq_network`). -/
noncomputable def contraction (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (σ : (v : V) → P v) : ℂ :=
  ∑ᶠ β : EndpointConfig D, bondProd D B β *
    ∏ v, A v (endpointSiteEquiv Λ.src Λ.dst D β v) (σ v)

theorem contraction_eq_network [DecidableEq E] [∀ e, Fintype (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (σ : (v : V) → P v) :
    contraction Λ D A B σ = network Λ.src Λ.dst D A B σ :=
  finsum_eq_sum_of_fintype _

/-- The coefficients `⟨σ, τ | Ψ(A, B)⟩` of a gauge-invariant projected entangled pair state: the
contraction of the vertex tensors at the matter configuration `σ` with the link matrices at the
link configuration `τ`. The rows of `B e (τ e)` are labelled by the virtual leg at the target
of `e`. Source: arXiv:2410.18947, `eq:27` (lines 755–805); arXiv:1511.08426, lines 382–390. -/
noncomputable def gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (σ : (v : V) → P v) (τ : (e : E) → K e) : ℂ :=
  contraction Λ D A (fun e ↦ B e (τ e)) σ

/-- For finite virtual alphabets the coefficients are contractions of TNLean's network. -/
theorem gpeps_eq_network [DecidableEq E] [∀ e, Fintype (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (σ : (v : V) → P v) (τ : (e : E) → K e) :
    gpeps Λ D A B σ τ = network Λ.src Λ.dst D A (fun e ↦ B e (τ e)) σ :=
  contraction_eq_network Λ D A _ σ

/-- The product `(⊗_v U_v) ⊗ (⊗_e W_e)` of operators on the sites and the links, acting on the
coefficients of a state. For row-finite operators the sum is finite, for every function of the
configurations. -/
noncomputable def applyProduct (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ)
    (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) : ((v : V) → P v) → ((e : E) → K e) → ℂ :=
  fun σ τ ↦ ∑ᶠ σ', ∑ᶠ τ', (∏ v, U v (σ v) (σ' v)) * (∏ e, W e (τ e) (τ' e)) * Ψ σ' τ'

theorem applyProduct_apply [DecidableEq V] [DecidableEq E] [∀ v, Fintype (P v)]
    [∀ e, Fintype (K e)] (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    applyProduct U W Ψ σ τ =
      ∑ σ', ∑ τ', (∏ v, U v (σ v) (σ' v)) * (∏ e, W e (τ e) (τ' e)) * Ψ σ' τ' := by
  simp only [applyProduct, finsum_eq_sum_of_fintype]

variable [DecidableEq V]

omit [Fintype V] in
/-- Matrices on the virtual legs at a vertex: `Yh e` on every leg at the target of a link `e`,
acting by its transpose, and `Yt e` on every leg at the source of `e`. -/
def endpointAction (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ) (v : V) :
    Matrix (LocalConfig Λ.src Λ.dst D v) (LocalConfig Λ.src Λ.dst D v) ℂ :=
  fun η η' ↦ ∏ p : IncidentEndpoint Λ.src Λ.dst v,
    if p.val.2 then Yh p.val.1 (η' p) (η p) else Yt p.val.1 (η p) (η' p)

/-! ### Operators and matrices moving through the contraction, for arbitrary index sets -/

omit [Fintype V] [DecidableEq V] in
/-- If every link matrix has finitely many nonzero entries, finitely many configurations of the
virtual legs contribute. -/
theorem finite_support_bondProd {B : (e : E) → Matrix (D e) (D e) ℂ}
    (hB : ∀ e, {p : D e × D e | B e p.1 p.2 ≠ 0}.Finite) : (support (bondProd D B)).Finite :=
  ((finite_support_prod (f := fun e (p : D e × D e) ↦ B e p.1 p.2) hB).preimage
    (endpointPairEquiv D).injective.injOn)

omit [Fintype V] in
/-- The matrices on the virtual legs at a vertex form a row-finite matrix when those at the
targets, which act by their transposes, are column finite and those at the sources row finite. -/
theorem rowFinite_endpointAction {Yh Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hYh : ∀ e, RowFinite (Yh e).transpose) (hYt : ∀ e, RowFinite (Yt e)) (v : V) :
    RowFinite (endpointAction Λ D Yh Yt v) := fun η ↦
  finite_support_prod (f := fun (p : IncidentEndpoint Λ.src Λ.dst v) x ↦
    if p.val.2 then Yh p.val.1 x (η p) else Yt p.val.1 (η p) x) fun p ↦ by
      by_cases hp : p.val.2 = true
      · simpa only [hp, ↓reduceIte, Matrix.transpose_apply] using! hYh p.val.1 (η p)
      · simpa only [hp, Bool.false_eq_true, ↓reduceIte] using hYt p.val.1 (η p)

omit [DecidableEq V] in
/-- **Operators on the matter move into the vertex tensors**, for arbitrary index sets. -/
theorem contraction_physicalMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → Matrix (D e) (D e) ℂ} (hB : ∀ e, {p : D e × D e | B e p.1 p.2 ≠ 0}.Finite)
    {U : (v : V) → Matrix (P v) (P v) ℂ} (hU : ∀ v, RowFinite (U v)) (σ : (v : V) → P v) :
    ∑ᶠ σ', (∏ v, U v (σ v) (σ' v)) * contraction Λ D A B σ' =
      contraction Λ D (fun v η s ↦ ∑ᶠ s', U v s s' * A v η s') B σ := by
  have hS := finite_support_prod fun v ↦ hU v (σ v)
  unfold contraction
  simp_rw [mul_finsum]
  rw [finsum_comm_of_finite _ ((hS.prod (finite_support_bondProd D hB)).subset fun p hp ↦
    ⟨left_ne_zero_of_mul hp, left_ne_zero_of_mul (right_ne_zero_of_mul hp)⟩)]
  refine finsum_congr fun β ↦ ?_
  rw [prod_finsum fun v ↦ (hU v (σ v)).subset fun s hs ↦ left_ne_zero_of_mul hs, mul_finsum]
  refine finsum_congr fun σ' ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- A row-finite operator on a link keeps the link matrices with finitely many nonzero
entries. -/
theorem finite_linkMap {B : (e : E) → K e → Matrix (D e) (D e) ℂ}
    (hB : ∀ e t, {p : D e × D e | B e t p.1 p.2 ≠ 0}.Finite) {W : (e : E) → Matrix (K e) (K e) ℂ}
    (hW : ∀ e, RowFinite (W e)) (e : E) (t : K e) :
    {p : D e × D e | ∑ᶠ t', W e t t' * B e t' p.1 p.2 ≠ 0}.Finite :=
  ((hW e t).biUnion fun t' _ ↦ hB e t').subset fun p hp ↦ by
    obtain ⟨t', ht'⟩ : ∃ t', W e t t' * B e t' p.1 p.2 ≠ 0 := by
      by_contra! h
      exact hp (by rw [finsum_congr h, finsum_zero])
    exact Set.mem_biUnion (left_ne_zero_of_mul ht') (right_ne_zero_of_mul ht')

omit [DecidableEq V] in
/-- **Operators on the gauge field move into the link matrices**, for arbitrary index sets. -/
theorem contraction_linkMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ}
    (hB : ∀ e t, {p : D e × D e | B e t p.1 p.2 ≠ 0}.Finite) {W : (e : E) → Matrix (K e) (K e) ℂ}
    (hW : ∀ e, RowFinite (W e)) (σ : (v : V) → P v) (τ : (e : E) → K e) :
    ∑ᶠ τ', (∏ e, W e (τ e) (τ' e)) * gpeps Λ D A B σ τ' =
      contraction Λ D A (fun e h t ↦ ∑ᶠ t', W e (τ e) t' * B e t' h t) σ := by
  have hS := finite_support_prod fun e ↦ hW e (τ e)
  unfold gpeps contraction
  simp_rw [mul_finsum]
  rw [finsum_comm_of_finite _ ((finite_pairs hS fun τ' _ ↦
    finite_support_bondProd D fun e ↦ hB e (τ' e)).subset fun p hp ↦
    ⟨left_ne_zero_of_mul hp, left_ne_zero_of_mul (right_ne_zero_of_mul hp)⟩)]
  refine finsum_congr fun β ↦ ?_
  simp_rw [bondProd, ← mul_assoc, ← Finset.prod_mul_distrib, ← finsum_mul]
  rw [prod_finsum fun e ↦ (hW e (τ e)).subset fun t ht ↦ left_ne_zero_of_mul ht]

/-- **Matrices on the virtual legs at the vertices move onto the links**, for arbitrary index
sets. If every vertex tensor is transformed by `endpointAction Yh Yt`, the state is that of the
original vertex tensors with the link matrices `Yh e * B e * Yt e`. -/
theorem contraction_endpointAction (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → Matrix (D e) (D e) ℂ} (hB : ∀ e, {p : D e × D e | B e p.1 p.2 ≠ 0}.Finite)
    {Yh Yt : (e : E) → Matrix (D e) (D e) ℂ} (hYh : ∀ e, RowFinite (Yh e).transpose)
    (hYt : ∀ e, RowFinite (Yt e)) (σ : (v : V) → P v) :
    contraction Λ D (fun v η s ↦ ∑ᶠ η', endpointAction Λ D Yh Yt v η η' * A v η' s) B σ =
      contraction Λ D A (fun e ↦ sandwich (Yh e) (B e) (Yt e)) σ := by
  have hE := rowFinite_endpointAction Λ D hYh hYt
  have hS := finite_support_bondProd D hB
  have hprod : ∀ β β' : EndpointConfig D,
      ∏ v, endpointAction Λ D Yh Yt v (endpointSiteEquiv Λ.src Λ.dst D β v)
        (endpointSiteEquiv Λ.src Λ.dst D β' v) =
      ∏ e, Yt e (β (e, false)) (β' (e, false)) * Yh e (β' (e, true)) (β (e, true)) := by
    intro β β'
    unfold endpointAction
    simp only [endpointSiteEquiv_apply]
    rw [prod_incident_eq_prod_edge Λ.src Λ.dst
      (fun p ↦ if p.2 then Yh p.1 (β' p) (β p) else Yt p.1 (β p) (β' p))]
    simp
  unfold contraction
  have h1 : ∀ β : EndpointConfig D, bondProd D B β *
      ∏ v, ∑ᶠ η', endpointAction Λ D Yh Yt v (endpointSiteEquiv Λ.src Λ.dst D β v) η' *
        A v η' (σ v) =
      ∑ᶠ β' : EndpointConfig D, bondProd D B β *
        ((∏ v, endpointAction Λ D Yh Yt v (endpointSiteEquiv Λ.src Λ.dst D β v)
          (endpointSiteEquiv Λ.src Λ.dst D β' v)) *
          ∏ v, A v (endpointSiteEquiv Λ.src Λ.dst D β' v) (σ v)) := fun β ↦ by
    rw [prod_finsum fun v ↦ (hE v _).subset fun η hη ↦ left_ne_zero_of_mul hη, mul_finsum,
      ← finsum_comp_equiv (endpointSiteEquiv Λ.src Λ.dst D)]
    simp_rw [Finset.prod_mul_distrib]
  rw [finsum_congr h1, finsum_comm_of_finite]
  · refine finsum_congr fun β' ↦ ?_
    simp_rw [← mul_assoc, ← finsum_mul, hprod, bondProd, ← Finset.prod_mul_distrib]
    congr 1
    rw [← finsum_comp_equiv (endpointPairEquiv D).symm]
    simp only [endpointPairEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
    rw [← prod_finsum (f := fun e (p : D e × D e) ↦ B e p.1 p.2 *
      (Yt e p.2 (β' (e, false)) * Yh e (β' (e, true)) p.1))
      fun e ↦ (hB e).subset fun p hp ↦ left_ne_zero_of_mul hp]
    exact Finset.prod_congr rfl fun e _ ↦ finsum_congr fun p ↦ by ring
  · refine (finite_pairs hS fun β _ ↦ ((Set.Finite.pi fun v ↦ hE v
      (endpointSiteEquiv Λ.src Λ.dst D β v)).preimage
        (endpointSiteEquiv Λ.src Λ.dst D).injective.injOn)).subset fun p hp ↦ ?_
    refine ⟨left_ne_zero_of_mul hp, fun v _ hv ↦ ?_⟩
    exact left_ne_zero_of_mul (right_ne_zero_of_mul hp)
      (Finset.prod_eq_zero (Finset.mem_univ v) hv)

omit [DecidableEq V] in
/-- **Operators on the sites and links move into the tensors**, for arbitrary index sets and
row-finite operators: `(⊗ U) ⊗ (⊗ W)` applied to the state is the state of the tensors `U A` and
`W B`. -/
theorem applyProduct_gpeps_eq_of_rowFinite
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ}
    (hB : ∀ e t, {p : D e × D e | B e t p.1 p.2 ≠ 0}.Finite)
    {U : (v : V) → Matrix (P v) (P v) ℂ} (hU : ∀ v, RowFinite (U v))
    {W : (e : E) → Matrix (K e) (K e) ℂ} (hW : ∀ e, RowFinite (W e)) :
    applyProduct U W (gpeps Λ D A B) =
      gpeps Λ D (fun v η s ↦ ∑ᶠ s', U v s s' * A v η s')
        (fun e t h t' ↦ ∑ᶠ t'', W e t t'' * B e t'' h t') := by
  funext σ τ
  unfold applyProduct
  simp_rw [mul_assoc, ← mul_finsum, contraction_linkMap Λ D A hB hW]
  exact contraction_physicalMap Λ D A (fun e ↦ finite_linkMap D hB hW e (τ e)) hU σ

/-- **Sufficiency of the local conditions, for arbitrary index sets.** Let row-finite operators
`U v` on the sites and `W e` on the links be given, and link matrices `B e t` with finitely many
nonzero entries. If on every link `Σ_τ' W_{ττ'} B(τ') = Xh B(τ) Xt`, and at every vertex `U`
acting on the matter is the same as `endpointAction Yh Yt` acting on the virtual legs, where
`Yh * Xh = 1` and `Xt * Yt = 1`, then the state is invariant under `(⊗ U) ⊗ (⊗ W)`. The matrices
at the targets of the links are column finite and those at the sources row finite; all sums are
then finite. Source: arXiv:1511.08426, lines 414–432, on the square lattice. -/
theorem applyProduct_gpeps_of_rowFinite [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ}
    (hBf : ∀ e t, {p : D e × D e | B e t p.1 p.2 ≠ 0}.Finite)
    {U : (v : V) → Matrix (P v) (P v) ℂ} (hU : ∀ v, RowFinite (U v))
    {W : (e : E) → Matrix (K e) (K e) ℂ} (hW : ∀ e, RowFinite (W e))
    {Xh Yh Xt Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hXh : ∀ e, RowFinite (Xh e).transpose) (hYh : ∀ e, RowFinite (Yh e).transpose)
    (hXt : ∀ e, RowFinite (Xt e)) (hYt : ∀ e, RowFinite (Yt e))
    (hh : ∀ e, finMul (Yh e) (Xh e) = 1) (ht : ∀ e, finMul (Xt e) (Yt e) = 1)
    (hB : ∀ e τ h t, ∑ᶠ τ', W e τ τ' * B e τ' h t = sandwich (Xh e) (B e τ) (Xt e) h t)
    (hA : ∀ v η s, ∑ᶠ s', U v s s' * A v η s' =
      ∑ᶠ η', endpointAction Λ D Yh Yt v η η' * A v η' s) :
    applyProduct U W (gpeps Λ D A B) = gpeps Λ D A B := by
  rw [applyProduct_gpeps_eq_of_rowFinite Λ D A hBf hU hW]
  funext σ τ
  have hfin := fun e ↦ finite_linkMap D hBf hW e (τ e)
  unfold gpeps
  simp_rw [hA]
  refine (contraction_endpointAction Λ D A (B := fun e h t ↦ ∑ᶠ t', W e (τ e) t' * B e t' h t)
    hfin hYh hYt σ).trans ?_
  congr 1
  funext e
  rw [show (fun h t' ↦ ∑ᶠ t'', W e (τ e) t'' * B e t'' h t') = sandwich (Xh e) (B e (τ e)) (Xt e)
      from funext fun h ↦ funext fun t ↦ hB e (τ e) h t,
    sandwich_sandwich (Yh e) (hXh e) (hBf e (τ e)) (hXt e) (Yt e), hh, ht, sandwich_one]

/-! ### Gauge transformations, for arbitrary index sets -/

section RowGauge

variable {G : Type*}

/-- The action on the virtual legs at a vertex of matrices `Wh e g` at the targets and `Wt e g`
at the sources of the links, all at the same group element. -/
def gaugeAction (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (g : G) (v : V) :
    Matrix (LocalConfig Λ.src Λ.dst D v) (LocalConfig Λ.src Λ.dst D v) ℂ :=
  endpointAction Λ D (fun e ↦ Wh e g) (fun e ↦ Wt e g) v

omit [Fintype V] in
/-- A gauge transformation acts at each vertex through the action at its own group element. -/
theorem endpointAction_gauge (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (k : V → G) (v : V) :
    endpointAction Λ D (fun e ↦ Wh e (k (Λ.dst e))) (fun e ↦ Wt e (k (Λ.src e))) v =
      gaugeAction Λ D Wh Wt (k v) v := by
  funext η η'
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp := p.property
  unfold endpointVertex at hp
  split_ifs at hp ⊢ <;> simp only [hp]

/-- The gauge transformation by `k : V → G` on the coefficients of a state, for matrices `Q v g` on
the matter and `Lk e g`, `Rk e g` on the links: `Q v (k v)` at the vertex `v`, and on a link `e` the
left transformation by `k (src e)` times the right transformation by `k (dst e)`. The index sets
may be infinite; the matrices are meant to be row finite, as those of a compact group in the
representation basis are. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
noncomputable def rowGaugeOp (Q : (v : V) → G → Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G → Matrix (K e) (K e) ℂ) (k : V → G)
    (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) : ((v : V) → P v) → ((e : E) → K e) → ℂ :=
  applyProduct (fun v ↦ Q v (k v)) (fun e ↦ finMul (Lk e (k (Λ.src e))) (Rk e (k (Λ.dst e)))) Ψ

/-- **Gauge invariance of the state, for arbitrary index sets.** The local conditions are those of
`LGT.PEPS.gaugeOp_gpeps`: the link matrices satisfy `Θᴸ_g B = B Vt(g)` and `Θᴿ_g B = Vh(g) B`
(`eqsym2`, `eqB`), and the vertex tensors `Q_g A = gaugeAction Wh Wt g A` (`eqsym1`, `eq:13`), with
`Wh(g) Vh(g) = 1` and `Vt(g) Wt(g) = 1`. The physical and virtual index sets may be infinite: the
matrices `B e t` have finitely many nonzero entries, the physical matrices are row finite, and the
virtual matrices are column finite at the targets and row finite at the sources of the links.
Sources: arXiv:1511.08426, lines 403–432; arXiv:2410.18947, `eqB` and `eq:13`, lines 447–486. -/
theorem rowGaugeOp_gpeps [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ}
    (hB : ∀ e t, {p : D e × D e | B e t p.1 p.2 ≠ 0}.Finite)
    {Q : (v : V) → G → Matrix (P v) (P v) ℂ} (hQ : ∀ v g, RowFinite (Q v g))
    {Lk Rk : (e : E) → G → Matrix (K e) (K e) ℂ} (hLk : ∀ e g, RowFinite (Lk e g))
    (hRk : ∀ e g, RowFinite (Rk e g)) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVtf : ∀ e g, RowFinite (Vt e g)) (hWtf : ∀ e g, RowFinite (Wt e g))
    (hVhf : ∀ e g, RowFinite (Vh e g).transpose) (hWhf : ∀ e g, RowFinite (Wh e g).transpose)
    (hVt : ∀ e g, finMul (Vt e g) (Wt e g) = 1) (hVh : ∀ e g, finMul (Wh e g) (Vh e g) = 1)
    (hL : ∀ e g τ h t, ∑ᶠ τ', Lk e g τ τ' * B e τ' h t = finMul (B e τ) (Vt e g) h t)
    (hR : ∀ e g τ h t, ∑ᶠ τ', Rk e g τ τ' * B e τ' h t = finMul (Vh e g) (B e τ) h t)
    (hA : ∀ v g η s, ∑ᶠ s', Q v g s s' * A v η s' =
      ∑ᶠ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (k : V → G) : rowGaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B := by
  refine applyProduct_gpeps_of_rowFinite Λ D A hB (fun v ↦ hQ v _)
    (fun e ↦ (hLk e _).finMul (hRk e _)) (Xh := fun e ↦ Vh e (k (Λ.dst e)))
    (Yh := fun e ↦ Wh e (k (Λ.dst e))) (Xt := fun e ↦ Vt e (k (Λ.src e)))
    (Yt := fun e ↦ Wt e (k (Λ.src e))) (fun e ↦ hVhf _ _) (fun e ↦ hWhf _ _) (fun e ↦ hVtf _ _)
    (fun e ↦ hWtf _ _) (fun e ↦ hVh _ _) (fun e ↦ hVt _ _) (fun e τ h t ↦ ?_) (fun v η s ↦ ?_)
  · rw [finsum_finMul_mul (hLk e _) (hRk e _), ← finMul_finMul_eq_sandwich _ (hB e τ)]
    have hc : ∀ τ', Lk e (k (Λ.src e)) τ τ' * ∑ᶠ τ'', Rk e (k (Λ.dst e)) τ' τ'' * B e τ'' h t =
        ∑ᶠ x, Vh e (k (Λ.dst e)) h x * (Lk e (k (Λ.src e)) τ τ' * B e τ' x t) := fun τ' ↦ by
      rw [hR, finMul, mul_finsum]
      exact finsum_congr fun x ↦ by ring
    rw [finsum_congr hc, finsum_comm_of_finite]
    · refine finsum_congr fun x ↦ ?_
      rw [← mul_finsum, hL]
    · refine (finite_pairs (hLk e (k (Λ.src e)) τ)
        fun τ' _ ↦ ((hB e τ').image Prod.fst)).subset fun p hp ↦ ?_
      have h := right_ne_zero_of_mul hp
      exact ⟨left_ne_zero_of_mul h, (p.2, t), right_ne_zero_of_mul h, rfl⟩
  · rw [hA, endpointAction_gauge]

end RowGauge

/-! ### Finite index sets -/

variable [DecidableEq E] [∀ e, Fintype (D e)] [∀ v, Fintype (P v)] [∀ e, Fintype (K e)]

omit [Fintype V] in
/-- Matrices on the virtual legs compose leg by leg; on the legs at the targets of the links the
order is reversed, since they act by their transposes. -/
theorem endpointAction_mul (Yh Yt Yh' Yt' : (e : E) → Matrix (D e) (D e) ℂ) (v : V) :
    endpointAction Λ D Yh Yt v * endpointAction Λ D Yh' Yt' v =
      endpointAction Λ D (fun e ↦ Yh' e * Yh e) (fun e ↦ Yt e * Yt' e) v := by
  ext η η''
  let F : (p : IncidentEndpoint Λ.src Λ.dst v) → D p.val.1 → ℂ := fun p x ↦
    (if p.val.2 then Yh p.val.1 x (η p) else Yt p.val.1 (η p) x) *
      if p.val.2 then Yh' p.val.1 (η'' p) x else Yt' p.val.1 x (η'' p)
  calc (endpointAction Λ D Yh Yt v * endpointAction Λ D Yh' Yt' v) η η''
      = ∑ j : LocalConfig Λ.src Λ.dst D v, ∏ p, F p (j p) := by
        simp only [Matrix.mul_apply, endpointAction, F, ← Finset.prod_mul_distrib]
    _ = ∏ p, ∑ x, F p x := (Fintype.prod_sum F).symm
    _ = _ := by
        unfold endpointAction
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp only [F]
        split_ifs
        · simp only [Matrix.mul_apply, mul_comm]
        · simp only [Matrix.mul_apply]

/-- **Operators on the matter move into the vertex tensors.** -/
theorem network_physicalMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (σ : (v : V) → P v) :
    ∑ σ', (∏ v, U v (σ v) (σ' v)) * network Λ.src Λ.dst D A B σ' =
      network Λ.src Λ.dst D (fun v η s ↦ ∑ s', U v s s' * A v η s') B σ := by
  simpa only [contraction_eq_network, finsum_eq_sum_of_fintype] using
    contraction_physicalMap Λ D A (B := B) (fun _ ↦ Set.toFinite _) (U := U)
      (fun _ ↦ .of_finite _) σ

omit [DecidableEq V] [∀ v, Fintype (P v)] in
/-- **Operators on the gauge field move into the link matrices.** -/
theorem gpeps_edgeMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (W : (e : E) → Matrix (K e) (K e) ℂ)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    ∑ τ', (∏ e, W e (τ e) (τ' e)) * gpeps Λ D A B σ τ' =
      network Λ.src Λ.dst D A (fun e ↦ ∑ t, W e (τ e) t • B e t) σ := by
  have h := contraction_linkMap Λ D A (B := B) (fun _ _ ↦ Set.toFinite _) (W := W)
    (fun _ ↦ .of_finite _) σ τ
  simp only [finsum_eq_sum_of_fintype] at h
  rw [h, ← contraction_eq_network]
  congr 1
  funext e
  ext a b
  simp [Matrix.sum_apply]

omit [∀ v, Fintype (P v)] in
/-- **Matrices on the virtual legs at the vertices move onto the links.** If every vertex tensor
is transformed by `endpointAction Yh Yt`, the state is that of the original vertex tensors with
the link matrices `Yh e * B e * Yt e`. -/
theorem network_endpointAction (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ)
    (σ : (v : V) → P v) :
    network Λ.src Λ.dst D (fun v η s ↦ ∑ η', endpointAction Λ D Yh Yt v η η' * A v η' s) B σ =
      network Λ.src Λ.dst D A (fun e ↦ Yh e * B e * Yt e) σ := by
  simpa only [contraction_eq_network, finsum_eq_sum_of_fintype, sandwich_eq_mul] using
    contraction_endpointAction Λ D A (B := B) (fun _ ↦ Set.toFinite _) (Yh := Yh) (Yt := Yt)
      (fun _ ↦ .of_finite _) (fun _ ↦ .of_finite _) σ

omit [DecidableEq V] [DecidableEq E] [∀ e, Fintype (D e)] in
/-- **Operators on the sites and links move into the tensors**: `(⊗ U) ⊗ (⊗ W)` applied to the
state is the state of the tensors `U A` and `W B`, with the same virtual alphabets. In particular
local filtering does not increase the bond dimension. -/
theorem applyProduct_gpeps_eq [∀ e, Finite (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) :
    applyProduct U W (gpeps Λ D A B) =
      gpeps Λ D (fun v η s ↦ ∑ s', U v s s' * A v η s') (fun e t ↦ ∑ t', W e t t' • B e t') := by
  rw [applyProduct_gpeps_eq_of_rowFinite Λ D A (fun _ _ ↦ Set.toFinite _) (fun _ ↦ .of_finite _)
    (fun _ ↦ .of_finite _)]
  simp only [finsum_eq_sum_of_fintype]
  congr 1
  funext e t
  ext a b
  simp [Matrix.sum_apply]

/-- **Sufficiency of the local conditions.** Let operators `U v` on the sites and `W e` on the
links be given. If on every link `Σ_τ' W_{ττ'} B(τ') = Xh B(τ) Xt`, and at every vertex `U`
acting on the matter is the same as `endpointAction Yh Yt` acting on the virtual legs, where
`Yh * Xh = 1` and `Xt * Yt = 1`, then the state is invariant under `(⊗ U) ⊗ (⊗ W)`.
Source: arXiv:1511.08426, lines 414–432, on the square lattice. -/
theorem applyProduct_gpeps [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) {Xh Yh Xt Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hh : ∀ e, Yh e * Xh e = 1) (ht : ∀ e, Xt e * Yt e = 1)
    (hB : ∀ e τ, ∑ τ', W e τ τ' • B e τ' = Xh e * B e τ * Xt e)
    (hA : ∀ v η s, ∑ s', U v s s' * A v η s' =
      ∑ η', endpointAction Λ D Yh Yt v η η' * A v η' s) :
    applyProduct U W (gpeps Λ D A B) = gpeps Λ D A B := by
  refine applyProduct_gpeps_of_rowFinite Λ D A (Xh := Xh) (Xt := Xt) (Yh := Yh) (Yt := Yt)
    (fun _ _ ↦ Set.toFinite _) (fun _ ↦ .of_finite _) (fun _ ↦ .of_finite _)
    (fun _ ↦ .of_finite _) (fun _ ↦ .of_finite _) (fun _ ↦ .of_finite _) (fun _ ↦ .of_finite _)
    (fun e ↦ by rw [finMul_eq_mul, hh]) (fun e ↦ by rw [finMul_eq_mul, ht]) (fun e τ h t ↦ ?_)
    (fun v η s ↦ by simpa only [finsum_eq_sum_of_fintype] using hA v η s)
  rw [sandwich_eq_mul, ← hB, finsum_eq_sum_of_fintype]
  simp [Matrix.sum_apply]

/-! ### Gauge transformations on finite index sets -/

variable [∀ e, DecidableEq (D e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]
  {G : Type*} [Group G]

/-- The gauge transformation by `k : V → G` on the coefficients of a state: `Q v (k v)` on the
matter at `v`, and on a link `e` the left transformation by `k (src e)` and the right
transformation by `k (dst e)`. It is `LGT.PEPS.rowGaugeOp` for representations by matrices with
finite index sets. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
noncomputable def gaugeOp (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ)
    (k : V → G) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    ((v : V) → P v) → ((e : E) → K e) → ℂ :=
  rowGaugeOp Λ (fun v ↦ Q v) (fun e ↦ Lk e) (fun e ↦ Rk e) k Ψ

omit [DecidableEq V] [DecidableEq E] in
theorem gaugeOp_eq_applyProduct (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (k : V → G)
    (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    gaugeOp Λ Q Lk Rk k Ψ =
      applyProduct (fun v ↦ Q v (k v)) (fun e ↦ Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) Ψ := by
  simp only [gaugeOp, rowGaugeOp, finMul_eq_mul]

/-- **Gauge invariance of the state.** If the link matrices satisfy
`Θᴸ_g B = B Vt(g)` and `Θᴿ_g B = Vh(g) B` (`eqsym2`, `eqB`), and the vertex tensors satisfy
`Q_g A = gaugeAction Wh Wt g A` (`eqsym1`, `eq:13`) with `Wh(g) Vh(g) = 1` and
`Vt(g) Wt(g) = 1`, then the state is invariant under every gauge transformation.
Sources: arXiv:1511.08426, lines 403–432; arXiv:2410.18947, `eqB` and `eq:13`, lines 447–486. -/
theorem gaugeOp_gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Vt e g)
    (hR : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = Vh e g * B e τ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (k : V → G) : gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B := by
  refine rowGaugeOp_gpeps Λ D A (Vt := Vt) (Wt := Wt) (Vh := Vh) (Wh := Wh)
    (fun _ _ ↦ Set.toFinite _) (fun _ _ ↦ .of_finite _) (fun _ _ ↦ .of_finite _)
    (fun _ _ ↦ .of_finite _) (fun _ _ ↦ .of_finite _) (fun _ _ ↦ .of_finite _)
    (fun _ _ ↦ .of_finite _) (fun _ _ ↦ .of_finite _) (fun e g ↦ by rw [finMul_eq_mul, hVt])
    (fun e g ↦ by rw [finMul_eq_mul, hVh]) (fun e g τ h t ↦ ?_) (fun e g τ h t ↦ ?_)
    (fun v g η s ↦ by simpa only [finsum_eq_sum_of_fintype] using hA v g η s) k
  · rw [finMul_eq_mul, ← hL, finsum_eq_sum_of_fintype]
    simp [Matrix.sum_apply]
  · rw [finMul_eq_mul, ← hR, finsum_eq_sum_of_fintype]
    simp [Matrix.sum_apply]

/-- **Invariance under the transformation at one vertex**: the local symmetry
`Û_v |Ψ⟩ = |Ψ⟩`. Source: arXiv:2410.18947, `eq:local-sym`, lines 337–347; arXiv:1511.08426,
`Lsym`, lines 341–345. -/
theorem gaugeOp_single_gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Vt e g)
    (hR : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = Vh e g * B e τ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s) (v : V) (g : G) :
    gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) (gpeps Λ D A B) = gpeps Λ D A B :=
  gaugeOp_gpeps Λ D A B Q Lk Rk hVt hVh hL hR hA _

end PEPS

end LGT
