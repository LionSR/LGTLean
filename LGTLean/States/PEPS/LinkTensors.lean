/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GappedPlanarGauge
import LGTLean.States.PEPS.GaugeInvariance
import LGTLean.States.PEPS.StrongCouplingPEPS

/-!
# From tensors at the vertices to tensors at the vertices and the links

A projected entangled pair state of TNLean has one tensor at every vertex of a graph, with a
physical leg. In the approximation of a lattice gauge theory this leg carries the states of the
links that leave the vertex. The networks of `LGTLean/States/PEPS/GaugeInvariance.lean`, for which
the local conditions of gauge invariance are stated, have the gauge field on tensors of the links.
This file turns the first kind into the second (`LGT.PEPS.gpeps_linkVertex`): the virtual leg of a
link carries a copy of the state of the link, and the link tensor reads it.

The lattice may have more vertices and links than the graph. For the square lattice of
`LGT.PlanarLinks.squareLinks` these are the links that leave the square and their end points
(`LGT.PlanarLinks.exists_gpeps_eq_pepsVector`).

The new virtual space of a link is that of the edge times the states of the link. For a link without
an edge it consists of the states of the link.
-/

open ManyBody Matrix TNLean.PEPS TNLean.PEPS.Approximation
open TNLean.Network.DependentBondNetwork

noncomputable section

namespace LGT

namespace PEPS

section General

variable {V V' E K : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [DecidableEq V'] [Fintype E]
  [DecidableEq E] [Fintype K] [DecidableEq K] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (Λ : Lattice V' E) (T : Tensor G d) (ι : V → V') (ℓ : Edge G → E)

variable (K) in
/-- The virtual labels of a link: a label for every edge of the graph that lies on it, and a state
of the link. -/
abbrev LinkBond (e : E) : Type _ := (∀ a : {a : Edge G // ℓ a = e}, Fin (T.bondDim a.val)) × K

variable (K) in
/-- The link tensor: it passes the labels on and reads the state. -/
def linkReader (e : E) (t : K) : Matrix (LinkBond K T ℓ e) (LinkBond K T ℓ e) ℂ :=
  .of fun h s ↦ if h = s ∧ s.2 = t then 1 else 0

variable (hℓ : ∀ v (ie : IncidentEdge G v), ∃ b, endpointVertex Λ.src Λ.dst (ℓ ie.val, b) = ι v)
  (code : ∀ v, ({e // Λ.src e = ι v} → K) → Fin d)

/-- The vertex tensor: that of the graph, with the states of the links that leave the vertex read
from their virtual legs. It is `1` at a vertex that is not one of the graph. -/
def linkVertex (w : V') (η : LocalConfig Λ.src Λ.dst (LinkBond K T ℓ) w) (_ : Unit) : ℂ :=
  ∏ v : {v // ι v = w}, T.component v.val
    (fun ie ↦ (η ⟨(ℓ ie.val, (hℓ v.val ie).choose), (hℓ v.val ie).choose_spec.trans v.property⟩).1
      ⟨ie.val, rfl⟩)
    (code v.val fun e ↦ (η ⟨(e.val, false), e.property.trans v.property⟩).2)

/-- **The network with link tensors has the same coefficients.** -/
theorem gpeps_linkVertex (σ : V' → Unit) (τ : E → K) :
    gpeps Λ (LinkBond K T ℓ) (linkVertex Λ T ι ℓ hℓ code) (linkReader K T ℓ) σ τ =
      stateCoeff T fun v ↦ code v fun e ↦ τ e.val := by
  classical
  rw [gpeps, contraction_eq_network, stateCoeff]
  unfold network
  let f (η : VirtualConfig T) : EndpointConfig (LinkBond K T ℓ) := fun p ↦ (fun a ↦ η a.val, τ p.1)
  have hf : Function.Injective f := fun η η' h ↦ funext fun a ↦
    congrFun (congrArg Prod.fst (congrFun h (ℓ a, false))) ⟨a, rfl⟩
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun β hβ ↦ ?_) fun η ↦ ?_
  · suffices h : bondWeight (LinkBond K T ℓ) (fun e ↦ linkReader K T ℓ e (τ e)) β = 0 by
      rw [h, zero_mul]
    by_contra h
    have h1 (e : E) : β (e, true) = β (e, false) ∧ (β (e, false)).2 = τ e := by
      by_contra h2
      exact Finset.prod_ne_zero_iff.1 h e (Finset.mem_univ e) (ite_eq_right h2)
    refine hβ ⟨fun a ↦ (β (ℓ a, false)).1 ⟨a, rfl⟩, funext fun ⟨e, b⟩ ↦ ?_⟩
    have h2 : β (e, b) = β (e, false) := by
      cases b
      · rfl
      · exact (h1 e).1
    rw [h2]
    have h3 (e : E) (a : Edge G) (ha : ℓ a = e) :
        (β (ℓ a, false)).1 ⟨a, rfl⟩ = (β (e, false)).1 ⟨a, ha⟩ := by
      subst ha
      rfl
    exact Prod.ext (funext fun a ↦ h3 e a.val a.property) (h1 e).2.symm
  · have h1 : bondWeight (LinkBond K T ℓ) (fun e ↦ linkReader K T ℓ e (τ e)) (f η) = 1 :=
      Finset.prod_eq_one fun e _ ↦ ite_eq_left ⟨rfl, rfl⟩
    rw [h1, one_mul]
    exact (Fintype.prod_fiberwise ι fun v ↦
      T.component v (fun ie ↦ η ie.val) (code v fun e ↦ τ e.val)).symm

variable (K) in
omit [Fintype E] [DecidableEq K] in
/-- The bond dimension of a link is that of its edge times the number of states of a link. -/
theorem card_linkBond_le (hinj : Function.Injective ℓ) {M : ℕ} (hM : 1 ≤ M)
    (hT : ∀ a, T.bondDim a ≤ M) (e : E) :
    Fintype.card (LinkBond K T ℓ e) ≤ M * Fintype.card K := by
  classical
  rw [Fintype.card_prod, Fintype.card_pi]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : Subsingleton {a : Edge G // ℓ a = e} :=
    ⟨fun a b ↦ Subtype.ext (hinj (a.property.trans b.property.symm))⟩
  simp only [Fintype.card_fin]
  rcases isEmpty_or_nonempty {a : Edge G // ℓ a = e} with h2 | ⟨⟨a⟩⟩
  · simpa using hM
  · rw [Fintype.prod_subsingleton _ a]
    exact hT _

end General

end PEPS

/-! ### The square lattice -/

namespace PlanarLinks

open LGT.PEPS

variable {L : ℕ}

/-- The link on an edge of the square lattice. -/
def edgeLink (a : Edge (squareLatticeGraph L L)) : Link L :=
  (a.val.1, if (a.val.1.1 : ℕ) + 1 = a.val.2.1 then 0 else 1)

/-- The larger end of an edge is to the right of the smaller one or above it. -/
theorem edge_cases (a : Edge (squareLatticeGraph L L)) :
    ((a.val.1.1 : ℕ) + 1 = a.val.2.1 ∧ (a.val.1.2 : ℕ) = a.val.2.2) ∨
      ((a.val.1.1 : ℕ) = a.val.2.1 ∧ (a.val.1.2 : ℕ) + 1 = a.val.2.2) := by
  obtain ⟨⟨u, w⟩, h1, h2⟩ := a
  have h3 : toLex u < toLex w := h1
  rw [Prod.Lex.toLex_lt_toLex, Fin.lt_def, Fin.lt_def, Fin.ext_iff] at h3
  rw [squareLatticeGraph_adj] at h2
  unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor at h2
  simp only [Fin.ext_iff] at h2
  simp only
  omega

theorem edgeLink_injective : Function.Injective (edgeLink (L := L)) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  change a.val.1 = b.val.1 at h1
  have h2 : (if (a.val.1.1 : ℕ) + 1 = a.val.2.1 then (0 : Fin 2) else 1) =
      if (b.val.1.1 : ℕ) + 1 = b.val.2.1 then 0 else 1 := by
    have h2 := congrArg Prod.snd h
    exact h2
  have h3 := edge_cases a
  have h4 := edge_cases b
  rw [← h1] at h2 h4
  refine Subtype.ext (Prod.ext h1 (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
  · split_ifs at h2 <;> omega

/-- A vertex of the square as one of the lattice with the end points of all links. -/
def inner (v : SquareLatticeVertex L L) : Fin (L + 1) × Fin (L + 1) := (v.1.castSucc, v.2.castSucc)

theorem exists_endpoint_edgeLink (v : SquareLatticeVertex L L)
    (ie : IncidentEdge (squareLatticeGraph L L) v) :
    ∃ b, endpointVertex (squareLinks L).src (squareLinks L).dst (edgeLink ie.val, b) = inner v := by
  obtain ⟨a, ha⟩ := ie
  have h1 := edge_cases a
  rcases ha with ha | ha
  · subst ha
    exact ⟨false, rfl⟩
  · subst ha
    refine ⟨true, ?_⟩
    change (squareLinks L).dst (edgeLink a) = _
    unfold edgeLink
    split_ifs with h
    · rw [squareLinks_dst_zero]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [inner] <;> omega
    · rw [squareLinks_dst_one]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [inner] <;> omega

/-- **A projected entangled pair state on the vertices of the square as a network with tensors on
the vertices and the links.** The two outgoing links of a vertex are its physical space. The bond
dimensions are multiplied by the number `|K|` of states of a link, and the links that leave the
square have the bond dimension `|K|`. -/
theorem exists_gpeps_eq_pepsVector {K : Type} [Fintype K] [DecidableEq K]
    (T : Tensor (squareLatticeGraph L L) (Fintype.card K ^ 2)) {M : ℕ} (hM : 1 ≤ M)
    (hT : ∀ a, T.bondDim a ≤ M) :
    ∃ (D : Link L → Type) (_ : ∀ e, Fintype (D e)) (_ : ∀ e, DecidableEq (D e))
      (A : (v : Fin (L + 1) × Fin (L + 1)) →
        LocalConfig (squareLinks L).src (squareLinks L).dst D v → Unit → ℂ)
      (B : (e : Link L) → K → Matrix (D e) (D e) ℂ),
      (∀ e, Fintype.card (D e) ≤ M * Fintype.card K) ∧
      ∀ σ τ, gpeps (squareLinks L) D A B σ τ = pepsVector T (blockEquiv L K τ) := by
  refine ⟨LinkBond K T edgeLink, inferInstance, inferInstance,
    linkVertex (squareLinks L) T inner edgeLink exists_endpoint_edgeLink
      fun v κ ↦ pairEquiv K fun i ↦ κ ⟨(v, i), rfl⟩, linkReader K T edgeLink,
    card_linkBond_le K T edgeLink edgeLink_injective hM hT, fun σ τ ↦ ?_⟩
  rw [gpeps_linkVertex]
  rfl

end PlanarLinks

end LGT

end
