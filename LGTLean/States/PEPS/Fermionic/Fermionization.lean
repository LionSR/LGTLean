/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.TensorNetwork

/-!
# A fermionic network from a network with parities on the links

Let every link `e` of a finite lattice have a parity `q_e ∈ ℤ₂`, which is a function of the state of
the gauge field on the link, and let

`c(S) = Σ_α ∏_x t_x(S_x, α)`

be the numbers of a tensor network with a bond of states `β_e` on every link and with the occupied
modes `S_x` at the vertices as physical indices. Let `c(S)` be needed only for the `S` that satisfy
the Gauss law of the parities, `|S_x| = Σ_{e ∋ x} q_e` mod 2.

* `LGT.FermionicPEPS.projectedState_fermionize`: there is a **fermionic** projected entangled pair
  state (`LGT.FermionicPEPS.ofTensors`) whose state is
  `Σ_S W(q) c(S) (c†)^{S_1} (c†)^{S_2} ⋯ |0⟩`, summed over the `S` with the Gauss law, with the sign
  `W(q) = ∏ (-1)^{q_e q_f}` over the interlaced pairs of links.
* `LGT.FermionicPEPS.fermionTensor_congr`: the tensor of a vertex depends on the parities `q` of
  the links that *begin* at the vertex only. So if the state of a link is a physical index of the
  vertex where it begins, the family of these networks is a fermionic network for the gauge field
  and the fermions together.

The virtual modes `M` of a link end carry the bond state and the parity: the states of the bond are
embedded in the sets of modes with an even and with an odd number of elements.

*Proof.* The virtual modes at the end of a link show its parity to the vertex, so that the tensors
can be made even, and the local signs of `LGT.FermionicPEPS.projectedState_ofTensors` can be
absorbed in the tensors.
-/

noncomputable section

namespace LGT

open FermionFock LGT.Lattice

namespace FermionicPEPS

variable {V E : Type*} [LinearOrder V] [LinearOrder E] [Fintype E] {n : V → Type*} {M : Type*}
  (Λ : Lattice V E) {β : E → Type*}

/-- The tensors of a network without fermions: a number for the occupied modes at a vertex and the
states of the bonds at the ends of links there. -/
abbrev BondTensor (n : V → Type*) (β : E → Type*) : Type _ :=
  ∀ x, Finset (n x) → (∀ a : {a : E × Bool // Λ.endVertex a = x}, β a.val.1) → ℂ

variable {Λ} in
/-- The numbers of the network without fermions. -/
def bondSum [Fintype V] [∀ e, Fintype (β e)] (t : BondTensor Λ n β) (S : ∀ x, Finset (n x)) : ℂ :=
  ∑ α : ∀ e, β e, ∏ x, t x (S x) fun a ↦ α a.val.1

/-- The parity of a link as it is seen from one of its vertices. -/
def seenParity (x : V) (B : E × Bool → Finset M) (e : E) : ZMod 2 :=
  if Λ.src e = x then ((B (e, false)).card : ZMod 2) else ((B (e, true)).card : ZMod 2)

variable (enc : ∀ e, ZMod 2 → β e ↪ Finset M)

/-- The occupied virtual modes `B` at the vertex `x` encode the states `α` of the bonds. -/
def Encodes (x : V) (B : E × Bool → Finset M)
    (α : ∀ a : {a : E × Bool // Λ.endVertex a = x}, β a.val.1) : Prop :=
  ∀ a, enc a.val.1 ((B a.val).card : ZMod 2) (α a) = B a.val

open scoped Classical in
/-- **The tensor of the fermionic network**: the number of the network without fermions, with the
local sign, if the virtual modes encode states of the bonds, show the parity `q` of the links that
begin at the vertex, and satisfy the Gauss law with the occupied physical modes. -/
def fermionTensor (q : E → ZMod 2) (t : BondTensor Λ n β) (x : V) (s : Finset (n x))
    (B : E × Bool → Finset M) : ℂ :=
  if h : (∃ α, Encodes Λ enc x B α) ∧ (∀ e, Λ.src e = x → ((B (e, false)).card : ZMod 2) = q e) ∧
      (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0 then
    paritySign (Λ.meetParity (seenParity Λ x B) x) * t x s h.1.choose
  else 0

variable {Λ enc}

/-- The tensor is even. -/
theorem isEvenTensor_fermionTensor (q : E → ZMod 2) (t : BondTensor Λ n β) :
    IsEvenTensor Λ (fermionTensor Λ enc q t) := fun x s B h ↦ by
  unfold fermionTensor at h
  split_ifs at h with h'
  · exact h'.2.2
  · exact (h rfl).elim

/-- **The tensor of a vertex depends on the parities of the links that begin there only.** -/
theorem fermionTensor_congr {q q' : E → ZMod 2} {t t' : BondTensor Λ n β} {x : V}
    (hq : ∀ e, Λ.src e = x → q e = q' e) (ht : t x = t' x) :
    fermionTensor Λ enc q t x = fermionTensor Λ enc q' t' x := by
  funext s B
  have h : (∀ e, Λ.src e = x → ((B (e, false)).card : ZMod 2) = q e) ↔
      ∀ e, Λ.src e = x → ((B (e, false)).card : ZMod 2) = q' e :=
    forall₂_congr fun e he ↦ by rw [hq e he]
  unfold fermionTensor
  rw [ht]
  by_cases h1 : (∃ α, Encodes Λ enc x B α) ∧
      (∀ e, Λ.src e = x → ((B (e, false)).card : ZMod 2) = q e) ∧
        (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0
  · rw [dite_eq_left h1, dite_eq_left ⟨h1.1, h.1 h1.2.1, h1.2.2⟩]
  · rw [dite_eq_right h1, dite_eq_right fun h2 ↦ h1 ⟨h2.1, h.2 h2.2.1, h2.2.2⟩]

theorem fermionTensor_eq {q : E → ZMod 2} {t : BondTensor Λ n β}
    (henc : ∀ e p α, ((enc e p α).card : ZMod 2) = p) (α : ∀ e, β e) (x : V) (s : Finset (n x)) :
    fermionTensor Λ enc q t x s (restrictEnds Λ (fun a ↦ enc a.1 (q a.1) (α a.1)) x) =
      if (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then q a.1 else 0 then
        paritySign (Λ.meetParity q x) * t x s fun a ↦ α a.val.1 else 0 := by
  classical
  set B : E × Bool → Finset M := restrictEnds Λ (fun a ↦ enc a.1 (q a.1) (α a.1)) x with hB
  have h1 : ∀ a, Λ.endVertex a = x → B a = enc a.1 (q a.1) (α a.1) := fun a ha ↦ ite_eq_left ha
  have h2 : ∀ a, Λ.endVertex a = x → ((B a).card : ZMod 2) = q a.1 := fun a ha ↦ by
    rw [h1 a ha, henc]
  have h3 : Encodes Λ enc x B fun a ↦ α a.val.1 := fun a ↦ by
    rw [h2 a.val a.property, h1 a.val a.property]
  have h4 : (∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0) =
      ∑ a, if Λ.endVertex a = x then q a.1 else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : Λ.endVertex a = x
      · rw [ite_eq_left h, ite_eq_left h, h2 a h]
      · rw [ite_eq_right h, ite_eq_right h]
  have h5 : Λ.meetParity (seenParity Λ x B) x = Λ.meetParity q x :=
    Λ.meetParity_congr fun e he ↦ by
      unfold seenParity
      split_ifs with h
      · exact h2 (e, false) h
      · exact h2 (e, true) (he.resolve_left h)
  unfold fermionTensor
  by_cases h6 : (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then q a.1 else 0
  · have h7 : (∃ α, Encodes Λ enc x B α) ∧
        (∀ e, Λ.src e = x → ((B (e, false)).card : ZMod 2) = q e) ∧
        (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0 :=
      ⟨⟨_, h3⟩, fun e he ↦ h2 (e, false) he, by rw [h4, h6]⟩
    have h8 : h7.1.choose = fun a : {a : E × Bool // Λ.endVertex a = x} ↦ α a.val.1 :=
      funext fun a ↦
      (enc a.val.1 _).injective ((h7.1.choose_spec a).trans (h3 a).symm)
    rw [dite_eq_left h7, ite_eq_left h6, h5, h8]
  · rw [dite_eq_right fun h ↦ h6 (h4 ▸ h.2.2), ite_eq_right h6]

/-- The tensors vanish if the virtual modes do not encode states of the bonds with the parities
`q`. -/
theorem mem_range_of_fermionTensor_ne_zero {q : E → ZMod 2} {t : BondTensor Λ n β}
    {S : ∀ x, Finset (n x)} {A : E → Finset M}
    (h : ∀ x, fermionTensor Λ enc q t x (S x) (restrictEnds Λ (fun a ↦ A a.1) x) ≠ 0) :
    ∃ α : ∀ e, β e, (fun e ↦ enc e (q e) (α e)) = A := by
  have h1 : ∀ e, ∃ α, enc e (q e) α = A e := fun e ↦ by
    have h2 := h (Λ.src e)
    unfold fermionTensor at h2
    split_ifs at h2 with h3
    · obtain ⟨⟨α, hα⟩, h4, -⟩ := h3
      have h5 := hα ⟨(e, false), rfl⟩
      have h6 : restrictEnds Λ (fun a ↦ A a.1) (Λ.src e) (e, false) = A e := ite_eq_left rfl
      have h7 := h4 e rfl
      refine ⟨α ⟨(e, false), rfl⟩, ?_⟩
      rw [← h7]
      exact h5.trans h6
    · exact (h2 rfl).elim
  choose α hα using h1
  exact ⟨α, funext hα⟩

/-- **The fermionic network of a network with parities on the links.** Its state is the sum over the
occupied modes with the Gauss law of the parities, with the numbers of the network without fermions
times the sign `W` of the interlaced pairs of links. -/
theorem projectedState_fermionize [Fintype V] [∀ x, LinearOrder (n x)] [∀ x, Fintype (n x)]
    [LinearOrder M] [Fintype M] [∀ e, Fintype (β e)] (q : E → ZMod 2) (t : BondTensor Λ n β)
    (henc : ∀ e p α, ((enc e p α).card : ZMod 2) = p) :
    (ofTensors (fermionTensor Λ enc q t) (isEvenTensor_fermionTensor q t)).projectedState 1 =
      ∑ S : ∀ x, Finset (n x),
        (if ∀ x, ((S x).card : ZMod 2) = ∑ a, if Λ.endVertex a = x then q a.1 else 0 then
          ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q e)) * bondSum t S
            else 0) • occupiedState E M S := by
  classical
  rw [projectedState_ofTensors]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [← Fintype.sum_of_injective (fun (α : ∀ e, β e) e ↦ enc e (q e) (α e))
    (fun α α' h ↦ funext fun e ↦ (enc e (q e)).injective (congrFun h e))
    (fun α ↦ if ∀ x, ((S x).card : ZMod 2) = ∑ a, if Λ.endVertex a = x then q a.1 else 0 then
      ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q e)) *
        ∏ x, t x (S x) (fun a ↦ α a.val.1) else 0)]
  · split_ifs
    · rw [bondSum, Finset.mul_sum]
    · exact Finset.sum_const_zero
  · intro A hA
    rw [Finset.prod_eq_zero_iff.2, zero_mul]
    by_contra h
    push Not at h
    exact hA (mem_range_of_fermionTensor_ne_zero fun x ↦ h x (Finset.mem_univ x))
  · intro α
    simp_rw [fermionTensor_eq henc, henc]
    split_ifs with h
    · rw [Finset.prod_congr rfl fun x _ ↦ ite_eq_left (h x), Finset.prod_mul_distrib]
      have h1 : (∏ x, paritySign (Λ.meetParity q x)) * ∏ x, paritySign (Λ.meetParity q x) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun x _ ↦ paritySign_mul_self _
      linear_combination -(ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q e)) *
        ∏ x, t x (S x) fun a ↦ α a.val.1) * h1
    · push Not at h
      obtain ⟨x, hx⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx), zero_mul]

end FermionicPEPS

end LGT

end
