/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.Fermionization
import TNLean.PEPS.Tensor.Network.Defs

/-!
# A projected entangled pair state on a graph as a network with parities on the links

Tools for the application of `LGT.FermionicPEPS.projectedState_fermionize` to a projected entangled
pair state of TNLean on a graph.

* `LGT.FermionicPEPS.graphLattice`: the edges of a graph as a lattice of links.
* `LGT.FermionicPEPS.graphTensor`: the tensors of the network for given physical labels of the
  vertices, and `LGT.FermionicPEPS.bondSum_graphTensor`, its contraction.
* `LGT.FermionicPEPS.parityEncoding`: the states of a bond of dimension at most `2^m` as sets of
  `m + 1` modes with a given parity of the number of elements.
* `LGT.FermionicPEPS.pairSignValue_extend`, `LGT.FermionicPEPS.sum_endVertex_extend`: a lattice
  whose links are among those of a second lattice; the other links have an even parity.
-/

noncomputable section

namespace LGT

open TNLean.PEPS LGT.Lattice
open ManyBody (Edge pairSignValue controlledValue)

namespace FermionicPEPS

/-! ### The tensors -/

section Graph

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The edges of a graph as links, from the lower to the higher vertex. -/
def graphLattice (Γ : SimpleGraph V) : Lattice V (Edge Γ) where
  src e := e.val.1
  dst e := e.val.2

variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ} {n : V → Type*}

/-- The states of the bonds at the ends of links at a vertex, as those of the edges there. -/
def incidentBonds {β : Edge Γ → Type*} {v : V}
    (η : ∀ a : {a : Edge Γ × Bool // (graphLattice Γ).endVertex a = v}, β a.val.1)
    (e : IncidentEdge Γ v) : β e.val :=
  if h : e.val.val.1 = v then η ⟨(e.val, false), h⟩
    else η ⟨(e.val, true), e.property.resolve_left h⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
theorem incidentBonds_restrict {β : Edge Γ → Type*} (α : ∀ e, β e) (v : V) :
    incidentBonds (Γ := Γ) (v := v) (fun a ↦ α a.val.1) =
      fun e : IncidentEdge Γ v ↦ α e.val := by
  funext e
  unfold incidentBonds
  split_ifs <;> rfl

/-- **The tensors of a projected entangled pair state** for physical labels of the vertices that are
functions of the occupied modes. A vertex without a label has the tensor zero. -/
def graphTensor (P : Tensor Γ d) (lab : ∀ v, Finset (n v) → Option (Fin d)) :
    BondTensor (graphLattice Γ) n fun e ↦ Fin (P.bondDim e) := fun v s η ↦
  (lab v s).elim 0 fun i ↦ P.component v
    (incidentBonds (β := fun e ↦ Fin (P.bondDim e)) η) i

/-- **The contraction of the network is the coefficient of the projected entangled pair state.** -/
theorem bondSum_graphTensor {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {n : V → Type*} [LinearOrder (Edge Γ)] (P : Tensor Γ d)
    {lab : ∀ v, Finset (n v) → Option (Fin d)}
    {S : ∀ v, Finset (n v)} {σ : V → Fin d} (h : ∀ v, lab v (S v) = some (σ v)) :
    bondSum (graphTensor P lab) S = stateCoeff P σ := by
  rw [bondSum, stateCoeff]
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun α _ ↦
    Finset.prod_congr rfl fun v _ ↦ ?_
  rw [graphTensor, h, incidentBonds_restrict (β := fun e ↦ Fin (P.bondDim e))]
  rfl

theorem bondSum_graphTensor_eq_zero [LinearOrder (Edge Γ)] (P : Tensor Γ d)
    {lab : ∀ v, Finset (n v) → Option (Fin d)}
    {S : ∀ v, Finset (n v)} {v : V} (h : lab v (S v) = none) :
    bondSum (graphTensor P lab) S = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [graphTensor, h]
  rfl

end Graph

/-! ### Encoding of the states of a bond -/

section Encoding

variable {m : ℕ}

/-- The sets of `m + 1` modes that contain the last mode if this is needed for the parity `p`. -/
def withParity (p : ZMod 2) (A : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  if (A.card : ZMod 2) = p then A.map Fin.castSuccEmb
    else Finset.cons (Fin.last m) (A.map Fin.castSuccEmb) (by simp [Fin.castSucc_ne_last])

theorem card_withParity (p : ZMod 2) (A : Finset (Fin m)) :
    ((withParity p A).card : ZMod 2) = p := by
  unfold withParity
  split_ifs with h
  · rw [Finset.card_map, h]
  · rw [Finset.card_cons, Finset.card_map, Nat.cast_add, Nat.cast_one]
    revert h
    generalize (A.card : ZMod 2) = a
    revert a p
    decide

theorem withParity_injective (p : ZMod 2) : Function.Injective (withParity (m := m) p) := by
  have h1 : ∀ (A : Finset (Fin m)) i, Fin.castSucc i ∈ withParity p A ↔ i ∈ A := fun A i ↦ by
    unfold withParity
    split_ifs <;> simp [Fin.castSucc_ne_last]
  intro A B h
  ext i
  rw [← h1 A, ← h1 B, h]

/-- **The states of a bond as sets of modes with a given parity.** -/
def parityEncoding {D : ℕ} (hD : D ≤ 2 ^ m) (p : ZMod 2) : Fin D ↪ Finset (Fin (m + 1)) :=
  ((Fin.castLEEmb hD).trans
    (finCongr (by rw [Fintype.card_finset, Fintype.card_fin] :
      2 ^ m = Fintype.card (Finset (Fin m)))).toEmbedding).trans
    ((Fintype.equivFin (Finset (Fin m))).symm.toEmbedding.trans
      ⟨withParity p, withParity_injective p⟩)

theorem card_parityEncoding {D : ℕ} (hD : D ≤ 2 ^ m) (p : ZMod 2) (i : Fin D) :
    ((parityEncoding hD p i).card : ZMod 2) = p :=
  card_withParity p _

end Encoding

/-! ### Links without a parity -/

section Extend

variable {V E E' : Type*} [Fintype E] [Fintype E'] {Λ : Lattice V E} {Λ' : Lattice V E'}
  (ι : E ↪ E') (hsrc : ∀ e, Λ'.src (ι e) = Λ.src e) (hdst : ∀ e, Λ'.dst (ι e) = Λ.dst e)
  (q : E → ZMod 2)

include hsrc hdst

/-- Links with an even parity do not change the sign of the interlaced pairs. -/
theorem pairSignValue_extend [LinearOrder V] [Fintype V] [DecidableEq E] [DecidableEq E'] :
    pairSignValue Λ'.interlacedPairs (fun e ↦ paritySign (Function.extend ι q 0 e)) =
      pairSignValue Λ.interlacedPairs fun e ↦ paritySign (q e) := by
  have h1 : ∀ e f, ι f ∈ Λ'.interlaced (ι e) ↔ f ∈ Λ.interlaced e := fun e f ↦ by
    simp only [mem_interlaced, mem_interval, Touches, hsrc, hdst]
  have h2 : Function.Injective (Sym2.map ι) := Sym2.map.injective ι.injective
  have h3 : Λ.interlacedPairs.map ⟨_, h2⟩ ⊆ Λ'.interlacedPairs := fun p' hp' ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hp'
    clear hp'
    induction p with
    | _ e f => exact mem_interlacedPairs.2 ((h1 e f).2 (mem_interlacedPairs.1 hp))
  rw [pairSignValue, ← Finset.prod_subset h3, Finset.prod_map, pairSignValue]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    induction p with
    | _ e f =>
      change controlledValue _ s(ι e, ι f) = _
      rw [ManyBody.controlledValue_mk, ManyBody.controlledValue_mk, ι.injective.extend_apply,
        ι.injective.extend_apply]
  · intro p hp hp'
    induction p with
    | _ e f =>
      rw [ManyBody.controlledValue_mk, controlledValue_paritySign]
      by_cases he : ∃ e₀, ι e₀ = e
      · by_cases hf : ∃ f₀, ι f₀ = f
        · obtain ⟨e₀, rfl⟩ := he
          obtain ⟨f₀, rfl⟩ := hf
          exact (hp' (Finset.mem_map.2 ⟨s(e₀, f₀),
            mem_interlacedPairs.2 ((h1 _ _).1 (mem_interlacedPairs.1 hp)), rfl⟩)).elim
        · rw [Function.extend_apply' _ _ _ hf, Pi.zero_apply, mul_zero, paritySign_zero]
      · rw [Function.extend_apply' _ _ _ he, Pi.zero_apply, zero_mul, paritySign_zero]

/-- The sum of the parities at a vertex is that over the links with exactly one end there. -/
theorem sum_endVertex_extend [DecidableEq V] (v : V) :
    (∑ a, if Λ'.endVertex a = v then Function.extend ι q 0 a.1 else 0) =
      ∑ e ∈ Λ.crossing {v}, q e := by
  classical
  have h1 : ∀ e, (∑ x : Bool,
      if Λ'.endVertex (ι e, x) = v then Function.extend ι q 0 (ι e) else 0) =
        if e ∈ Λ.crossing {v} then q e else 0 := fun e ↦ by
    rw [Fintype.sum_bool, ι.injective.extend_apply]
    simp only [endVertex, ite_true, Bool.false_eq_true, ite_false, hsrc, hdst, mem_crossing,
      Finset.mem_singleton]
    by_cases h : Λ.src e = v <;> by_cases h' : Λ.dst e = v <;>
      simp [h, h', CharTwo.add_self_eq_zero]
  have h2 : ∑ e ∈ Λ.crossing {v}, q e = ∑ e, if e ∈ Λ.crossing {v} then q e else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Fintype.sum_prod_type, h2]
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun e he ↦ ?_) fun e ↦ (h1 e).symm
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Function.extend_apply' _ _ _ he, Pi.zero_apply, ite_self]

end Extend

end FermionicPEPS

end LGT

end
