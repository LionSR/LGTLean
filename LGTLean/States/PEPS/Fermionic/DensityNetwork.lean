/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DoubledSign
import LGTLean.States.PEPS.Fermionic.Fermionization

/-!
# Fermionic networks for density matrices

A density matrix `ρ(A, B)` between the occupied modes `A` (ket) and `B` (bra) of fermions at the
vertices of a finite lattice is written as a vector with twice as many modes,

`Σ_{A, B} ρ(A, B) (c†)^A (d†)^B |0⟩`,

first all modes of the ket in the order of the vertices, then all modes of the bra
(`LGT.FermionicPEPS.doubledState`).

* `LGT.FermionicPEPS.projectedState_bondFermionTensor`: the contraction of a network of numbers in
  which **the states of the bonds carry the parities** of the links. It generalizes
  `LGT.FermionicPEPS.projectedState_fermionize`, where the parities are fixed.
* `LGT.FermionicPEPS.doubledState_eq`: the sign between the order "ket, then bra" and the order
  "vertex by vertex".
* `LGT.FermionicPEPS.projectedState_densityTensor`: **a network of numbers with two bits `ε_e`,
  `ε'_e` at every link and the signs `W(ε) W(ε')` is the contraction of even fermionic operators.**
  For `ρ(A, B) = Σ_{ε, ε'} W(ε) W(ε') N(A, ε; B, ε')`, with even tensors except at the last vertex,
  the state of the fermionic network is the vector of `ρ`, restricted to the pairs `(A, B)` with
  the same parity of the number of fermions, that is, of the even part of `ρ`.

The even part of `ρ` is `(ρ + F ρ F)/2` with the parity `F` of the number of the fermions. If `ρ` is
within `ε` in trace norm of a state that commutes with `F`, so is its even part.
-/

noncomputable section

namespace LGT

open FermionFock LGT.Lattice

namespace FermionicPEPS

/-! ### Bonds that carry the parities -/

section Bonds

variable {V E : Type*} [LinearOrder V] [LinearOrder E] [Fintype E] {n : V → Type*} {M : Type*}
  (Λ : Lattice V E) {β : E → Type*} (enc : ∀ e, β e ↪ Finset M)

/-- The occupied virtual modes `B` at the vertex `x` encode the states `α` of the bonds. -/
def EncodesBonds (x : V) (B : E × Bool → Finset M)
    (α : ∀ a : {a : E × Bool // Λ.endVertex a = x}, β a.val.1) : Prop :=
  ∀ a, enc a.val.1 (α a) = B a.val

open scoped Classical in
/-- **The tensor of the fermionic network**: the number of the network without fermions, with the
local sign, if the virtual modes encode states of the bonds and the number of all modes is even. -/
def bondFermionTensor (t : BondTensor Λ n β) (x : V) (s : Finset (n x))
    (B : E × Bool → Finset M) : ℂ :=
  if h : (∃ α, EncodesBonds Λ enc x B α) ∧
      (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0 then
    paritySign (Λ.meetParity (seenParity Λ x B) x) * t x s h.1.choose
  else 0

variable {Λ enc}

/-- The tensor is even. -/
theorem isEvenTensor_bondFermionTensor (t : BondTensor Λ n β) :
    IsEvenTensor Λ (bondFermionTensor Λ enc t) := fun x s B h ↦ by
  unfold bondFermionTensor at h
  split_ifs at h with h'
  · exact h'.2
  · exact (h rfl).elim

/-- The tensor of a vertex depends on the tensor of numbers at this vertex only. -/
theorem bondFermionTensor_congr {t t' : BondTensor Λ n β} {x : V} (ht : t x = t' x) :
    bondFermionTensor Λ enc t x = bondFermionTensor Λ enc t' x := by
  funext s B
  unfold bondFermionTensor
  rw [ht]

theorem bondFermionTensor_eq {t : BondTensor Λ n β} (α : ∀ e, β e) (x : V) (s : Finset (n x)) :
    bondFermionTensor Λ enc t x s (restrictEnds Λ (fun a ↦ enc a.1 (α a.1)) x) =
      if (s.card : ZMod 2) = Λ.endParity (fun e ↦ ((enc e (α e)).card : ZMod 2)) x then
        paritySign (Λ.meetParity (fun e ↦ ((enc e (α e)).card : ZMod 2)) x) *
          t x s fun a ↦ α a.val.1 else 0 := by
  classical
  set q : E → ZMod 2 := fun e ↦ ((enc e (α e)).card : ZMod 2) with hq
  set B : E × Bool → Finset M := restrictEnds Λ (fun a ↦ enc a.1 (α a.1)) x with hB
  have h1 : ∀ a, Λ.endVertex a = x → B a = enc a.1 (α a.1) := fun a ha ↦ ite_eq_left ha
  have h2 : ∀ a, Λ.endVertex a = x → ((B a).card : ZMod 2) = q a.1 := fun a ha ↦ by rw [h1 a ha]
  have h3 : EncodesBonds Λ enc x B fun a ↦ α a.val.1 := fun a ↦ (h1 a.val a.property).symm
  have h4 : (∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0) = Λ.endParity q x :=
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
  unfold bondFermionTensor
  by_cases h6 : (s.card : ZMod 2) = Λ.endParity q x
  · have h7 : (∃ α, EncodesBonds Λ enc x B α) ∧
        (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0 :=
      ⟨⟨_, h3⟩, by rw [h4, h6]⟩
    have h8 : h7.1.choose = fun a : {a : E × Bool // Λ.endVertex a = x} ↦ α a.val.1 :=
      funext fun a ↦ (enc a.val.1).injective ((h7.1.choose_spec a).trans (h3 a).symm)
    rw [dite_eq_left h7, ite_eq_left h6, h5, h8]
  · rw [dite_eq_right fun h ↦ h6 (h4 ▸ h.2), ite_eq_right h6]

/-- **The contraction of a network whose bonds carry the parities of the links.** -/
theorem projectedState_bondFermionTensor [Fintype V] [∀ x, LinearOrder (n x)] [∀ x, Fintype (n x)]
    [LinearOrder M] [Fintype M] [∀ e, Fintype (β e)] (t : BondTensor Λ n β) :
    (ofTensors (bondFermionTensor Λ enc t) (isEvenTensor_bondFermionTensor t)).projectedState 1 =
      ∑ S : ∀ x, Finset (n x), (∑ α : ∀ e, β e,
        if ∀ x, ((S x).card : ZMod 2) = Λ.endParity (fun e ↦ ((enc e (α e)).card : ZMod 2)) x then
          ManyBody.pairSignValue Λ.interlacedPairs
            (fun e ↦ paritySign ((enc e (α e)).card : ZMod 2)) * ∏ x, t x (S x) fun a ↦ α a.val.1
            else 0) • occupiedState E M S := by
  classical
  rw [projectedState_ofTensors]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  symm
  refine Fintype.sum_of_injective (fun (α : ∀ e, β e) e ↦ enc e (α e))
    (fun α α' h ↦ funext fun e ↦ (enc e).injective (congrFun h e)) _ _ ?_ ?_
  · intro A hA
    rw [Finset.prod_eq_zero_iff.2, zero_mul]
    by_contra h
    push Not at h
    have h1 : ∀ e, ∃ α, enc e α = A e := fun e ↦ by
      have h2 := h (Λ.src e) (Finset.mem_univ _)
      unfold bondFermionTensor at h2
      split_ifs at h2 with h3
      · obtain ⟨⟨α, hα⟩, -⟩ := h3
        have h6 : restrictEnds Λ (fun a ↦ A a.1) (Λ.src e) (e, false) = A e := ite_eq_left rfl
        exact ⟨α ⟨(e, false), rfl⟩, (hα ⟨(e, false), rfl⟩).trans h6⟩
      · exact (h2 rfl).elim
    choose α hα using h1
    exact hA ⟨α, funext hα⟩
  · intro α
    simp_rw [bondFermionTensor_eq]
    split_ifs with h
    · rw [Finset.prod_congr rfl fun x _ ↦ ite_eq_left (h x), Finset.prod_mul_distrib]
      set q : E → ZMod 2 := fun e ↦ ((enc e (α e)).card : ZMod 2)
      have h1 : (∏ x, paritySign (Λ.meetParity q x)) * ∏ x, paritySign (Λ.meetParity q x) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun x _ ↦ paritySign_mul_self _
      linear_combination -(ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q e)) *
        ∏ x, t x (S x) fun a ↦ α a.val.1) * h1
    · push Not at h
      obtain ⟨x, hx⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx), zero_mul]

end Bonds

/-! ### The modes of the ket and of the bra -/

section Doubled

/-- **The modes of the ket and of the bra** of a vertex with the modes `n`, those of the ket
first. -/
def Doubled (n : Type*) : Type _ := n ⊕ₗ n

variable {n : Type*}

instance [LinearOrder n] : LinearOrder (Doubled n) := inferInstanceAs (LinearOrder (n ⊕ₗ n))

instance [Fintype n] : Fintype (Doubled n) := inferInstanceAs (Fintype (n ⊕ n))

/-- A mode of the ket, `b = false`, or of the bra, `b = true`. -/
def side (b : Bool) (i : n) : Doubled n := if b then toLex (.inr i) else toLex (.inl i)

variable (n) in
/-- The modes of the ket and of the bra as a sum. -/
def doubledEquiv : n ⊕ n ≃ Doubled n := toLex

theorem side_injective (b : Bool) : Function.Injective (side (n := n) b) := fun i j h ↦ by
  cases b
  exacts [Sum.inl_injective ((doubledEquiv n).injective h),
    Sum.inr_injective ((doubledEquiv n).injective h)]

theorem side_ne (i j : n) : side false i ≠ side true j := fun h ↦
  Sum.inl_ne_inr ((doubledEquiv n).injective h)

variable [LinearOrder n]

/-- The occupied modes of the ket and of the bra at one vertex, those of the ket first. -/
def ketBra (A B : Finset n) : Finset (Doubled n) := (A.disjSum B).map (doubledEquiv n).toEmbedding

omit [LinearOrder n] in
theorem card_ketBra (A B : Finset n) : (ketBra A B).card = A.card + B.card := by
  rw [ketBra, Finset.card_map, Finset.card_disjSum]

variable (n) in
omit [LinearOrder n] in
/-- The pairs of sets of modes and the sets of the doubled modes. -/
def ketBraEquiv : Finset n × Finset n ≃ Finset (Doubled n) :=
  Finset.sumEquiv.symm.toEquiv.trans (doubledEquiv n).finsetCongr

omit [LinearOrder n] in
theorem ketBraEquiv_apply (A B : Finset n) : ketBraEquiv n (A, B) = ketBra A B := rfl

/-- The order of the doubled modes: first the ket. -/
theorem sort_ketBra (A B : Finset n) : (ketBra A B).sort (· ≤ ·) =
    (A.sort (· ≤ ·)).map (side false) ++ (B.sort (· ≤ ·)).map (side true) := by
  refine List.Perm.eq_of_sortedLE (Finset.pairwise_sort _ _).sortedLE ?_ ?_
  · refine List.Pairwise.sortedLE (List.pairwise_append.2 ⟨?_, ?_, ?_⟩)
    · exact List.pairwise_map.2 ((Finset.pairwise_sort A _).imp fun h ↦ Sum.Lex.inl_le_inl_iff.2 h)
    · exact List.pairwise_map.2 ((Finset.pairwise_sort B _).imp fun h ↦ Sum.Lex.inr_le_inr_iff.2 h)
    · intro i hi j hj
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hj
      exact Sum.Lex.inl_le_inr a b
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun i ↦ ?_
    · refine List.nodup_append.2 ⟨(Finset.sort_nodup _ _).map (side_injective false),
        (Finset.sort_nodup _ _).map (side_injective true), ?_⟩
      intro i hi j hj h
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hj
      exact side_ne a b h
    · obtain ⟨i, rfl⟩ := (doubledEquiv n).surjective i
      rw [Finset.mem_sort, ketBra, Finset.mem_map_equiv, Equiv.symm_apply_apply, List.mem_append]
      rcases i with i | i
      · have h1 : doubledEquiv n (.inl i) = side false i := rfl
        have h2 : ¬∃ a ∈ B.sort (· ≤ ·), side true a = side false i := fun ⟨a, _, h⟩ ↦
          side_ne i a h.symm
        rw [h1, List.mem_map_of_injective (side_injective false), List.mem_map, or_iff_left h2,
          Finset.mem_sort, Finset.inl_mem_disjSum]
      · have h1 : doubledEquiv n (.inr i) = side true i := rfl
        have h2 : ¬∃ a ∈ A.sort (· ≤ ·), side false a = side true i := fun ⟨a, _, h⟩ ↦
          side_ne a i h
        rw [h1, List.mem_map_of_injective (side_injective true), List.mem_map, or_iff_right h2,
          Finset.mem_sort, Finset.inr_mem_disjSum]

end Doubled

section Vector

variable {V E : Type*} [LinearOrder V] [Fintype V] {n : V → Type*} [∀ x, LinearOrder (n x)]
  {M : Type*}

/-- A physical mode of the ket, `b = false`, or of the bra, `b = true`. -/
def sideMode (b : Bool) (x : V) (i : n x) :
    Mode (fun x ↦ Doubled (n x)) (fun _ : E ↦ M) (fun _ : E ↦ M) :=
  .inl ⟨x, side b i⟩

/-- The occupied modes of the ket or of the bra at a vertex. -/
def sideModes (b : Bool) (A : ∀ x, Finset (n x)) (x : V) :
    List (Mode (fun x ↦ Doubled (n x)) (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  ((A x).sort (· ≤ ·)).map (sideMode b x)

variable [LinearOrder E] [LinearOrder M]

variable (E M) in
/-- **The vector `(c†)^A (d†)^B |0⟩` of the matrix unit `|A⟩⟨B|`**: first all modes of the ket, in
the order of the vertices, then all modes of the bra. The virtual modes are empty. -/
def doubledState (A B : ∀ x, Finset (n x)) :
    Fock (Mode (fun x ↦ Doubled (n x)) (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  createList ((Finset.univ.sort (· ≤ ·) : List V).flatMap (sideModes false A) ++
    (Finset.univ.sort (· ≤ ·) : List V).flatMap (sideModes true B)) 1

omit [Fintype V] in
/-- The sign of the reordering for a list of vertices. -/
theorem createList_flatMap_append {K : Type*} [DecidableEq K] (a b : V → List K) :
    ∀ L : List V, L.Pairwise (· < ·) →
      createList (L.flatMap a ++ L.flatMap b) =
        paritySign (∑ v ∈ L.toFinset, ∑ w ∈ L.toFinset,
          if v < w then ((b v).length : ZMod 2) * (a w).length else 0) •
            createList (L.flatMap fun x ↦ a x ++ b x)
  | [], _ => by simp
  | v :: L, hL => by
    rw [List.pairwise_cons] at hL
    have hv : v ∉ L.toFinset := fun h ↦ lt_irrefl _ (hL.1 v (List.mem_toFinset.1 h))
    have h1 : createList (L.flatMap a) * createList (b v) =
        paritySign (((b v).length : ZMod 2) * (L.flatMap a).length) •
          (createList (b v) * createList (L.flatMap a)) := by
      rw [createList_mul_createList, mul_comm ((L.flatMap a).length : ZMod 2)]
    have h2 : ((L.flatMap a).length : ZMod 2) = ∑ w ∈ L.toFinset, ((a w).length : ZMod 2) := by
      rw [List.length_flatMap, Nat.cast_list_sum, List.map_map,
        List.sum_toFinset _ (hL.2.imp fun h ↦ h.ne)]
      rfl
    have h3 : (∑ v' ∈ (v :: L).toFinset, ∑ w ∈ (v :: L).toFinset,
        if v' < w then ((b v').length : ZMod 2) * (a w).length else 0) =
          ((b v).length : ZMod 2) * (L.flatMap a).length + ∑ v' ∈ L.toFinset, ∑ w ∈ L.toFinset,
            if v' < w then ((b v').length : ZMod 2) * (a w).length else 0 := by
      rw [List.toFinset_cons, Finset.sum_insert hv, Finset.sum_insert hv,
        ite_eq_right (lt_irrefl v), zero_add, h2, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun w hw ↦ ite_eq_left (hL.1 w (List.mem_toFinset.1 hw))
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.sum_insert hv, ite_eq_right (lt_asymm (hL.1 w (List.mem_toFinset.1 hw))),
          zero_add]
    have ih := createList_flatMap_append a b L hL.2
    rw [createList_append] at ih
    rw [h3, paritySign_add, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      createList_append, createList_append, createList_append, createList_append,
      createList_append, mul_assoc, ← mul_assoc (createList (L.flatMap a)), h1, smul_mul_assoc,
      mul_smul_comm, mul_assoc (createList (b v)), ih, mul_smul_comm, mul_smul_comm, smul_smul,
      mul_assoc]

/-- **The sign between "ket, then bra" and "vertex by vertex".** -/
theorem doubledState_eq (A B : ∀ x, Finset (n x)) :
    doubledState E M A B =
      paritySign (crossParity (fun x ↦ ((B x).card : ZMod 2)) fun x ↦ ((A x).card : ZMod 2)) •
        occupiedState E M fun x ↦ ketBra (A x) (B x) := by
  have h1 := createList_flatMap_append (sideModes (E := E) (M := M) false A)
    (sideModes (E := E) (M := M) true B) (Finset.univ.sort (· ≤ ·))
    (Finset.sortedLT_sort Finset.univ).pairwise
  rw [Finset.sort_toFinset] at h1
  rw [doubledState, h1, LinearMap.smul_apply, occupiedState, allPhysical]
  congr 2
  · unfold crossParity
    simp [sideModes]
  · congr 1
    refine List.flatMap_congr fun x _ ↦ ?_
    rw [vertexPhysical, sort_ketBra, List.map_append, List.map_map, List.map_map]
    rfl

end Vector

/-! ### Networks of density matrices -/

section Density

variable {V E : Type*} [LinearOrder V] [LinearOrder E] [Fintype E] {n : V → Type*}
  {M : Type*} {Λ : Lattice V E} {β : E → Type*}

omit [LinearOrder E] in
/-- The parity at a vertex depends on the links there only. -/
theorem endParity_congr {p p' : E → ZMod 2} {v : V}
    (h : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p e = p' e) : Λ.endParity p v = Λ.endParity p' v :=
  Finset.sum_congr rfl fun a _ ↦ by
    split_ifs with h1
    · obtain ⟨e, b⟩ := a
      cases b
      exacts [h e (.inl h1), h e (.inr h1)]
    · rfl

variable (Λ) in
open scoped Classical in
/-- A function of the states of all bonds, as a function of those at the vertex `x`. -/
def atVertex (x : V) (F : (∀ e, β e) → ℂ)
    (α : ∀ a : {a : E × Bool // Λ.endVertex a = x}, β a.val.1) : ℂ :=
  if h : ∃ α' : ∀ e, β e, (fun a : {a : E × Bool // Λ.endVertex a = x} ↦ α' a.val.1) = α then
    F h.choose else 0

omit [LinearOrder V] [LinearOrder E] [Fintype E] in
theorem atVertex_apply {x : V} {F : (∀ e, β e) → ℂ}
    (hF : ∀ α α' : ∀ e, β e, (∀ e, Λ.src e = x ∨ Λ.dst e = x → α e = α' e) → F α = F α')
    (α : ∀ e, β e) : atVertex Λ x F (fun a ↦ α a.val.1) = F α := by
  have h : ∃ α' : ∀ e, β e, (fun a : {a : E × Bool // Λ.endVertex a = x} ↦ α' a.val.1) =
      fun a : {a : E × Bool // Λ.endVertex a = x} ↦ α a.val.1 := ⟨α, rfl⟩
  rw [atVertex, dite_eq_left h]
  refine hF _ _ fun e he ↦ ?_
  rcases he with he | he
  · exact congrFun h.choose_spec ⟨(e, false), he⟩
  · exact congrFun h.choose_spec ⟨(e, true), he⟩

variable (Λ) in
/-- The number at a vertex with the local signs. The parities of the link `e` are `p_e` for the ket
and `p'_e` for the bra. -/
def densityWeight (x₀ : V) (p p' : ∀ e, β e → ZMod 2)
    (t : ∀ x, Finset (n x) → Finset (n x) → (∀ e, β e) → ℂ) (x : V) (A B : Finset (n x))
    (α : ∀ e, β e) : ℂ :=
  paritySign (Λ.doubledParity (fun e ↦ p e (α e)) (fun e ↦ p' e (α e)) x) *
    (if x = x₀ then paritySign (((A.card : ZMod 2) + Λ.endParity (fun e ↦ p e (α e)) x) *
      Λ.endParity (fun e ↦ p' e (α e)) x) else 1) * t x A B α

variable (Λ) in
/-- **The tensors of numbers of the fermionic network of a density matrix.** -/
def densityTensor (x₀ : V) (p p' : ∀ e, β e → ZMod 2)
    (t : ∀ x, Finset (n x) → Finset (n x) → (∀ e, β e) → ℂ) :
    BondTensor Λ (fun x ↦ Doubled (n x)) β := fun x S ↦
  atVertex Λ x (densityWeight Λ x₀ p p' t x ((ketBraEquiv (n x)).symm S).1
    ((ketBraEquiv (n x)).symm S).2)

/-- The tensor of a vertex depends on the numbers at this vertex only. -/
theorem densityTensor_congr {x₀ : V} {p p' : ∀ e, β e → ZMod 2}
    {t t' : ∀ x, Finset (n x) → Finset (n x) → (∀ e, β e) → ℂ} {x : V} (h : t x = t' x) :
    densityTensor Λ x₀ p p' t x = densityTensor Λ x₀ p p' t' x := by
  funext S
  unfold densityTensor
  congr 1
  funext α
  rw [densityWeight, densityWeight, h]

theorem densityTensor_ketBra {x₀ : V} {p p' : ∀ e, β e → ZMod 2}
    {t : ∀ x, Finset (n x) → Finset (n x) → (∀ e, β e) → ℂ}
    (ht : ∀ x A B α α', (∀ e, Λ.src e = x ∨ Λ.dst e = x → α e = α' e) → t x A B α = t x A B α')
    (x : V) (A B : Finset (n x)) (α : ∀ e, β e) :
    densityTensor Λ x₀ p p' t x (ketBra A B) (fun a ↦ α a.val.1) =
      densityWeight Λ x₀ p p' t x A B α := by
  rw [densityTensor, ← ketBraEquiv_apply, Equiv.symm_apply_apply]
  refine atVertex_apply (fun α α' h ↦ ?_) α
  have h1 : ∀ e, Λ.src e = x ∨ Λ.dst e = x → p e (α e) = p e (α' e) := fun e he ↦ by rw [h e he]
  have h2 : ∀ e, Λ.src e = x ∨ Λ.dst e = x → p' e (α e) = p' e (α' e) := fun e he ↦ by
    rw [h e he]
  rw [densityWeight, densityWeight, doubledParity_congr h1 h2, endParity_congr h1,
    endParity_congr h2, ht x A B α α' h]

variable [Fintype V] [∀ x, LinearOrder (n x)] [∀ x, Fintype (n x)] [LinearOrder M] [Fintype M]
  [∀ e, Fintype (β e)]

omit [LinearOrder E] [LinearOrder M] [Fintype M] [∀ e, Fintype (β e)] [∀ x, Fintype (n x)]
  [∀ x, LinearOrder (n x)] in
/-- The Gauss law of the doubled network: it holds at all vertices if and only if the numbers of the
fermions of the ket and of the bra have the same parity. -/
theorem forall_card_ketBra_iff {x₀ : V} {p p' : E → ZMod 2} {A B : ∀ x, Finset (n x)}
    (h : ∀ x ≠ x₀, ((A x).card : ZMod 2) = Λ.endParity p x ∧
      ((B x).card : ZMod 2) = Λ.endParity p' x) :
    (∀ x, ((ketBra (A x) (B x)).card : ZMod 2) = Λ.endParity (fun e ↦ p e + p' e) x) ↔
      ∑ x, ((A x).card : ZMod 2) = ∑ x, ((B x).card : ZMod 2) := by
  have hadd : ∀ x, Λ.endParity (fun e ↦ p e + p' e) x = Λ.endParity p x + Λ.endParity p' x :=
    fun x ↦ by
      unfold endParity
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have h1 : ∀ x, ((ketBra (A x) (B x)).card : ZMod 2) = (A x).card + (B x).card := fun x ↦ by
    rw [card_ketBra, Nat.cast_add]
  simp_rw [h1, hadd]
  have h2 := Λ.sum_endParity p
  have h3 := Λ.sum_endParity p'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h2 h3
  have h4 : ∑ x, ((A x).card : ZMod 2) = (A x₀).card + Λ.endParity p x₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
      Finset.sum_congr rfl fun x hx ↦ (h x (Finset.ne_of_mem_erase hx)).1]
    linear_combination h2 - CharTwo.add_self_eq_zero (Λ.endParity p x₀)
  have h5 : ∑ x, ((B x).card : ZMod 2) = (B x₀).card + Λ.endParity p' x₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
      Finset.sum_congr rfl fun x hx ↦ (h x (Finset.ne_of_mem_erase hx)).2]
    linear_combination h3 - CharTwo.add_self_eq_zero (Λ.endParity p' x₀)
  rw [h4, h5]
  constructor
  · intro h6
    linear_combination h6 x₀ + CharTwo.add_self_eq_zero (Λ.endParity p x₀) -
      CharTwo.add_self_eq_zero ((B x₀).card : ZMod 2)
  · intro h6 x
    by_cases hx : x = x₀
    · subst hx
      linear_combination h6 + CharTwo.add_self_eq_zero ((B x).card : ZMod 2) -
        CharTwo.add_self_eq_zero (Λ.endParity p x)
    · rw [(h x hx).1, (h x hx).2]

/-- **A network of numbers with two parities at every link, with the signs `W` of the ket and of
the bra, is the contraction of even fermionic operators.** Let

`ρ(A, B) = Σ_α W(p(α)) W(p'(α)) ∏_x t_x(A_x, B_x, α)`,

where the number `t_x` depends on the states `α_e` of the bonds at `x` only, and is even for the
ket and for the bra at every vertex but the last one, `x₀`. The state of the fermionic network with
the tensors `LGT.FermionicPEPS.densityTensor` is `Σ ρ(A, B) (c†)^A (d†)^B |0⟩`, summed over the
pairs with the same parity of the numbers of the fermions. -/
theorem projectedState_densityTensor {enc : ∀ e, β e ↪ Finset M} {x₀ : V}
    (hx₀ : ∀ x, x ≤ x₀) {p p' : ∀ e, β e → ZMod 2}
    (henc : ∀ e α, ((enc e α).card : ZMod 2) = p e α + p' e α)
    {t : ∀ x, Finset (n x) → Finset (n x) → (∀ e, β e) → ℂ}
    (ht : ∀ x A B α α', (∀ e, Λ.src e = x ∨ Λ.dst e = x → α e = α' e) → t x A B α = t x A B α')
    (heven : ∀ (A B : ∀ x, Finset (n x)) (α : ∀ e, β e), (∀ x, t x (A x) (B x) α ≠ 0) →
      ∀ x ≠ x₀, ((A x).card : ZMod 2) = Λ.endParity (fun e ↦ p e (α e)) x ∧
        ((B x).card : ZMod 2) = Λ.endParity (fun e ↦ p' e (α e)) x) :
    (ofTensors (bondFermionTensor Λ enc (densityTensor Λ x₀ p p' t))
        (isEvenTensor_bondFermionTensor _)).projectedState 1 =
      ∑ A : ∀ x, Finset (n x), ∑ B : ∀ x, Finset (n x),
        (if ∑ x, ((A x).card : ZMod 2) = ∑ x, ((B x).card : ZMod 2) then ∑ α : ∀ e, β e,
          ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e (α e))) *
            ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p' e (α e))) *
              ∏ x, t x (A x) (B x) α else 0) • doubledState E M A B := by
  classical
  rw [projectedState_bondFermionTensor, ← Finset.sum_product', Finset.univ_product_univ]
  symm
  refine Finset.sum_nbij' (fun AB x ↦ ketBra (AB.1 x) (AB.2 x))
    (fun S ↦ (fun x ↦ ((ketBraEquiv (n x)).symm (S x)).1,
      fun x ↦ ((ketBraEquiv (n x)).symm (S x)).2))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) (fun AB _ ↦ ?_) (fun S _ ↦ ?_)
    fun AB _ ↦ ?_
  · have h1 : ∀ x, (ketBraEquiv (n x)).symm (ketBra (AB.1 x) (AB.2 x)) = (AB.1 x, AB.2 x) :=
      fun x ↦ by rw [← ketBraEquiv_apply, Equiv.symm_apply_apply]
    simp only [h1]
  · funext x
    exact (ketBraEquiv (n x)).apply_symm_apply (S x)
  · obtain ⟨A, B⟩ := AB
    dsimp only
    rw [doubledState_eq, smul_smul, ite_mul, zero_mul, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (∀ e, β e))), ← Finset.sum_ite_irrel]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [densityTensor_ketBra ht, henc]
    by_cases h0 : ∀ x, t x (A x) (B x) α ≠ 0
    · have h1 := heven A B α h0
      rw [if_congr (forall_card_ketBra_iff h1) rfl rfl]
      split_ifs with h2
      · have h3 := Λ.pairSignValue_mul_pairSignValue (fun e ↦ p e (α e)) fun e ↦ p' e (α e)
        have h4 := Λ.crossParity_eq_of_top hx₀ (fun x hx ↦ (h1 x hx).1) fun x hx ↦ (h1 x hx).2
        simp only [densityWeight, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
          ite_true]
        rw [h3, h4, paritySign_add]
        set u := paritySign (crossParity (Λ.endParity fun e ↦ p' e (α e))
          (Λ.endParity fun e ↦ p e (α e))) with hu
        have h5 : u * u = 1 := paritySign_mul_self _
        simp only [Pi.add_apply]
        linear_combination (ManyBody.pairSignValue Λ.interlacedPairs
          (fun e ↦ paritySign (p e (α e) + p' e (α e))) *
            (∏ v, paritySign (Λ.doubledParity (fun e ↦ p e (α e)) (fun e ↦ p' e (α e)) v)) *
              (∏ x, t x (A x) (B x) α) * paritySign ((((A x₀).card : ZMod 2) +
                Λ.endParity (fun e ↦ p e (α e)) x₀) * Λ.endParity (fun e ↦ p' e (α e)) x₀)) * h5
      · exact Finset.sum_const_zero.symm
    · push Not at h0
      obtain ⟨x, hx⟩ := h0
      have h1 : ∏ x, t x (A x) (B x) α = 0 := Finset.prod_eq_zero (Finset.mem_univ x) hx
      have h2 : ∏ x, densityWeight Λ x₀ p p' t x (A x) (B x) α = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by rw [densityWeight, hx, mul_zero])
      rw [h1, h2]
      simp

end Density

end FermionicPEPS

end LGT

end
