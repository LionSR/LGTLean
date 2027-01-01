/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ContractionSign
import LGTLean.Realization.FermionCreationList
import LGTLean.States.PEPS.Fermionic.Defs

/-!
# Fermionic projected entangled pair states from tensors of numbers

A fermionic projected entangled pair state (`LGT.FermionicPEPS`) is given by even operators at the
vertices and on the links. Here these operators are made from tensors of numbers. Every link carries
virtual modes `M` at each of its two ends. The tensor of the vertex `x` is a function
`C x s B` of the occupied physical modes `s` and of the occupied virtual modes `B a` at the ends
`a` of links at `x`. It is **even**: it vanishes if the number of all these modes is odd. The
operator of the vertex is `Σ C x s B ∏ c†`, and the operator of a link is the pairing
`Σ_A (∏_{A} c†_out ∏_{A} c†_in)†` with the same modes occupied at both ends, followed by the
projection on empty virtual modes.

* `LGT.FermionicPEPS.projectedState_ofTensors`: **the state is the sum over the virtual modes of the
  products of the tensors, with the sign of the interlaced pairs of links** in the order of the
  vertices, and a sign for each vertex that depends on the parities of the links at this vertex
  only. The physical modes are created in the order of the vertices.

So a fermionic network is the network of the same numbers without fermions, times the sign `W` of
`LGTLean/Gauge/SignDressing.lean` and local signs. The sum on the right-hand side refers to an order
of the vertices; the network does not.
-/

noncomputable section

namespace LGT

open FermionFock LGT.Lattice

namespace FermionicPEPS

/-! ### Products over lists -/

/-- The product over a list of sums is the sum of the products. -/
theorem list_prod_map_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [Ring R]
    [Algebra ℂ R] {L : List ι} (hL : L.Nodup) (hmem : ∀ i, i ∈ L) (t : ∀ i, Finset (K i))
    (f : ∀ i, K i → R) : (L.map fun i ↦ ∑ k ∈ t i, f i k).prod =
      ∑ κ ∈ Fintype.piFinset t, (L.map fun i ↦ f i (κ i)).prod := by
  set F := (MultilinearMap.mkPiAlgebraFin ℂ L.length R).domDomCongr
    (hL.getEquivOfForallMemList L hmem) with hF
  have h : ∀ m : ι → R, F m = (L.map m).prod := fun m ↦ by
    rw [hF, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
    congr 1
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [← h, MultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun κ _ ↦ h _

theorem list_prod_map_smul {ι R : Type*} [Ring R] [Algebra ℂ R] (y : ι → ℂ) (x : ι → R) :
    ∀ L : List ι, (L.map fun i ↦ y i • x i).prod = (L.map y).prod • (L.map x).prod
  | [] => by simp
  | i :: L => by
    simp only [List.map_cons, List.prod_cons]
    rw [list_prod_map_smul y x L, smul_mul_smul_comm]

/-- **Fermionic projected entangled pair states without a symmetry**, with the same virtual modes
`M` at every end of a link: the group of `LGT.FermionicPEPS` is the trivial one. -/
abbrev FermionicNetwork {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Λ : Lattice V E) (n : V → Type*) [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] (M : Type*)
    [Fintype M] [DecidableEq M] : Type _ :=
  FermionicPEPS (G := Unit) Λ (fun x ↦ (1 : Unit →* Matrix (n x) (n x) ℂ))
    (fun _ ↦ (1 : Unit →* Matrix M M ℂ)) fun _ ↦ (1 : Unit →* Matrix M M ℂ)

variable {V E : Type*} [LinearOrder V] [LinearOrder E] {n : V → Type*} [∀ x, LinearOrder (n x)]
  {M : Type*} [LinearOrder M]

/-! ### The modes at the ends of the links -/

/-- The virtual mode `i` at an end of a link. -/
def endMode (a : E × Bool) (i : M) : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M) :=
  if a.2 then .inr (.inr ⟨a.1, i⟩) else .inr (.inl ⟨a.1, i⟩)

variable (n) in
/-- The occupied virtual modes at an end of a link. -/
def endModes (a : E × Bool) (B : Finset M) : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  (B.sort (· ≤ ·)).map (endMode a)

variable (E M) in
/-- The occupied physical modes at a vertex. -/
def vertexPhysical (x : V) (s : Finset (n x)) : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  (s.sort (· ≤ ·)).map fun i ↦ .inl ⟨x, i⟩

/-- The occupied modes of a block. -/
def blockModes (S : ∀ x, Finset (n x)) (B : E × Bool → Finset M) :
    Block V E → List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  Sum.elim (fun x ↦ vertexPhysical E M x (S x)) fun a ↦ endModes n a (B a)

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem endMode_mem_linkModes {a : E × Bool} {m : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)}
    {B : Finset M} (h : m ∈ endModes n a B) : m ∈ linkModes a.1 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem endMode_mem_vertexModes (Λ : Lattice V E) {a : E × Bool}
    {m : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)} {B : Finset M} (h : m ∈ endModes n a B) :
    m ∈ vertexModes Λ (Λ.endVertex a) := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] [LinearOrder M] in
theorem endMode_injective (a : E × Bool) :
    Function.Injective (endMode (n := n) (M := M) a) := by
  obtain ⟨e, b⟩ := a
  intro i j h
  cases b <;> simpa [endMode] using h

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem mem_endModes {a : E × Bool} {i : M} {B : Finset M} :
    endMode a i ∈ endModes n a B ↔ i ∈ B := by
  rw [endModes, List.mem_map_of_injective (endMode_injective a), Finset.mem_sort]

variable (n) in
/-- The occupied virtual modes of a link, at both ends. -/
def pairModes (e : E) (A B : Finset M) : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  endModes n (e, false) A ++ endModes n (e, true) B

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem mem_linkModes_of_mem_pairModes {e : E} {A B : Finset M}
    {m : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)} (h : m ∈ pairModes n e A B) : m ∈ linkModes e :=
  (List.mem_append.1 h).elim (fun h ↦ endMode_mem_linkModes h) fun h ↦ endMode_mem_linkModes h

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem nodup_pairModes (e : E) (A B : Finset M) : (pairModes n e A B).Nodup := by
  refine List.nodup_append.2 ⟨(Finset.sort_nodup _ _).map (endMode_injective _),
    (Finset.sort_nodup _ _).map (endMode_injective _), ?_⟩
  intro x hx y hy h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  simp [endMode] at h

omit [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem pairModes_congr_iff {e : E} {A B A' B' : Finset M} :
    (∀ m, m ∈ pairModes n e A B ↔ m ∈ pairModes n e A' B') ↔ A = A' ∧ B = B' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have h1 : ∀ i C, endMode (n := n) (M := M) (e, false) i ∉ endModes n (e, true) C :=
    fun i C h' ↦ by
      obtain ⟨j, -, h''⟩ := List.mem_map.1 h'
      simp [endMode] at h''
  have h2 : ∀ i C, endMode (n := n) (M := M) (e, true) i ∉ endModes n (e, false) C :=
    fun i C h' ↦ by
      obtain ⟨j, -, h''⟩ := List.mem_map.1 h'
      simp [endMode] at h''
  constructor
  · ext i
    simpa [pairModes, mem_endModes, h1] using h (endMode (e, false) i)
  · ext i
    simpa [pairModes, mem_endModes, h2] using h (endMode (e, true) i)

/-! ### The operators -/

section Operators

variable [Fintype M]

variable (n M) in
/-- **The pairing of the virtual modes of a link**: `Σ_A (∏_A c†_out ∏_A c†_in)†`. -/
def pairing (e : E) : Module.End ℂ (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) :=
  ∑ A : Finset M, destroyList (pairModes n e A A)

omit [LinearOrder M] [Fintype M] in
theorem two_mul_cast (k : ℕ) : ((k + k : ℕ) : ZMod 2) = 0 := by
  rw [Nat.cast_add]
  exact CharTwo.add_self_eq_zero _

omit [Fintype M] [LinearOrder E] [LinearOrder V] [∀ x, LinearOrder (n x)] in
theorem length_pairModes (e : E) (A B : Finset M) :
    (pairModes n e A B).length = A.card + B.card := by
  rw [pairModes, List.length_append, endModes, endModes, List.length_map, List.length_map,
    Finset.length_sort, Finset.length_sort]

theorem pairing_mem (e : E) : pairing n M e ∈ evenModeAlgebra (linkModes e) := by
  refine sum_mem fun A _ ↦ destroyList_mem_even (fun _ h ↦ mem_linkModes_of_mem_pairModes h) ?_
  rw [length_pairModes, two_mul_cast]

variable (Λ : Lattice V E)

/-- The part of the occupied virtual modes at a vertex. -/
def restrictEnds (B : E × Bool → Finset M) (x : V) (a : E × Bool) : Finset M :=
  if Λ.endVertex a = x then B a else ∅

variable [Fintype E]

/-- The virtual modes at a vertex. -/
def endsAt (x : V) : Finset (E × Bool → Finset M) :=
  Fintype.piFinset fun a ↦ if Λ.endVertex a = x then Finset.univ else {∅}

/-- The occupied modes at a vertex, the physical ones first. -/
def tensorModes (x : V) (s : Finset (n x)) (B : E × Bool → Finset M) :
    List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  vertexPhysical E M x s ++
    ((endList E).filter fun a ↦ Λ.endVertex a = x).flatMap fun a ↦ endModes n a (B a)

variable [∀ x, Fintype (n x)]

/-- **The operator of a vertex** with the tensor `C`. -/
def tensorOp (C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ) (x : V) :
    Module.End ℂ (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) :=
  ∑ k ∈ (Finset.univ : Finset (Finset (n x))) ×ˢ endsAt Λ x,
    C x k.1 k.2 • createList (tensorModes Λ x k.1 k.2)

/-- **An even tensor**: it vanishes if the number of the occupied modes at the vertex is odd. -/
def IsEvenTensor (C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ) : Prop :=
  ∀ x s B, C x s B ≠ 0 →
    (s.card : ZMod 2) = ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0

variable {Λ}

omit [Fintype M] [∀ x, Fintype (n x)] in
theorem mem_vertexModes_of_mem_tensorModes {x : V} {s : Finset (n x)} {B : E × Bool → Finset M}
    {m : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)} (h : m ∈ tensorModes Λ x s B) :
    m ∈ vertexModes Λ x := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    rfl
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    have h1 : Λ.endVertex a = x := of_decide_eq_true (List.mem_filter.1 ha).2
    exact h1 ▸ endMode_mem_vertexModes Λ h

omit [LinearOrder V] [Fintype E] [Fintype M] [∀ x, Fintype (n x)] in
theorem nodup_endList [Fintype E] : (endList E).Nodup :=
  pairwise_endList.imp fun {a b} h h' ↦ by
    subst h'
    exact h.elim (lt_irrefl _) fun h ↦ lt_irrefl _ h.2

omit [Fintype M] [∀ x, Fintype (n x)] in
theorem length_tensorModes (x : V) (s : Finset (n x)) (B : E × Bool → Finset M) :
    ((tensorModes Λ x s B).length : ZMod 2) =
      s.card + ∑ a, if Λ.endVertex a = x then ((B a).card : ZMod 2) else 0 := by
  rw [tensorModes, List.length_append, Nat.cast_add, vertexPhysical, List.length_map,
    Finset.length_sort, List.length_flatMap, Nat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ (nodup_endList.filter _), List.toFinset_filter,
    Finset.eq_univ_of_forall fun a ↦ List.mem_toFinset.2 (mem_endList a), Finset.sum_filter]
  simp [endModes, Finset.length_sort]

theorem tensorOp_mem {C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ}
    (hC : IsEvenTensor Λ C) (x : V) : tensorOp Λ C x ∈ evenModeAlgebra (vertexModes Λ x) := by
  refine sum_mem fun k _ ↦ ?_
  by_cases h : C x k.1 k.2 = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · refine Subalgebra.smul_mem _ (createList_mem_even
      (fun _ h ↦ mem_vertexModes_of_mem_tensorModes h) ?_) _
    rw [length_tensorModes, hC x _ _ h]
    exact CharTwo.add_self_eq_zero _

variable [Fintype V]

/-- **The fermionic projected entangled pair state of an even tensor.** -/
def ofTensors (C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ) (hC : IsEvenTensor Λ C) :
    FermionicNetwork Λ n M where
  A := tensorOp Λ C
  A_mem := tensorOp_mem hC
  A_invariant x g := by
    rw [show g = 1 from rfl, virtualGauge_one]
    exact Commute.one_left _
  ω := pairing n M
  ω_mem := pairing_mem
  ω_mul_linkAct e g := by
    have h : linkAct (n := n) (fun _ : E ↦ (1 : Unit →* Matrix M M ℂ))
        (fun _ : E ↦ (1 : Unit →* Matrix M M ℂ)) e g = 1 := by
      rw [linkAct, ← map_one modeAct]
      congr 1
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp
    rw [h, mul_one]

/-! ### The contraction -/

/-- The contraction of one link. -/
theorem emptyProj_pairing_createList {e : E} {A B : Finset M}
    {w : Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))} (hw : emptyProj (linkModes e) w = w) :
    emptyProj (linkModes e) (pairing n M e (createList (pairModes n e A B) w)) =
      if A = B then w else 0 := by
  have hc : ∀ a ∈ linkModes (n := n) (r := fun _ : E ↦ M) (s := fun _ : E ↦ M) e, c a w = 0 :=
    fun a ha ↦ by
      rw [← hw, ← mul_apply_eq_comp, c_mul_emptyProj ha, LinearMap.zero_apply]
  rw [pairing, LinearMap.sum_apply, map_sum]
  have h1 : ∀ A', ¬(A' = A ∧ A' = B) → emptyProj (linkModes e)
      (destroyList (pairModes n e A' A') (createList (pairModes n e A B) w)) = 0 := fun A' h ↦
    emptyProj_destroyList_createList_eq_zero
      (fun a ha ↦ hc a (mem_linkModes_of_mem_pairModes ha))
      (fun a ha ↦ mem_linkModes_of_mem_pairModes ha) (mt pairModes_congr_iff.1 h)
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single A (fun A' _ h ↦ h1 A' fun h' ↦ h h'.1) (by simp),
      destroyList_createList_self (nodup_pairModes _ _ _) fun a ha ↦
        hc a (mem_linkModes_of_mem_pairModes ha), hw]
  · exact Finset.sum_eq_zero fun A' _ ↦ h1 A' fun h' ↦ h (h'.1.symm.trans h'.2)

/-- The contraction of the links of a list. -/
theorem list_prod_pairing_createList {A B : E → Finset M}
    {w : Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))} :
    ∀ L : List E, L.Nodup → (∀ e ∈ L, emptyProj (linkModes e) w = w) →
      ((L.map fun e ↦ emptyProj (linkModes e) * pairing n M e).prod :
        Module.End ℂ (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))))
        ((L.map fun e ↦ createList (pairModes n e (A e) (B e))).prod w) =
          if ∀ e ∈ L, A e = B e then w else 0
  | [], _, _ => by simp
  | e :: L, hL, hw => by
    rw [List.nodup_cons] at hL
    have h1 : Commute (L.map fun e ↦ emptyProj (linkModes e) * pairing n M e).prod
        (createList (pairModes n e (A e) (B e))) := by
      refine Commute.list_prod_left _ _ fun x hx ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      refine commute_of_mem_evenModeAlgebra (disjoint_linkModes fun h : e' = e ↦ hL.1 (h ▸ he'))
        (mul_mem (emptyProj_mem_evenModeAlgebra _) (pairing_mem e'))
        (createList_mem fun _ h ↦ mem_linkModes_of_mem_pairModes h)
    have h2 := DFunLike.congr_fun h1.eq
      ((L.map fun e ↦ createList (pairModes n e (A e) (B e))).prod w)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, list_prod_pairing_createList L hL.2 fun e' he' ↦
      hw e' (List.mem_cons_of_mem _ he')] at h2
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, h2]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases h3 : ∀ e ∈ L, A e = B e
    · rw [ite_eq_left h3, emptyProj_pairing_createList (hw e List.mem_cons_self)]
      by_cases h4 : A e = B e
      · rw [ite_eq_left h4, ite_eq_left ⟨h4, h3⟩]
      · rw [ite_eq_right h4, ite_eq_right fun h ↦ h4 h.1]
    · rw [ite_eq_right h3, map_zero, map_zero, map_zero, ite_eq_right fun h ↦ h3 h.2]

theorem emptyProj_virtualModes_mul (ω : E → Module.End ℂ
    (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))))
    (hω : ∀ e, ω e ∈ evenModeAlgebra (linkModes e)) :
    ∀ L : List E, L.Nodup →
      emptyProj {m | ∃ e ∈ L, m ∈ linkModes e} * (L.map ω).prod =
        (L.map fun e ↦ emptyProj (linkModes e) * ω e).prod
  | [], _ => by
    have h : emptyProj ({m | ∃ e ∈ ([] : List E), m ∈ linkModes e} :
        Set (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) = 1 := by
      have h1 : ({m | ∃ e ∈ ([] : List E), m ∈ linkModes e} :
        Set (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) = ∅ := by simp
      rw [h1, emptyProj, offDiag, Set.compl_empty, Set.indicator_univ]
      exact secondQ_one
    rw [h]
    rfl
  | e :: L, hL => by
    rw [List.nodup_cons] at hL
    have h : ({m | ∃ e' ∈ e :: L, m ∈ linkModes e'} :
        Set (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) =
          linkModes e ∪ {m | ∃ e ∈ L, m ∈ linkModes e} := by
      ext m
      simp
    have h1 : Commute (ω e) (emptyProj {m | ∃ e ∈ L, m ∈ linkModes e}) := by
      refine commute_of_mem_evenModeAlgebra (S := linkModes e) ?_ (hω e)
        (mem_evenModeAlgebra_iff.1 (emptyProj_mem_evenModeAlgebra _)).1
      refine Set.disjoint_left.2 fun m h1 ⟨e', he', h2⟩ ↦ ?_
      exact Set.disjoint_left.1 (disjoint_linkModes fun h : e = e' ↦ hL.1 (h ▸ he')) h1 h2
    rw [h, ← emptyProj_mul_emptyProj, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      ← emptyProj_virtualModes_mul ω hω L hL.2, mul_assoc, mul_assoc, ← mul_assoc _ (ω e),
      ← h1.eq, mul_assoc]

/-! ### The state -/

theorem noncommProd_univ_eq {ι R : Type*} [Fintype ι] [LinearOrder ι] [Monoid R] (f : ι → R)
    (h : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute f)) :
    Finset.univ.noncommProd f h = ((Finset.univ.sort (· ≤ ·)).map f).prod := by
  have h1 : (Finset.univ.sort (· ≤ ·) : List ι).toFinset = Finset.univ := Finset.sort_toFinset _ _
  rw [← Finset.noncommProd_toFinset _ f (fun a _ b _ hab ↦ h (by simp) (by simp) hab)
    (Finset.sort_nodup _ _)]
  exact Finset.noncommProd_congr h1.symm (fun _ _ ↦ rfl) _

/-- The occupied physical modes of all vertices, in the order of the vertices. -/
def allPhysical (S : ∀ x, Finset (n x)) : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  (Finset.univ.sort (· ≤ ·) : List V).flatMap fun x ↦ vertexPhysical E M x (S x)

variable (E M) in
/-- **The state with the occupied physical modes `S`**: the creation operators act in the order of
the vertices, and in the order of the modes at each vertex, on the vacuum. The virtual modes are
empty. -/
def occupiedState (S : ∀ x, Finset (n x)) : Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
  createList (allPhysical S) 1

omit [LinearOrder E] [Fintype M] [Fintype E] [∀ x, Fintype (n x)] [LinearOrder M] in
theorem mem_range_of_mem_allPhysical {S : ∀ x, Finset (n x)}
    {m : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)} (h : m ∈ allPhysical S) :
    m ∈ Set.range (Sum.inl : (Σ x, n x) → Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) := by
  obtain ⟨x, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

/-- The virtual modes of an occupied state are empty. -/
theorem emptyProj_occupiedState (S : ∀ x, Finset (n x)) (e : E) :
    emptyProj (linkModes e) (occupiedState E M S) = occupiedState E M S := by
  have h : Commute (emptyProj (linkModes e))
      (createList (allPhysical (E := E) (M := M) S)) := by
    refine commute_of_mem_evenModeAlgebra ?_ (emptyProj_mem_evenModeAlgebra _)
      (createList_mem fun _ h ↦ mem_range_of_mem_allPhysical h)
    refine Set.disjoint_left.2 ?_
    rintro _ h ⟨i, rfl⟩
    simp [linkModes, modeLink] at h
  have h1 := DFunLike.congr_fun h.eq 1
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, emptyProj_vacuum] at h1

omit [Fintype M] [∀ x, Fintype (n x)] in
/-- The products of the creation operators at the vertices, in the order of the contracted
network. -/
theorem prod_createList_tensorModes (S : ∀ x, Finset (n x)) (B : E × Bool → Finset M) :
    ((Finset.univ.sort (· ≤ ·)).map fun x ↦
      createList (tensorModes Λ x (S x) (restrictEnds Λ B x))).prod =
        paritySign (reorderParity Λ.vertexOrder pairOrder
          (fun i ↦ ((blockModes S B i).length : ZMod 2)) Finset.univ) •
          (createList (allPhysical S) * ((Finset.univ.sort (· ≤ ·)).map fun e ↦
            createList (pairModes n e (B (e, false)) (B (e, true)))).prod) := by
  have h1 : (Λ.vertexList.map fun i ↦ createList (blockModes S B i)).prod =
      ((Finset.univ.sort (· ≤ ·)).map fun x ↦
        createList (tensorModes Λ x (S x) (restrictEnds Λ B x))).prod := by
    rw [← createList_flatMap, ← createList_flatMap, vertexList, List.flatMap_assoc]
    congr 1
    refine List.flatMap_congr fun x _ ↦ ?_
    rw [List.flatMap_cons, List.flatMap_map, tensorModes]
    congr 1
    refine List.flatMap_congr fun a ha ↦ ?_
    have h2 : Λ.endVertex a = x := of_decide_eq_true (List.mem_filter.1 ha).2
    rw [restrictEnds, ite_eq_left h2]
    rfl
  have h3 : ((pairList V E).map fun i ↦ createList (blockModes S B i)).prod =
      createList (allPhysical S) * ((Finset.univ.sort (· ≤ ·)).map fun e ↦
        createList (pairModes n e (B (e, false)) (B (e, true)))).prod := by
    rw [← createList_flatMap, ← createList_flatMap, pairList, List.flatMap_append,
      createList_append, List.flatMap_map, List.flatMap_map, endList, List.flatMap_assoc]
    congr 2
    refine List.flatMap_congr fun e _ ↦ ?_
    simp [blockModes, pairModes]
  rw [← h1, ← h3]
  exact Λ.prod_vertexList_eq fun i j _ ↦ createList_mul_createList _ _

/-- The contraction of all links. -/
theorem contraction_apply (S : ∀ x, Finset (n x)) (B : E × Bool → Finset M) :
    (emptyProj virtualModes * ((Finset.univ.sort (· ≤ ·)).map (pairing n M)).prod :
        Module.End ℂ (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))))
      ((createList (allPhysical S) * ((Finset.univ.sort (· ≤ ·)).map fun e ↦
        createList (pairModes n e (B (e, false)) (B (e, true)))).prod :
          Module.End ℂ (Fock (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)))) 1) =
      if ∀ e, B (e, false) = B (e, true) then occupiedState E M S else 0 := by
  have h1 : (virtualModes : Set (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))) =
      {m | ∃ e ∈ (Finset.univ.sort (· ≤ ·) : List E), m ∈ linkModes e} := by
    ext m
    rcases m with m | m | m <;> simp [virtualModes, linkModes, modeLink]
  have h2 := createList_mul_createList (allPhysical (E := E) (M := M) S)
    ((Finset.univ.sort (· ≤ ·)).flatMap fun e ↦ pairModes n e (B (e, false)) (B (e, true)))
  rw [createList_flatMap] at h2
  rw [h1, emptyProj_virtualModes_mul _ pairing_mem _ (Finset.sort_nodup _ _), h2,
    LinearMap.smul_apply, map_smul, mul_apply_eq_comp]
  change _ • _ = if _ then occupiedState E M S else 0
  have h3 := list_prod_pairing_createList (A := fun e ↦ B (e, false)) (B := fun e ↦ B (e, true))
    (w := occupiedState E M S) (Finset.univ.sort (· ≤ ·)) (Finset.sort_nodup _ _)
    fun e _ ↦ emptyProj_occupiedState S e
  rw [occupiedState] at h3 ⊢
  rw [h3]
  simp only [Finset.mem_sort, Finset.mem_univ, true_implies]
  split_ifs with h4
  · have h5 : (((Finset.univ.sort (· ≤ ·) : List E).flatMap fun e ↦
        pairModes n e (B (e, false)) (B (e, true))).length : ZMod 2) = 0 := by
      rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      rw [Function.comp_apply, length_pairModes, h4 e, two_mul_cast]
    rw [h5, mul_zero, paritySign_zero, one_smul]
  · exact smul_zero _

/-- The product of the operators of the vertices, as a sum over the occupied modes. -/
theorem prod_tensorOp (C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ) :
    ((Finset.univ.sort (· ≤ ·)).map (tensorOp Λ C)).prod =
      ∑ S : ∀ x, Finset (n x), ∑ B : E × Bool → Finset M,
        (∏ x, C x (S x) (restrictEnds Λ B x)) • ((Finset.univ.sort (· ≤ ·)).map fun x ↦
          createList (tensorModes Λ x (S x) (restrictEnds Λ B x))).prod := by
  have h1 : ∀ y : V → ℂ, ((Finset.univ.sort (· ≤ ·)).map y).prod = ∏ x, y x := fun y ↦ by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have h2 := list_prod_map_sum (Finset.sort_nodup (Finset.univ : Finset V) (· ≤ ·)) (by simp)
    (fun x ↦ (Finset.univ : Finset (Finset (n x))) ×ˢ endsAt Λ x)
    fun x k ↦ C x k.1 k.2 • createList (tensorModes Λ x k.1 k.2)
  change ((Finset.univ.sort (· ≤ ·)).map fun x ↦ tensorOp Λ C x).prod = _
  simp only [tensorOp]
  rw [h2, ← Finset.sum_product', Finset.univ_product_univ]
  simp_rw [list_prod_map_smul, h1]
  have h0 : ∀ κ ∈ Fintype.piFinset fun x ↦
      (Finset.univ : Finset (Finset (n x))) ×ˢ endsAt (M := M) Λ x,
      (fun x ↦ ((κ x).1, restrictEnds Λ (fun a ↦ (κ (Λ.endVertex a)).2 a) x)) = κ := fun κ hκ ↦ by
    funext x
    refine Prod.ext rfl (funext fun a ↦ ?_)
    have h3 := Fintype.mem_piFinset.1 (Finset.mem_product.1 (Fintype.mem_piFinset.1 hκ x)).2 a
    by_cases h : Λ.endVertex a = x
    · subst h
      simp [restrictEnds]
    · rw [ite_eq_right h, Finset.mem_singleton] at h3
      simp [restrictEnds, h, h3]
  refine Finset.sum_nbij' (fun κ ↦ (fun x ↦ (κ x).1, fun a ↦ (κ (Λ.endVertex a)).2 a))
    (fun p x ↦ (p.1 x, restrictEnds Λ p.2 x)) (fun _ _ ↦ Finset.mem_univ _) ?_ h0 ?_ ?_
  · intro p _
    refine Fintype.mem_piFinset.2 fun x ↦ Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    refine Fintype.mem_piFinset.2 fun a ↦ ?_
    by_cases h : Λ.endVertex a = x <;> simp [restrictEnds, h]
  · intro p _
    refine Prod.ext rfl (funext fun a ↦ ?_)
    simp [restrictEnds]
  · intro κ hκ
    conv_lhs => rw [← h0 κ hκ]

/-- **The contracted fermionic network.** The state of the fermionic projected entangled pair state
of an even tensor `C` is the sum over the occupied modes of the products of the numbers `C`, with
the sign `W` of the interlaced pairs of links with odd parity and a sign for each vertex that
depends on the parities of the links at this vertex only. -/
theorem projectedState_ofTensors {C : ∀ x, Finset (n x) → (E × Bool → Finset M) → ℂ}
    (hC : IsEvenTensor Λ C) :
    (ofTensors C hC).projectedState 1 =
      ∑ S : ∀ x, Finset (n x), (∑ A : E → Finset M,
        (∏ x, C x (S x) (restrictEnds Λ (fun a ↦ A a.1) x)) *
          (ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign ((A e).card : ZMod 2)) *
            ∏ x, paritySign (Λ.meetParity (fun e ↦ ((A e).card : ZMod 2)) x))) •
          occupiedState E M S := by
  rw [projectedState, backgroundState_one, ungaugedState]
  have h1 : (ofTensors C hC).linkProduct =
      ((Finset.univ.sort (· ≤ ·)).map (pairing n M)).prod := noncommProd_univ_eq _ _
  have h2 : (ofTensors C hC).vertexProduct =
      ((Finset.univ.sort (· ≤ ·)).map (tensorOp Λ C)).prod := noncommProd_univ_eq _ _
  rw [h1, h2, ← mul_apply_eq_comp, prod_tensorOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [LinearMap.sum_apply, map_sum, Finset.sum_smul]
  symm
  refine Fintype.sum_of_injective (fun (A : E → Finset M) (a : E × Bool) ↦ A a.1) ?_ _ _ ?_ ?_
  · intro A A' h
    funext e
    exact congrFun h (e, false)
  · intro B hB
    rw [LinearMap.smul_apply, map_smul, prod_createList_tensorModes, LinearMap.smul_apply, map_smul,
      contraction_apply S B, ite_eq_right, smul_zero, smul_zero]
    intro h
    refine hB ⟨fun e ↦ B (e, false), funext fun a ↦ ?_⟩
    obtain ⟨e, b⟩ := a
    cases b
    exacts [rfl, h e]
  · intro A
    rw [LinearMap.smul_apply, map_smul, prod_createList_tensorModes, LinearMap.smul_apply, map_smul,
      contraction_apply S fun a ↦ A a.1, ite_eq_left fun _ ↦ rfl, smul_smul]
    by_cases h0 : ∏ x, C x (S x) (restrictEnds Λ (fun a ↦ A a.1) x) = 0
    · rw [h0, zero_mul, zero_mul]
    congr 2
    have h3 : (fun i ↦ ((blockModes S (fun a : E × Bool ↦ A a.1) i).length : ZMod 2)) =
        Λ.blockParity fun e ↦ ((A e).card : ZMod 2) := by
      funext i
      rcases i with x | a
      · have h4 := hC x (S x) _ (Finset.prod_ne_zero_iff.1 h0 x (Finset.mem_univ x))
        simp only [blockModes, Sum.elim_inl, vertexPhysical, List.length_map, Finset.length_sort,
          blockParity]
        rw [h4]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : Λ.endVertex a = x <;> simp [restrictEnds, h]
      · simp [blockModes, endModes, blockParity]
    rw [h3, paritySign_reorderParity_eq]

end Operators

end FermionicPEPS

end LGT

end
