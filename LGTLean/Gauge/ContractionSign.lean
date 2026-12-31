/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Interlacing
import LGTLean.Net.PairSign
import LGTLean.Net.ReorderingSign
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Finset.Sort
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The sign of a fermionic contraction and interlaced links

Every link `e` of a finite lattice has a parity `p_e ∈ ℤ₂`, carried by a virtual fermion at each of
its ends, and every vertex `v` a physical fermion of parity `n_v = Σ_{e ∋ v} p_e`, so that the
tensor of the vertex is even. Contracting the network means to pass

* from the product over the vertices, in their order, of the physical fermion and the ends of links
  at the vertex,
* to the product of the physical fermions, in the order of the vertices, times the pairs of ends of
  each link.

The sign of this reordering is `(-1)^{q(p)}` with a quadratic form `q`. **For two links without a
common vertex the coefficient of `p_e p_f` is one if and only if the links interlace**
(`LGT.Lattice.orderCount_add_orderCount`). So the sign of the contraction is the sign
`∏ (-1)^{p_e p_f}` over the interlaced pairs, which is the sign `W` of
`LGTLean/Gauge/SignDressing.lean`, times a function of the parities at each single vertex
(`LGT.Lattice.paritySign_reorderParity_eq`).
-/

noncomputable section

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- The vertex of an end of a link: `false` is its source, `true` its target. -/
def endVertex (a : E × Bool) : V :=
  if a.2 then Λ.dst a.1 else Λ.src a.1

/-- The physical fermions of the vertices and the virtual fermions at the ends of the links. -/
abbrev Block (V E : Type*) : Type _ := V ⊕ E × Bool

/-- The vertex at which a fermion is. -/
def blockVertex : Block V E → V :=
  Sum.elim id Λ.endVertex

/-- The parities of the fermions: that of a vertex is the sum of those of the ends of links. -/
def blockParity [Fintype E] [DecidableEq V] (p : E → ZMod 2) : Block V E → ZMod 2 :=
  Sum.elim (fun v ↦ ∑ a, if Λ.endVertex a = v then p a.1 else 0) fun a ↦ p a.1

section Order

variable [LinearOrder V] [LinearOrder E]

/-- The order of the fermions at one vertex, and that of the contracted network: the physical
fermions come first, then the ends of the links, those of one link next to each other. -/
def pairOrder : Block V E → Block V E → Prop
  | .inl v, .inl w => v < w
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- The order of the network before the contraction: by the vertices. -/
def vertexOrder (i j : Block V E) : Prop :=
  Λ.blockVertex i < Λ.blockVertex j ∨ Λ.blockVertex i = Λ.blockVertex j ∧ pairOrder i j

instance : DecidableRel (pairOrder (V := V) (E := E))
  | .inl v, .inl w => inferInstanceAs (Decidable (v < w))
  | .inl _, .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl _ => inferInstanceAs (Decidable False)
  | .inr a, .inr b => inferInstanceAs (Decidable (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2))

instance : DecidableRel (vertexOrder Λ) := fun _ _ ↦ by
  unfold vertexOrder
  infer_instance

theorem pairOrder_asymm : ∀ i j : Block V E, pairOrder i j → ¬pairOrder j i
  | .inl _, .inl _, h => lt_asymm h
  | .inl _, .inr _, _ => id
  | .inr _, .inl _, h => h.elim
  | .inr a, .inr b, h => by
    rintro (h' | h') <;> rcases h with h | h
    · exact lt_asymm h h'
    · exact h'.ne h.1.symm
    · exact h.ne h'.1.symm
    · exact lt_asymm h.2 h'.2

theorem vertexOrder_asymm (i j : Block V E) (h : Λ.vertexOrder i j) : ¬Λ.vertexOrder j i := by
  rintro (h' | h') <;> rcases h with h | h
  · exact lt_asymm h h'
  · exact h'.ne h.1.symm
  · exact h.ne h'.1.symm
  · exact pairOrder_asymm _ _ h.2 h'.2

/-- **The coefficient of `p_e p_f` in the parity of the contraction.** The first term counts the
ends of `e` that are moved past the physical fermion which the end of `f` carries, the second the
ends of the links that are moved past each other. -/
def orderCount (e f : E) : ZMod 2 :=
  ∑ b : Bool, ∑ c : Bool,
    ((if Λ.endVertex (e, b) < Λ.endVertex (f, c) then 1 else 0) +
      if Λ.vertexOrder (.inr (e, b)) (.inr (f, c)) ∧ pairOrder (V := V) (.inr (f, c)) (.inr (e, b))
        then 1 else 0)

/-- **The parity of the contraction is a quadratic form** in the parities of the links. -/
theorem reorderParity_eq_sum [Fintype V] [Fintype E] (p : E → ZMod 2) :
    reorderParity Λ.vertexOrder pairOrder (Λ.blockParity p) Finset.univ =
      ∑ e, ∑ f, Λ.orderCount e f * (p e * p f) := by
  have h1 : ∀ v (j : Block V E), ¬(Λ.vertexOrder (.inl v) j ∧ pairOrder j (.inl v)) := by
    rintro v (w | a) ⟨h, h'⟩
    · rcases h with h | h
      · exact lt_asymm h h'
      · exact pairOrder_asymm _ _ h.2 h'
    · exact h'
  have h2 : ∀ a v, (Λ.vertexOrder (.inr a) (.inl v) ∧ pairOrder (E := E) (.inl v) (.inr a)) ↔
      Λ.endVertex a < v := fun a v ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨.inl h, trivial⟩⟩
    rcases h.1 with h | h
    exacts [h, h.2.elim]
  have h3 : ∀ a : E × Bool, (∑ v, if Λ.endVertex a < v then
      p a.1 * ∑ b, (if Λ.endVertex b = v then p b.1 else 0) else 0) =
        ∑ b, if Λ.endVertex a < Λ.endVertex b then p a.1 * p b.1 else 0 := fun a ↦ by
    have h4 : ∀ v, (if Λ.endVertex a < v then
        p a.1 * ∑ b, (if Λ.endVertex b = v then p b.1 else 0) else 0) =
          ∑ b, if Λ.endVertex a < v then p a.1 * (if Λ.endVertex b = v then p b.1 else 0) else 0 :=
      fun v ↦ by
        split_ifs
        · rw [Finset.mul_sum]
        · simp
    simp_rw [h4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (Λ.endVertex b) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
    simp
  rw [reorderParity, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h1 v j), zero_add]
  simp_rw [Fintype.sum_sum_type, h2]
  simp only [blockParity, Sum.elim_inl, Sum.elim_inr]
  simp_rw [h3]
  simp_rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [orderCount, Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul]

variable {Λ} in
/-- **Two links without a common vertex change the sign of the contraction if and only if they
interlace.** -/
theorem orderCount_add_orderCount [Fintype V] [Fintype E] {e f : E} (h : ¬Λ.Touches e f) :
    Λ.orderCount e f + Λ.orderCount f e = if f ∈ Λ.interlaced e then 1 else 0 := by
  have hne : e ≠ f := fun h' ↦ h (h' ▸ Λ.touches_self e)
  have h' := h
  simp only [mem_interlaced, mem_interval]
  unfold Touches at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [orderCount, Fintype.sum_bool, vertexOrder, pairOrder, blockVertex, Sum.elim_inr,
    endVertex, ite_true, Bool.false_eq_true, ite_false, h', not_false_eq_true, and_true]
  rcases lt_or_gt_of_ne hne with h0 | h0 <;>
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
    simp only [min_le_iff, lt_max_iff, h0, h1, h2, h3, h4, h1.le, h2.le, h3.le, h4.le, h1.not_ge,
      h2.not_ge, h3.not_ge, h4.not_ge, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt, h0.not_gt,
      h0.ne, h0.ne', h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', h4.ne, h4.ne', or_true,
      or_false, and_true, and_false, false_and, ite_true, ite_false, not_true,
      not_false_eq_true, iff_true, iff_false] <;> decide

/-- A common vertex of two links that touch. -/
def meet (e f : E) : V :=
  if Λ.src e = Λ.src f ∨ Λ.src e = Λ.dst f then Λ.src e else Λ.dst e

/-- **The parity that is left at a vertex**: a function of the parities of the links there. -/
def meetParity [Fintype E] (p : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ∑ f, if Λ.Touches e f ∧ Λ.meet e f = v then Λ.orderCount e f * (p e * p f) else 0

variable {Λ} in
omit [LinearOrder E] in
theorem meet_spec {e f : E} (h : Λ.Touches e f) :
    (Λ.src e = Λ.meet e f ∨ Λ.dst e = Λ.meet e f) ∧
      (Λ.src f = Λ.meet e f ∨ Λ.dst f = Λ.meet e f) := by
  unfold meet
  split_ifs with h1
  · exact ⟨.inl rfl, h1.imp Eq.symm Eq.symm⟩
  · refine ⟨.inr rfl, ?_⟩
    unfold Touches at h
    rcases h with h | h | h | h
    exacts [(h1 (.inl h)).elim, (h1 (.inr h)).elim, .inl h.symm, .inr h.symm]

/-- The parity left at a vertex depends on the parities of the links at the vertex only. -/
theorem meetParity_congr [Fintype E] {p p' : E → ZMod 2} {v : V}
    (h : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p e = p' e) : Λ.meetParity p v = Λ.meetParity p' v := by
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs with h1
  · obtain ⟨h2, h3⟩ := meet_spec h1.1
    rw [h1.2] at h2 h3
    rw [h e h2, h f h3]
  · rfl

theorem controlledValue_paritySign (a b : ZMod 2) :
    (⅟2 : ℂ) * (1 + paritySign a + paritySign b - paritySign a * paritySign b) =
      paritySign (a * b) := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    norm_num

/-- **The sign of a fermionic contraction** is the sign of the interlaced pairs of links times a
sign for each vertex that depends on the parities of the links at this vertex only. -/
theorem paritySign_reorderParity_eq [Fintype V] [Fintype E] (p : E → ZMod 2) :
    paritySign (reorderParity Λ.vertexOrder pairOrder (Λ.blockParity p) Finset.univ) =
      ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e)) *
        ∏ v, paritySign (Λ.meetParity p v) := by
  set g : E → E → ZMod 2 := fun e f ↦ if Λ.Touches e f then 0 else Λ.orderCount e f * (p e * p f)
    with hg
  have h1 : ∑ v, Λ.meetParity p v =
      ∑ e, ∑ f, if Λ.Touches e f then Λ.orderCount e f * (p e * p f) else 0 := by
    simp only [meetParity]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single (Λ.meet e f) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
    simp
  have h2 : ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e)) =
      paritySign (∑ e, ∑ f, g e f) := by
    set F : Sym2 E → ZMod 2 := Sym2.lift ⟨fun e f ↦ p e * p f, fun e f ↦ mul_comm _ _⟩ with hF
    have h3 : ∀ q : Sym2 E, ManyBody.controlledValue (fun e ↦ paritySign (p e)) q =
        paritySign (F q) := fun q ↦ by
      induction q with
      | _ e f => exact controlledValue_paritySign _ _
    rw [ManyBody.pairSignValue, Finset.prod_congr rfl fun q _ ↦ h3 q, ← paritySign_sum]
    congr 1
    have h4 : ∑ q ∈ Λ.interlacedPairs, F q =
        ∑ q ∈ Finset.univ.sym2 with ¬q.IsDiag, if q ∈ Λ.interlacedPairs then F q else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q
      induction q with
      | _ e f =>
        simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true, true_and,
          Sym2.mk_isDiag_iff]
        refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
        rintro rfl
        exact self_notMem_interlaced _ (mem_interlacedPairs.1 h)
    have h5 : ∀ e, g e e = 0 := fun e ↦ ite_eq_left (Λ.touches_self e)
    have h6 : ∀ e f, g e f + g f e = if s(e, f) ∈ Λ.interlacedPairs then F s(e, f) else 0 :=
      fun e f ↦ by
        simp only [hg, mem_interlacedPairs, Λ.touches_comm (e := f)]
        by_cases h : Λ.Touches e f
        · rw [ite_eq_left h, ite_eq_left h, add_zero, ite_eq_right]
          exact fun h' ↦ (mem_interlaced.1 h').2 h
        · rw [ite_eq_right h, ite_eq_right h, mul_comm (p f), ← add_mul,
            orderCount_add_orderCount h, ite_mul, one_mul, zero_mul]
          rfl
    rw [h4, Finset.sum_sym2_filter_not_isDiag]
    simp_rw [← h6]
    rw [Finset.sum_add_distrib, ← Finset.sum_product', Finset.univ_product_univ]
    have h7 : ∑ x ∈ (Finset.univ : Finset E).offDiag with x.1 < x.2, g x.2 x.1 =
        ∑ x ∈ (Finset.univ : Finset E).offDiag with x.2 < x.1, g x.1 x.2 := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [eq_comm]
    rw [h7, ← Finset.sum_union]
    · refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      have h8 : x.1 = x.2 := by
        by_contra h9
        rcases lt_or_gt_of_ne h9 with h10 | h10 <;> simp [h9, h10] at hx
      rw [h8]
      exact h5 _
    · refine Finset.disjoint_filter.2 fun x _ h h' ↦ lt_asymm h h'
  rw [h2, ← paritySign_sum, h1, ← paritySign_add, reorderParity_eq_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : Λ.Touches e f <;> simp [hg, h]

/-! ### The two products as lists -/

section Lists

variable [Fintype V] [Fintype E]

variable (E) in
/-- The ends of the links, those of one link next to each other. -/
def endList : List (E × Bool) :=
  (Finset.univ.sort (· ≤ ·) : List E).flatMap fun e ↦ [(e, false), (e, true)]

variable (V E) in
/-- The fermions in the order of the contracted network. -/
def pairList : List (Block V E) :=
  (Finset.univ.sort (· ≤ ·) : List V).map .inl ++ (endList E).map .inr

/-- The fermions in the order of the vertices. -/
def vertexList : List (Block V E) :=
  (Finset.univ.sort (· ≤ ·) : List V).flatMap fun v ↦
    .inl v :: ((endList E).filter fun a ↦ Λ.endVertex a = v).map .inr

omit [Fintype V] [LinearOrder V] in
theorem mem_endList (a : E × Bool) : a ∈ endList E := by
  obtain ⟨e, b⟩ := a
  refine List.mem_flatMap.2 ⟨e, by simp, ?_⟩
  cases b <;> simp

theorem mem_pairList (i : Block V E) : i ∈ pairList V E := by
  rcases i with v | a
  · exact List.mem_append_left _ (List.mem_map.2 ⟨v, by simp, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨a, mem_endList a, rfl⟩)

theorem mem_vertexList (i : Block V E) : i ∈ Λ.vertexList := by
  refine List.mem_flatMap.2 ⟨Λ.blockVertex i, by simp, ?_⟩
  rcases i with v | a
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨mem_endList a, ?_⟩, rfl⟩)
    exact decide_eq_true rfl

omit [Fintype V] [LinearOrder V] in
theorem pairwise_endList :
    (endList E).Pairwise fun a b ↦ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
  refine List.pairwise_flatMap.2 ⟨fun e _ ↦ by simp, ?_⟩
  refine (Finset.sortedLT_sort Finset.univ).pairwise.imp fun {e f} h a ha b hb ↦ .inl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact h

theorem pairwise_pairList : (pairList V E).Pairwise pairOrder := by
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.2 (Finset.sortedLT_sort Finset.univ).pairwise
  · exact List.pairwise_map.2 pairwise_endList
  · intro i hi j hj
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hj
    trivial

theorem pairwise_vertexList : Λ.vertexList.Pairwise Λ.vertexOrder := by
  have h1 : ∀ v (i : Block V E),
      i ∈ (.inl v :: ((endList E).filter fun a ↦ Λ.endVertex a = v).map .inr : List (Block V E)) →
        Λ.blockVertex i = v := fun v i hi ↦ by
    rcases List.mem_cons.1 hi with rfl | hi
    · rfl
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact of_decide_eq_true (List.mem_filter.1 ha).2
  refine List.pairwise_flatMap.2 ⟨fun v _ ↦ ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem (R := pairOrder)
      (fun {i j} hi hj h ↦ .inr ⟨(h1 v i hi).trans (h1 v j hj).symm, h⟩) ?_
    refine List.pairwise_cons.2 ⟨fun i hi ↦ ?_, List.pairwise_map.2 (pairwise_endList.filter _)⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
    trivial
  · refine (Finset.sortedLT_sort Finset.univ).pairwise.imp fun {v w} h i hi j hj ↦ .inl ?_
    rwa [h1 v i hi, h1 w j hj]

theorem nodup_pairList : (pairList V E).Nodup :=
  pairwise_pairList.imp fun {i j} h h' ↦ by
    subst h'
    exact pairOrder_asymm _ _ h h

theorem nodup_vertexList : Λ.vertexList.Nodup :=
  Λ.pairwise_vertexList.imp fun {i j} h h' ↦ by
    subst h'
    exact Λ.vertexOrder_asymm _ _ h h

/-- **The two products of the network** differ by the sign of the contraction. -/
theorem prod_vertexList_eq {R : Type*} [Ring R] [Algebra ℂ R] {x : Block V E → R}
    {π : Block V E → ZMod 2}
    (hx : ∀ i j, i ≠ j → x i * x j = paritySign (π i * π j) • (x j * x i)) :
    (Λ.vertexList.map x).prod =
      paritySign (reorderParity Λ.vertexOrder pairOrder π Finset.univ) •
        ((pairList V E).map x).prod := by
  have h := prod_eq_paritySign_smul Λ.vertexOrder_asymm pairOrder_asymm hx (pairList V E)
    Λ.vertexList ((List.perm_ext_iff_of_nodup Λ.nodup_vertexList nodup_pairList).2 fun i ↦
      iff_of_true (Λ.mem_vertexList i) (mem_pairList i)) nodup_pairList Λ.pairwise_vertexList
    pairwise_pairList
  rwa [Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.2 (mem_pairList i)] at h

end Lists

end Order

end Lattice

end LGT

end
