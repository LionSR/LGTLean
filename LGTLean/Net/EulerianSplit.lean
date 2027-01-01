/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EulerianCount

/-!
# Splitting a vertex of a 4-regular graph

Let `v` be a vertex of a 4-regular multigraph without loops at `v`, with the edge ends
`x 0, …, x 3`. The graph `ManyBody.EulerianState.splitEnds` is obtained by removing `v` and joining
the edges of `x 0` and `x 1` to one edge, and those of `x 2` and `x 3` to another. Its balanced
orientations are the balanced orientations of the graph for which one of `x 0`, `x 1` and one of
`x 2`, `x 3` points to `v` (`ManyBody.EulerianState.extend`).

A relation between the states of the graph gives a relation between those of the split graph
(`ManyBody.EulerianState.exists_split_relation`). It is the image under a linear map from the spins
of the four edges to those of the two new ones, which commutes with rotations and is symmetric in
the first two and in the last two spins. So it annihilates the states in which both singlets of a
pair of joined edges meet at `v`, and it maps the other states to states of the split graph.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.exists_split_relation`.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (flipDir flipDir_ne)

open PolygonCell

/-! ### The tensor -/

/-- The kernel of the linear map from four spins to two. -/
def splitTensor (s : Fin 4 → Bool) (u w : Bool) : ℂ :=
  (∑ p : Bool × Bool, singlet (s (if p.1 then 0 else 1)) (s (if p.2 then 2 else 3)) *
    (5 * (if s (if p.1 then 1 else 0) = u ∧ s (if p.2 then 3 else 2) = w then 1 else 0) +
      if s (if p.2 then 3 else 2) = u ∧ s (if p.1 then 1 else 0) = w then 1 else 0)) / 24

/-- The end of a pair of joined edges: `0, 1` belong to the pair `false`, `2, 3` to `true`. -/
def slot (i b : Bool) : Fin 4 :=
  if i then (if b then 2 else 3) else if b then 0 else 1

theorem sum_fin_four_bool (F : (Fin 4 → Bool) → ℂ) :
    ∑ s, F s = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ : Fin 4 ↦ Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 3 ↦ Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 ↦ Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 ↦ Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.sum_unique]
  rfl

/-- The tensor removes a singlet between the two pairs. -/
theorem sum_splitTensor_mul (g : Bool → Bool) (G : Bool → Bool → ℂ) (u w : Bool) :
    ∑ s, splitTensor s u w * (singlet (s (slot false (!g false))) (s (slot true (!g true))) *
      G (s (slot false (g false))) (s (slot true (g true)))) = G u w := by
  rw [sum_fin_four_bool]
  simp only [Fintype.sum_bool, splitTensor, Fintype.sum_prod_type, slot]
  cases g false <;> cases g true <;> cases u <;> cases w <;> simp [singlet] <;> ring

/-- The tensor annihilates a singlet inside of a pair. -/
theorem sum_splitTensor_mul_eq_zero (i : Bool) (G : Bool → Bool → ℂ) (u w : Bool) :
    ∑ s, splitTensor s u w * (singlet (s (slot i false)) (s (slot i true)) *
      G (s (slot (!i) false)) (s (slot (!i) true))) = 0 := by
  rw [sum_fin_four_bool]
  simp only [Fintype.sum_bool, splitTensor, Fintype.sum_prod_type, slot]
  cases i <;> cases u <;> cases w <;> simp [singlet] <;> ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-! ### States from pairs of incoming edges -/

omit [Fintype V] [Fintype E] in
theorem IsBalanced.exists_pairs [Fintype E] [DecidableEq E] {ends : E → Bool → V} {S : E → Bool}
    (hS : IsBalanced ends S) :
    ∃ a : V → Bool → E, (∀ v, a v false ≠ a v true) ∧
      ∀ v e, ends e (S e) = v ↔ ∃ b, e = a v b := by
  have h (v : V) : ∃ p : Bool → E, p false ≠ p true ∧ ∀ e, ends e (S e) = v ↔ ∃ b, e = p b := by
    obtain ⟨e, e', hne, h1⟩ := card_eq_two.mp (hS v)
    refine ⟨fun b ↦ if b then e' else e, by simpa using hne, fun d ↦ ?_⟩
    have := congrArg (d ∈ ·) h1
    simpa [or_comm] using this
  choose a h1 h2 using h
  exact ⟨a, h1, h2⟩

/-- The state of an orientation from its pairs of incoming edges, up to a sign that does not depend
on the spins. -/
theorem exists_sign_ket_eq [LinearOrder E] {ends : E → Bool → V} {S : E → Bool} (a : V → Bool → E)
    (h1 : ∀ v, a v false ≠ a v true) (h2 : ∀ v e, ends e (S e) = v ↔ ∃ b, e = a v b) :
    IsBalanced ends S ∧ ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      ∀ σ, ket ends S σ = η * ∏ v, singlet (σ (a v false)) (σ (a v true)) := by
  refine ⟨fun v ↦ card_eq_two.mpr ⟨a v false, a v true, h1 v, ?_⟩, ?_⟩
  · ext e
    simp [h2 v e]
  · refine ⟨∏ v, if a v false < a v true then 1 else -1, ?_, fun σ ↦ ?_⟩
    · refine prod_induction _ (fun x : ℂ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun v _ ↦ ?_
      · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      · split_ifs <;> simp
    · rw [ket, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ ↦ ?_
      have h3 (b : Bool) : ends (a v b) (S (a v b)) = v := (h2 v _).mpr ⟨b, rfl⟩
      rcases lt_or_gt_of_ne (h1 v) with h | h
      · rw [sum_eq_single_of_mem (a v false, a v true) (by simp [h3, h]), ite_eq_left h, one_mul]
        rintro ⟨e, e'⟩ he hne
        obtain ⟨-, h4, h5, h6⟩ := mem_filter.mp he
        obtain ⟨b, rfl⟩ := (h2 v e).mp h5
        obtain ⟨b', rfl⟩ := (h2 v e').mp h6
        cases b <;> cases b' <;> simp_all [lt_asymm]
      · rw [sum_eq_single_of_mem (a v true, a v false) (by simp [h3, h]), ite_eq_right h.not_gt,
          singlet_swap (σ (a v false)), neg_one_mul]
        rintro ⟨e, e'⟩ he hne
        obtain ⟨-, h4, h5, h6⟩ := mem_filter.mp he
        obtain ⟨b, rfl⟩ := (h2 v e).mp h5
        obtain ⟨b', rfl⟩ := (h2 v e').mp h6
        cases b <;> cases b' <;> simp_all [lt_asymm]

/-! ### The split graph -/

/-- **The four edge ends at a vertex without loops.** -/
structure Star (ends : E → Bool → V) (v : V) (x : Fin 4 → E × Bool) : Prop where
  edge_injective : Function.Injective fun k ↦ (x k).1
  at_iff : ∀ d, at' ends d = v ↔ ∃ k, d = x k

section Split

variable {ends : E → Bool → V} {v : V} {x : Fin 4 → E × Bool}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Star.at_eq (h : Star ends v x) (k : Fin 4) : at' ends (x k) = v :=
  (h.at_iff _).mpr ⟨k, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Star.far_ne (h : Star ends v x) (k : Fin 4) : at' ends (flipDir (x k)) ≠ v := by
  intro h1
  obtain ⟨j, hj⟩ := (h.at_iff _).mp h1
  have h2 : j = k := h.edge_injective (show (x j).1 = (x k).1 by rw [← hj]; rfl)
  rw [h2] at hj
  exact flipDir_ne _ hj

/-- The edges that do not end at the vertex. -/
abbrev Away (x : Fin 4 → E × Bool) : Type _ :=
  {e : E // ∀ k, (x k).1 ≠ e}

/-- **The split graph**: the vertex is removed, the edges `x 0`, `x 1` are joined to the edge
`Sum.inr false`, and `x 2`, `x 3` to `Sum.inr true`. The end `b` of a new edge is the far end of
`x (slot i b)`. -/
def splitEnds (h : Star ends v x) : Away x ⊕ Bool → Bool → {w // w ≠ v}
  | Sum.inl e, b => ⟨ends e.1 b, fun h1 ↦ by
      obtain ⟨k, hk⟩ := (h.at_iff (e.1, b)).mp h1
      exact e.2 k (congrArg Prod.fst hk).symm⟩
  | Sum.inr i, b => ⟨at' ends (flipDir (x (slot i b))), h.far_ne _⟩

/-- The edges, divided into those away from the vertex and the four at it. -/
def starEquiv (h : Star ends v x) : E ≃ Away x ⊕ Fin 4 :=
  (Equiv.ofBijective (Sum.elim (fun e : Away x ↦ e.1) fun k ↦ (x k).1) (by
    refine ⟨?_, fun e ↦ ?_⟩
    · rintro (e | k) (e' | j) hij
      · exact congrArg _ (Subtype.ext hij)
      · exact absurd hij.symm (e.2 _)
      · exact absurd hij (e'.2 _)
      · exact congrArg _ (h.edge_injective hij)
    · by_cases he : ∃ k, (x k).1 = e
      · obtain ⟨k, hk⟩ := he
        exact ⟨Sum.inr k, hk⟩
      · exact ⟨Sum.inl ⟨e, fun k hk ↦ he ⟨k, hk⟩⟩, rfl⟩)).symm

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp]
theorem starEquiv_away (h : Star ends v x) (e : Away x) : starEquiv h e.1 = Sum.inl e :=
  (starEquiv h).symm.symm_apply_apply (Sum.inl e)

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp]
theorem starEquiv_star (h : Star ends v x) (k : Fin 4) : starEquiv h (x k).1 = Sum.inr k :=
  (starEquiv h).symm.symm_apply_apply (Sum.inr k)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem cases_edge (h : Star ends v x) (e : E) : (∃ e' : Away x, e = e'.1) ∨ ∃ k, e = (x k).1 := by
  rcases hx : starEquiv h e with e' | k
  · exact Or.inl ⟨e', by rw [← (starEquiv h).symm_apply_apply e, hx]; rfl⟩
  · exact Or.inr ⟨k, by rw [← (starEquiv h).symm_apply_apply e, hx]; rfl⟩

/-- A function on the edges from its values away from the vertex and at the four edge ends. -/
def glueStar (h : Star ends v x) {α : Type*} (f : Away x → α) (s : Fin 4 → α) (e : E) : α :=
  Sum.elim f s (starEquiv h e)

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp]
theorem glueStar_away (h : Star ends v x) {α : Type*} (f : Away x → α) (s : Fin 4 → α)
    (e : Away x) : glueStar h f s e.1 = f e := by
  simp [glueStar]

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp]
theorem glueStar_star (h : Star ends v x) {α : Type*} (f : Away x → α) (s : Fin 4 → α)
    (k : Fin 4) : glueStar h f s (x k).1 = s k := by
  simp [glueStar]

/-- The pair to which an edge end belongs. -/
def pairOf (k : Fin 4) : Bool :=
  decide (2 ≤ k)

/-- The end of the new edge to which an edge end belongs. -/
def sideOf (k : Fin 4) : Bool :=
  decide (k = 0 ∨ k = 2)

theorem slot_pairOf (k : Fin 4) : slot (pairOf k) (sideOf k) = k := by
  revert k
  decide

theorem pairOf_slot (i b : Bool) : pairOf (slot i b) = i := by
  revert i b
  decide

theorem sideOf_slot (i b : Bool) : sideOf (slot i b) = b := by
  revert i b
  decide

/-- **The orientation of the graph from one of the split graph.** The edge end `x k` points away
from the vertex if the new edge points to the far end of `x k`. -/
def extend (h : Star ends v x) (S : Away x ⊕ Bool → Bool) : E → Bool :=
  glueStar h (fun e ↦ S (Sum.inl e)) fun k ↦
    if S (Sum.inr (pairOf k)) = sideOf k then !(x k).2 else (x k).2

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem extend_slot (h : Star ends v x) (S : Away x ⊕ Bool → Bool) (i b : Bool) :
    extend h S (x (slot i b)).1 =
      if S (Sum.inr i) = b then !(x (slot i b)).2 else (x (slot i b)).2 := by
  rw [extend, glueStar_star, pairOf_slot, sideOf_slot]

/-- The edge of the graph that takes the place of an edge of the split graph: for a new edge the one
that points away from the vertex. -/
def outEdge (x : Fin 4 → E × Bool) (S : Away x ⊕ Bool → Bool) : Away x ⊕ Bool → E
  | Sum.inl e => e.1
  | Sum.inr i => (x (slot i (S (Sum.inr i)))).1

/-- The pairs of incoming edges of the extended orientation. -/
def extendPairs (x : Fin 4 → E × Bool) (v : V) (S : Away x ⊕ Bool → Bool)
    (a : {w // w ≠ v} → Bool → Away x ⊕ Bool) (w : V) (b : Bool) : E :=
  if h : w = v then (x (slot b (!S (Sum.inr b)))).1 else outEdge x S (a ⟨w, h⟩ b)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem outEdge_injective (h : Star ends v x) (S : Away x ⊕ Bool → Bool) :
    Function.Injective (outEdge x S) := by
  rintro (e | i) (e' | j) hij
  · exact congrArg _ (Subtype.ext hij)
  · exact absurd hij.symm (e.2 _)
  · exact absurd hij (e'.2 _)
  · have h1 := h.edge_injective hij
    rw [← pairOf_slot i (S (Sum.inr i)), ← pairOf_slot j (S (Sum.inr j)), h1]

omit [Fintype V] [Fintype E] in
theorem extendPairs_spec (h : Star ends v x) {S : Away x ⊕ Bool → Bool}
    {a : {w // w ≠ v} → Bool → Away x ⊕ Bool} (h1 : ∀ w, a w false ≠ a w true)
    (h2 : ∀ w e, splitEnds h e (S e) = w ↔ ∃ b, e = a w b) :
    (∀ w, extendPairs x v S a w false ≠ extendPairs x v S a w true) ∧
      ∀ w e, ends e (extend h S e) = w ↔ ∃ b, e = extendPairs x v S a w b := by
  refine ⟨fun w ↦ ?_, fun w e ↦ ?_⟩
  · by_cases hw : w = v
    · simp only [extendPairs, hw, dite_true]
      intro h3
      have := congrArg pairOf (h.edge_injective h3)
      simp [pairOf_slot] at this
    · simp only [extendPairs, hw, dite_false]
      exact (outEdge_injective h S).ne (h1 _)
  · rcases cases_edge h e with ⟨e', rfl⟩ | ⟨k, rfl⟩
    · have h3 : extend h S e'.1 = S (Sum.inl e') := glueStar_away _ _ _ _
      have h4 := (splitEnds h (Sum.inl e') (S (Sum.inl e'))).2
      rw [h3]
      change (splitEnds h (Sum.inl e') (S (Sum.inl e'))).1 = w ↔ _
      by_cases hw : w = v
      · subst hw
        simp only [h4, extendPairs, dite_true, false_iff, not_exists]
        exact fun b hb ↦ e'.2 _ hb.symm
      · simp only [extendPairs, hw, dite_false]
        have h5 := h2 ⟨w, hw⟩ (Sum.inl e')
        rw [Subtype.ext_iff] at h5
        rw [h5]
        exact exists_congr fun b ↦ ((outEdge_injective h S).eq_iff (a := Sum.inl e')).symm
    · obtain ⟨i, b, rfl⟩ : ∃ i b, k = slot i b := ⟨_, _, (slot_pairOf k).symm⟩
      rw [extend_slot]
      by_cases h3 : S (Sum.inr i) = b
      · -- the edge points away from the vertex
        rw [ite_eq_left h3]
        change at' ends (flipDir (x (slot i b))) = w ↔ _
        have h4 := h.far_ne (slot i b)
        by_cases hw : w = v
        · subst hw
          simp only [h4, extendPairs, dite_true, false_iff, not_exists]
          intro c hc
          have h5 := h.edge_injective hc
          have h6 := congrArg pairOf h5
          have h7 := congrArg sideOf h5
          rw [pairOf_slot, pairOf_slot] at h6
          rw [sideOf_slot, sideOf_slot] at h7
          subst h6
          simp [h3] at h7
        · simp only [extendPairs, hw, dite_false]
          have h5 := h2 ⟨w, hw⟩ (Sum.inr i)
          rw [Subtype.ext_iff, h3] at h5
          change at' ends (flipDir (x (slot i b))) = w ↔ _ at h5
          rw [h5]
          refine exists_congr fun c ↦ ?_
          rw [← (outEdge_injective h S).eq_iff (a := Sum.inr i)]
          simp only [outEdge, h3]
      · -- the edge points to the vertex
        have h3' : (!S (Sum.inr i)) = b := by
          revert h3
          cases S (Sum.inr i) <;> cases b <;> simp
        rw [ite_eq_right h3]
        change at' ends (x (slot i b)) = w ↔ _
        rw [h.at_eq]
        by_cases hw : w = v
        · subst hw
          simp only [extendPairs, dite_true, true_iff]
          exact ⟨i, by rw [h3']⟩
        · simp only [extendPairs, hw, dite_false, Ne.symm hw, false_iff, not_exists]
          intro c hc
          rcases hac : a ⟨w, hw⟩ c with e' | j
          · rw [hac] at hc
            exact e'.2 _ hc
          · rw [hac] at hc
            have h5 := h.edge_injective hc
            have h6 := congrArg pairOf h5
            have h7 := congrArg sideOf h5
            rw [pairOf_slot, pairOf_slot] at h6
            rw [sideOf_slot, sideOf_slot] at h7
            subst h6
            exact h3 h7.symm

omit [Fintype V] in
/-- The extension of a balanced orientation is balanced. -/
theorem IsBalanced.extend [Fintype (Away x ⊕ Bool)] [DecidableEq E] (h : Star ends v x)
    {S : Away x ⊕ Bool → Bool} (hS : IsBalanced (splitEnds h) S) :
    IsBalanced ends (extend h S) := by
  classical
  obtain ⟨a, h1, h2⟩ := hS.exists_pairs
  obtain ⟨h3, h4⟩ := extendPairs_spec h h1 h2
  intro w
  refine card_eq_two.mpr ⟨_, _, h3 w, ?_⟩
  ext e
  simp [h4 w e]

/-- An orientation passes through the vertex: one edge end of each pair points to it. -/
def Passes (x : Fin 4 → E × Bool) (S : E → Bool) : Prop :=
  ∀ i, (S (x (slot i true)).1 = (x (slot i true)).2) ↔
    ¬ S (x (slot i false)).1 = (x (slot i false)).2

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem passes_extend (h : Star ends v x) (S : Away x ⊕ Bool → Bool) : Passes x (extend h S) := by
  intro i
  rw [extend_slot, extend_slot]
  cases S (Sum.inr i) <;> simp

/-- The orientation of the split graph from one of the graph. -/
def restrict (x : Fin 4 → E × Bool) (S : E → Bool) : Away x ⊕ Bool → Bool
  | Sum.inl e => S e.1
  | Sum.inr i => !decide (S (x (slot i true)).1 = (x (slot i true)).2)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem extend_restrict (h : Star ends v x) {S : E → Bool} (hS : Passes x S) :
    extend h (restrict x S) = S := by
  funext e
  rcases cases_edge h e with ⟨e', rfl⟩ | ⟨k, rfl⟩
  · exact glueStar_away _ _ _ _
  · obtain ⟨i, b, rfl⟩ : ∃ i b, k = slot i b := ⟨_, _, (slot_pairOf k).symm⟩
    have h1 := hS i
    rw [extend_slot]
    simp only [restrict]
    cases b
    · by_cases h2 : S (x (slot i true)).1 = (x (slot i true)).2
      · have h3 := h1.mp h2
        simp only [h2, decide_true, Bool.not_true, ite_true]
        revert h3
        cases S (x (slot i false)).1 <;> cases (x (slot i false)).2 <;> simp
      · have h3 : S (x (slot i false)).1 = (x (slot i false)).2 := by
          by_contra h3
          exact h2 (h1.mpr h3)
        simp [h2, h3]
    · by_cases h2 : S (x (slot i true)).1 = (x (slot i true)).2
      · simp [h2]
      · simp only [h2, decide_false, Bool.not_false, ite_true]
        revert h2
        cases S (x (slot i true)).1 <;> cases (x (slot i true)).2 <;> simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem restrict_extend (h : Star ends v x) (S : Away x ⊕ Bool → Bool) :
    restrict x (extend h S) = S := by
  funext e
  rcases e with e | i
  · exact glueStar_away _ _ _ _
  · simp only [restrict]
    rw [extend_slot]
    cases S (Sum.inr i) <;> simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem extend_injective (h : Star ends v x) : Function.Injective (extend h) := fun S S' hS ↦ by
  rw [← restrict_extend h S, hS, restrict_extend h S']

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The edge in the place of `e` points to the same vertex as `e`. -/
theorem ends_outEdge (h : Star ends v x) (S : Away x ⊕ Bool → Bool) (e : Away x ⊕ Bool) :
    ends (outEdge x S e) (extend h S (outEdge x S e)) = (splitEnds h e (S e)).1 := by
  rcases e with e | i
  · simp only [outEdge]
    rw [show extend h S e.1 = S (Sum.inl e) from glueStar_away _ _ _ _]
    rfl
  · simp only [outEdge]
    rw [extend_slot, ite_eq_left rfl]
    rfl

omit [Fintype V] in
/-- If the extension is balanced, the orientation of the split graph is balanced. -/
theorem isBalanced_of_extend [Fintype (Away x ⊕ Bool)] (h : Star ends v x)
    {S : Away x ⊕ Bool → Bool} (hS : IsBalanced ends (extend h S)) :
    IsBalanced (splitEnds h) S := by
  classical
  rintro ⟨w, hw⟩
  rw [← hS w]
  refine card_bij (fun e _ ↦ outEdge x S e) (fun e he ↦ ?_)
    (fun e _ e' _ hee ↦ outEdge_injective h S hee) fun e he ↦ ?_
  · rw [mem_filter] at he ⊢
    exact ⟨mem_univ _, (ends_outEdge h S e).trans (congrArg Subtype.val he.2)⟩
  · have he := (mem_filter.mp he).2
    have key (e' : Away x ⊕ Bool) (h1 : outEdge x S e' = e) :
        ∃ a, ∃ _ : a ∈ univ.filter fun e' ↦ splitEnds h e' (S e') = ⟨w, hw⟩, outEdge x S a = e :=
      ⟨e', mem_filter.mpr ⟨mem_univ _, Subtype.ext (by rw [← ends_outEdge h S e', h1, he])⟩, h1⟩
    rcases cases_edge h e with ⟨e', rfl⟩ | ⟨k, rfl⟩
    · exact key (Sum.inl e') rfl
    · obtain ⟨i, b, rfl⟩ : ∃ i b, k = slot i b := ⟨_, _, (slot_pairOf k).symm⟩
      rw [extend_slot] at he
      by_cases h3 : S (Sum.inr i) = b
      · exact key (Sum.inr i) (by simp only [outEdge, h3])
      · rw [ite_eq_right h3] at he
        exact absurd (he.symm.trans (h.at_eq _)) hw

omit [Fintype V] in
/-- An orientation that does not pass through the vertex has a pair of edge ends that both point
to it. -/
theorem exists_pair_of_not_passes [DecidableEq E] (h : Star ends v x) {S : E → Bool}
    (hS : IsBalanced ends S) (hp : ¬ Passes x S) :
    ∃ i, ∀ e, ends e (S e) = v ↔ ∃ b, e = (x (slot i b)).1 := by
  obtain ⟨a, h1, h2⟩ := hS.exists_pairs
  have h3 (b : Bool) : ∃ k, a v b = (x k).1 ∧ S (x k).1 = (x k).2 := by
    obtain ⟨k, hk⟩ := (h.at_iff (a v b, S (a v b))).mp ((h2 v _).mpr ⟨b, rfl⟩)
    exact ⟨k, congrArg Prod.fst hk, by rw [← congrArg Prod.snd hk, ← congrArg Prod.fst hk]⟩
  choose k hk hk' using h3
  have h4 (j : Fin 4) : S (x j).1 = (x j).2 ↔ j = k false ∨ j = k true := by
    constructor
    · intro hj
      have h5 : ends (x j).1 (S (x j).1) = v := by rw [hj]; exact h.at_eq j
      obtain ⟨b, hb⟩ := (h2 v _).mp h5
      have h6 := h.edge_injective (hb.trans (hk b))
      cases b
      exacts [Or.inl h6, Or.inr h6]
    · rintro (rfl | rfl)
      exacts [hk' _, hk' _]
  have h5 : k false ≠ k true := fun h6 ↦ h1 v (by rw [hk, hk, h6])
  have h6 : ∃ i, ∀ j, (j = k false ∨ j = k true) ↔ ∃ b, j = slot i b := by
    simp only [Passes, h4] at hp
    revert hp h5
    generalize k false = p
    generalize k true = q
    clear * -
    revert p q
    decide
  obtain ⟨i, hi⟩ := h6
  refine ⟨i, fun e ↦ (h2 v e).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b', hb'⟩ := (hi (k b)).mp (by cases b <;> simp)
    exact ⟨b', by rw [hk, hb']⟩
  · rintro ⟨b, rfl⟩
    rcases (hi _).mpr ⟨b, rfl⟩ with h7 | h7
    exacts [⟨false, by rw [hk, h7]⟩, ⟨true, by rw [hk, h7]⟩]

/-- The linear map from the spins of the graph to those of the split graph. -/
def splitMap (h : Star ends v x) (ψ : (E → Bool) → ℂ) (σ : Away x ⊕ Bool → Bool) : ℂ :=
  ∑ s, splitTensor s (σ (Sum.inr false)) (σ (Sum.inr true)) *
    ψ (glueStar h (fun e ↦ σ (Sum.inl e)) s)

theorem splitMap_ket_extend [LinearOrder E] [Fintype (Away x ⊕ Bool)] [LinearOrder (Away x ⊕ Bool)]
    (h : Star ends v x) {S : Away x ⊕ Bool → Bool} (hS : IsBalanced (splitEnds h) S) :
    ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      ∀ σ, splitMap h (ket ends (extend h S)) σ = η * ket (splitEnds h) S σ := by
  obtain ⟨a, h1, h2⟩ := hS.exists_pairs
  obtain ⟨-, η₁, hη₁, k1⟩ := exists_sign_ket_eq a h1 h2
  obtain ⟨h3, h4⟩ := extendPairs_spec h h1 h2
  obtain ⟨-, η₂, hη₂, k2⟩ := exists_sign_ket_eq _ h3 h4
  refine ⟨η₂ * η₁, by rcases hη₁ with h | h <;> rcases hη₂ with h' | h' <;> simp [h, h'],
    fun σ ↦ ?_⟩
  -- the value at an edge that takes the place of an edge of the split graph
  have hout (s : Fin 4 → Bool) (e : Away x ⊕ Bool) :
      glueStar h (fun e ↦ σ (Sum.inl e)) s (outEdge x S e) =
        Sum.elim (fun e ↦ σ (Sum.inl e)) (fun i ↦ bif i then s (slot true (S (Sum.inr true)))
          else s (slot false (S (Sum.inr false)))) e := by
    rcases e with e | i
    · simp [outEdge]
    · cases i <;> simp [outEdge]
  set G : Bool → Bool → ℂ := fun p q ↦ ∏ w : {w // w ≠ v},
    singlet (Sum.elim (fun e ↦ σ (Sum.inl e)) (fun i ↦ bif i then q else p) (a w false))
      (Sum.elim (fun e ↦ σ (Sum.inl e)) (fun i ↦ bif i then q else p) (a w true)) with hG
  have h5 (s : Fin 4 → Bool) : ket ends (extend h S) (glueStar h (fun e ↦ σ (Sum.inl e)) s) =
      η₂ * (singlet (s (slot false (!S (Sum.inr false)))) (s (slot true (!S (Sum.inr true)))) *
        G (s (slot false (S (Sum.inr false)))) (s (slot true (S (Sum.inr true))))) := by
    rw [k2, Fintype.prod_eq_mul_prod_subtype_ne _ v]
    congr 2
    · simp [extendPairs]
    · refine prod_congr rfl fun w _ ↦ ?_
      simp only [extendPairs, w.2, dite_false, hout]
  have h6 : G (σ (Sum.inr false)) (σ (Sum.inr true)) = η₁ * ket (splitEnds h) S σ := by
    rw [k1, ← mul_assoc, show η₁ * η₁ = 1 by rcases hη₁ with h | h <;> simp [h], one_mul]
    have h7 : (Sum.elim (fun e ↦ σ (Sum.inl e))
        (fun i ↦ bif i then σ (Sum.inr true) else σ (Sum.inr false)) :
          Away x ⊕ Bool → Bool) = σ := by
      funext e
      rcases e with e | i
      · rfl
      · cases i <;> rfl
    simp only [hG, h7]
  rw [splitMap, mul_assoc, ← h6, ← sum_splitTensor_mul (fun i ↦ S (Sum.inr i)) G, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [h5]
  ring

theorem splitMap_ket_eq_zero [LinearOrder E] (h : Star ends v x) {S : E → Bool}
    (hS : IsBalanced ends S) (hp : ¬ Passes x S) (σ : Away x ⊕ Bool → Bool) :
    splitMap h (ket ends S) σ = 0 := by
  obtain ⟨i, hi⟩ := exists_pair_of_not_passes h hS hp
  obtain ⟨a, h1, h2⟩ := hS.exists_pairs
  set a' : V → Bool → E := fun w b ↦ if w = v then (x (slot i b)).1 else a w b with ha'
  have h1' (w : V) : a' w false ≠ a' w true := by
    by_cases hw : w = v
    · simp only [ha', hw, ite_true]
      intro h3
      have := congrArg sideOf (h.edge_injective h3)
      simp [sideOf_slot] at this
    · simpa [ha', hw] using h1 w
  have h2' (w : V) (e : E) : ends e (S e) = w ↔ ∃ b, e = a' w b := by
    by_cases hw : w = v
    · simpa [ha', hw] using hi e
    · simpa [ha', hw] using h2 w e
  obtain ⟨-, η, -, k⟩ := exists_sign_ket_eq a' h1' h2'
  set r : Bool → Bool → Fin 4 → Bool := fun p q k ↦ if sideOf k then q else p with hr
  set G : Bool → Bool → ℂ := fun p q ↦ ∏ w : {w // w ≠ v},
    singlet (glueStar h (fun e ↦ σ (Sum.inl e)) (r p q) (a' w false))
      (glueStar h (fun e ↦ σ (Sum.inl e)) (r p q) (a' w true)) with hG
  -- the edges that point to other vertices are not in the pair
  have h3 (s : Fin 4 → Bool) (w : {w // w ≠ v}) (b : Bool) :
      glueStar h (fun e ↦ σ (Sum.inl e)) s (a' w b) =
        glueStar h (fun e ↦ σ (Sum.inl e)) (r (s (slot (!i) false)) (s (slot (!i) true)))
          (a' w b) := by
    have h4 := (h2' w _).mpr ⟨b, rfl⟩
    rcases cases_edge h (a' w b) with ⟨e, he⟩ | ⟨j, hj⟩
    · rw [he, glueStar_away, glueStar_away]
    · rw [hj, glueStar_star, glueStar_star]
      have h5 : pairOf j ≠ i := by
        intro h5
        refine w.2 (h4.symm.trans ((hi _).mpr ⟨sideOf j, ?_⟩))
        rw [hj, ← h5, slot_pairOf]
      have h6 : pairOf j = !i := by
        revert h5
        cases pairOf j <;> cases i <;> simp
      have h7 := slot_pairOf j
      rw [h6] at h7
      simp only [hr]
      cases h8 : sideOf j
      · rw [h8] at h7
        simp [h7]
      · rw [h8] at h7
        simp [h7]
  have h5 (s : Fin 4 → Bool) : ket ends S (glueStar h (fun e ↦ σ (Sum.inl e)) s) =
      η * (singlet (s (slot i false)) (s (slot i true)) *
        G (s (slot (!i) false)) (s (slot (!i) true))) := by
    rw [k, Fintype.prod_eq_mul_prod_subtype_ne _ v]
    congr 2
    · simp [ha']
    · refine prod_congr rfl fun w _ ↦ ?_
      rw [h3 s w false, h3 s w true]
  rw [splitMap]
  simp only [h5]
  rw [← mul_zero η, ← sum_splitTensor_mul_eq_zero i G (σ (Sum.inr false)) (σ (Sum.inr true)),
    mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  ring

open Classical in
/-- **A relation of the graph gives a relation of the split graph.** The signs `η` do not depend on
the relation. -/
theorem exists_split_relation [LinearOrder E] [Fintype (Away x ⊕ Bool)]
    [LinearOrder (Away x ⊕ Bool)] (h : Star ends v x) :
    ∃ η : (Away x ⊕ Bool → Bool) → ℂ, (∀ S, η S = 1 ∨ η S = -1) ∧ ∀ c : (E → Bool) → ℂ,
      ∑ S with IsBalanced ends S, c S • ket ends S = 0 →
      ∑ S with IsBalanced (splitEnds h) S, (c (extend h S) * η S) • ket (splitEnds h) S = 0 := by
  have h1 (S : Away x ⊕ Bool → Bool) : ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      (IsBalanced (splitEnds h) S →
        ∀ σ, splitMap h (ket ends (extend h S)) σ = η * ket (splitEnds h) S σ) := by
    by_cases hS : IsBalanced (splitEnds h) S
    · obtain ⟨η, h2, h3⟩ := splitMap_ket_extend h hS
      exact ⟨η, h2, fun _ ↦ h3⟩
    · exact ⟨1, Or.inl rfl, fun h ↦ absurd h hS⟩
  choose η hη h2 using h1
  refine ⟨η, hη, fun c hc ↦ ?_⟩
  funext σ
  have h3 : ∑ S with IsBalanced ends S, c S * splitMap h (ket ends S) σ = 0 := by
    have h4 : ∑ S with IsBalanced ends S, c S * splitMap h (ket ends S) σ =
        splitMap h (∑ S with IsBalanced ends S, c S • ket ends S) σ := by
      simp only [splitMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun S _ ↦ sum_congr rfl fun s _ ↦ by ring
    rw [h4, hc]
    simp [splitMap]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h3]
  have h5 : ∑ S with IsBalanced ends S, c S * splitMap h (ket ends S) σ =
      ∑ S ∈ (univ.filter fun S ↦ IsBalanced (splitEnds h) S).image (extend h),
        c S * splitMap h (ket ends S) σ := by
    symm
    refine sum_subset (fun S hS ↦ ?_) fun S hS hS' ↦ ?_
    · obtain ⟨S', hS', rfl⟩ := mem_image.mp hS
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS').2.extend h⟩
    · have hS := (mem_filter.mp hS).2
      rw [splitMap_ket_eq_zero h hS, mul_zero]
      intro hp
      refine hS' (mem_image.mpr ⟨restrict x S, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        extend_restrict h hp⟩)
      exact isBalanced_of_extend h (by rwa [extend_restrict h hp])
  rw [h5, sum_image fun _ _ _ _ hS ↦ extend_injective h hS]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [h2 S (mem_filter.mp hS).2 σ]
  ring

end Split

end ManyBody.EulerianState
