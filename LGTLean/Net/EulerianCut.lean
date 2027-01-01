/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EulerianSplit

/-!
# Splitting a vertex of a 4-edge-connected graph

In a 4-regular multigraph that is 4-edge-connected and has at least two vertices, the four edges at
a vertex can be joined in pairs in three ways. For at least two of them the split graph is again
4-edge-connected (`ManyBody.EulerianState.exists_admissible`). If a split graph has a cut with fewer
than four edges, the graph has a set `X` of vertices with a cut of four edges that contains the far
ends of exactly one of the two pairs. Two such sets for different pairings contradict the
submodularity of the number of edges in a cut.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.exists_admissible`.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (flipDir flipDir_flipDir flipDir_ne)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The edge ends in `X` whose edges leave `X`. -/
def cut (ends : E → Bool → V) (X : Finset V) : Finset (E × Bool) :=
  {d | at' ends d ∈ X ∧ at' ends (flipDir d) ∉ X}

/-- **4-edge-connected graphs**: every cut has at least four edges. -/
def IsFourEdgeConnected (ends : E → Bool → V) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ univ → 4 ≤ #(cut ends X)

variable {ends : E → Bool → V}

omit [Fintype V] in
theorem mem_cut {X : Finset V} {d : E × Bool} :
    d ∈ cut ends X ↔ at' ends d ∈ X ∧ at' ends (flipDir d) ∉ X := by
  simp [cut]

/-- A graph without empty cuts is connected. -/
theorem isConnected_of_cut (hc : ∀ X : Finset V, X.Nonempty → X ≠ univ → (cut ends X).Nonempty) :
    IsConnected ends := by
  classical
  intro u v
  set X : Finset V := univ.filter fun w ↦
    Relation.ReflTransGen (fun u v ↦ ∃ d, at' ends d = u ∧ at' ends (flipDir d) = v) u w with hX
  by_contra h
  obtain ⟨d, hd⟩ := hc X ⟨u, by simpa [hX] using Relation.ReflTransGen.refl⟩ fun h2 ↦ h (by
    have := h2 ▸ mem_univ v
    simpa [hX] using this)
  obtain ⟨h3, h4⟩ := mem_cut.mp hd
  simp only [hX, mem_filter, mem_univ, true_and] at h3 h4
  exact h4 (h3.tail ⟨d, rfl, rfl⟩)

theorem IsFourEdgeConnected.isConnected (hc : IsFourEdgeConnected ends) : IsConnected ends :=
  isConnected_of_cut fun X h1 h2 ↦ card_pos.mp (by have := hc X h1 h2; omega)

section

variable [DecidableEq E]

/-- There are no loops if there is more than one vertex. -/
theorem IsFourEdgeConnected.far_ne [Nontrivial V] (hc : IsFourEdgeConnected ends)
    (h4 : IsFourRegular ends) (d : E × Bool) : at' ends (flipDir d) ≠ at' ends d := by
  intro h
  obtain ⟨w, hw⟩ := exists_ne (at' ends d)
  have h1 := hc {at' ends d} (singleton_nonempty _) fun h2 ↦ hw (by
    have := h2 ▸ mem_univ w
    simpa using this)
  have h2 : cut ends {at' ends d} ⊆ ({e : E × Bool | at' ends e = at' ends d} :
      Finset (E × Bool)).erase d := by
    intro e he
    obtain ⟨h3, h5⟩ := mem_cut.mp he
    rw [mem_singleton] at h3 h5
    refine mem_erase.mpr ⟨?_, by simpa using h3⟩
    rintro rfl
    exact h5 h
  have h3 := card_le_card h2
  rw [card_erase_of_mem (by simp), h4] at h3
  omega

omit [Fintype V] in
/-- The four edge ends at a vertex without loops. -/
theorem exists_star (h4 : IsFourRegular ends) (hl : ∀ d, at' ends (flipDir d) ≠ at' ends d)
    (v : V) : ∃ x, Star ends v x := by
  have e := (Finset.equivFinOfCardEq (h4 v)).symm
  refine ⟨fun k ↦ (e k).1, fun j k hjk ↦ ?_, fun d ↦ ⟨fun hd ↦ ?_, ?_⟩⟩
  · have hj : at' ends (e j).1 = v := (mem_filter.mp (e j).2).2
    have hk : at' ends (e k).1 = v := (mem_filter.mp (e k).2).2
    by_contra h
    have h1 : (e j).1 ≠ (e k).1 := fun h1 ↦ h (e.injective (Subtype.ext h1))
    have h2 : (e k).1 = flipDir (e j).1 := by
      have hjk : (e j).1.1 = (e k).1.1 := hjk
      rcases h5 : (e j).1 with ⟨a, b⟩
      rcases h6 : (e k).1 with ⟨a', b'⟩
      rw [h5, h6] at hjk h1
      obtain rfl : a = a' := hjk
      have : b' = !b := by
        revert h1
        cases b <;> cases b' <;> simp
      rw [this]
      rfl
    exact hl (e j).1 (by rw [← h2, hk, hj])
  · obtain ⟨k, hk⟩ := e.surjective ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    exact ⟨k, by rw [hk]⟩
  · rintro ⟨k, rfl⟩
    exact (mem_filter.mp (e k).2).2

omit [Fintype V] in
/-- Every cut of a 4-regular graph has an even number of edges. -/
theorem even_card_cut (h4 : IsFourRegular ends) (X : Finset V) : Even #(cut ends X) := by
  have h1 : #{d : E × Bool | at' ends d ∈ X} = 4 * #X := by
    rw [card_eq_sum_card_fiberwise (f := at' ends) (t := X) fun d hd ↦ by simpa using hd]
    rw [sum_congr rfl fun v hv ↦ ?_, sum_const, smul_eq_mul, mul_comm]
    rw [← h4 v, filter_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
  have h2 : #{d : E × Bool | at' ends d ∈ X} = #(cut ends X) +
      #{d : E × Bool | at' ends d ∈ X ∧ at' ends (flipDir d) ∈ X} := by
    rw [← card_filter_add_card_filter_not (s := {d : E × Bool | at' ends d ∈ X})
      (fun d ↦ at' ends (flipDir d) ∉ X), filter_filter, filter_filter]
    simp [cut]
  have h3 : Even #{d : E × Bool | at' ends d ∈ X ∧ at' ends (flipDir d) ∈ X} := by
    have h : ∑ _d ∈ ({d : E × Bool | at' ends d ∈ X ∧ at' ends (flipDir d) ∈ X} :
        Finset (E × Bool)), (1 : ZMod 2) = 0 := by
      refine sum_involution (fun d _ ↦ flipDir d) (fun _ _ ↦ by decide) (fun d _ _ ↦ flipDir_ne d)
        (fun d hd ↦ ?_) fun d _ ↦ flipDir_flipDir d
      have := (mem_filter.mp hd).2
      exact mem_filter.mpr ⟨mem_univ _, this.2, by rw [flipDir_flipDir]; exact this.1⟩
    rw [sum_const, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff_even).mp h
  have h5 : Even (#(cut ends X) + #{d : E × Bool | at' ends d ∈ X ∧ at' ends (flipDir d) ∈ X}) := by
    rw [← h2, h1]
    exact ⟨2 * #X, by ring⟩
  exact (Nat.even_add.mp h5).mpr h3

omit [Fintype V] [DecidableEq E] in
/-- Submodularity. -/
theorem card_cut_inter_add_card_cut_union_le (X Y : Finset V) :
    #(cut ends (X ∩ Y)) + #(cut ends (X ∪ Y)) ≤ #(cut ends X) + #(cut ends Y) := by
  simp only [cut, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  simp only [mem_inter, mem_union]
  by_cases h1 : at' ends d ∈ X <;> by_cases h2 : at' ends d ∈ Y <;>
    by_cases h3 : at' ends (flipDir d) ∈ X <;> by_cases h4 : at' ends (flipDir d) ∈ Y <;>
    simp [h1, h2, h3, h4]

variable {v : V} {x : Fin 4 → E × Bool}

omit [Fintype V] in
/-- The cut after adding the vertex. -/
theorem card_cut_insert (h : Star ends v x) {X : Finset V} (hv : v ∉ X) :
    #(cut ends (insert v X)) + 2 * #{k | at' ends (flipDir (x k)) ∈ X} = #(cut ends X) + 4 := by
  have hx : Function.Injective x := fun j k hjk ↦ h.edge_injective (congrArg Prod.fst hjk)
  have hflip : Function.Injective fun k ↦ flipDir (x k) := fun j k hjk ↦ hx (by
    have := congrArg flipDir hjk
    simpa [flipDir_flipDir] using this)
  -- the common part of the two cuts
  set A : Finset (E × Bool) :=
    {d | at' ends d ∈ X ∧ at' ends (flipDir d) ∉ X ∧ at' ends (flipDir d) ≠ v} with hA
  have h1 : cut ends X = A ∪ ({k | at' ends (flipDir (x k)) ∈ X} : Finset (Fin 4)).image
      fun k ↦ flipDir (x k) := by
    ext d
    simp only [mem_cut, hA, mem_union, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      by_cases h4 : at' ends (flipDir d) = v
      · obtain ⟨k, hk⟩ := (h.at_iff _).mp h4
        exact Or.inr ⟨k, by rwa [← hk, flipDir_flipDir], by rw [← hk, flipDir_flipDir]⟩
      · exact Or.inl ⟨h2, h3, h4⟩
    · rintro (⟨h2, h3, -⟩ | ⟨k, h2, rfl⟩)
      · exact ⟨h2, h3⟩
      · exact ⟨h2, by rwa [flipDir_flipDir, h.at_eq]⟩
  have h2 : cut ends (insert v X) = A ∪ ({k | at' ends (flipDir (x k)) ∉ X} : Finset (Fin 4)).image
      x := by
    ext d
    simp only [mem_cut, hA, mem_union, mem_filter, mem_univ, true_and, mem_image, mem_insert,
      not_or]
    constructor
    · rintro ⟨h2 | h2, h3, h4⟩
      · obtain ⟨k, rfl⟩ := (h.at_iff _).mp h2
        exact Or.inr ⟨k, h4, rfl⟩
      · exact Or.inl ⟨h2, h4, h3⟩
    · rintro (⟨h2, h3, h4⟩ | ⟨k, h2, rfl⟩)
      · exact ⟨Or.inr h2, h4, h3⟩
      · exact ⟨Or.inl (h.at_eq k), h.far_ne k, h2⟩
  have d1 : Disjoint A (({k | at' ends (flipDir (x k)) ∈ X} : Finset (Fin 4)).image
      fun k ↦ flipDir (x k)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨k, -, rfl⟩ := mem_image.mp hd'
    exact (mem_filter.mp hd).2.2.2 (by rw [flipDir_flipDir, h.at_eq])
  have d2 : Disjoint A (({k | at' ends (flipDir (x k)) ∉ X} : Finset (Fin 4)).image x) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨k, -, rfl⟩ := mem_image.mp hd'
    exact hv (h.at_eq k ▸ (mem_filter.mp hd).2.1)
  have h3 : #{k | at' ends (flipDir (x k)) ∈ X} + #{k | at' ends (flipDir (x k)) ∉ X} = 4 := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [h1, h2, card_union_of_disjoint d1, card_union_of_disjoint d2, card_image_of_injective _ hx,
    card_image_of_injective _ hflip]
  omega

/-! ### The split graph -/

/-- The edge end of the graph that belongs to one of the split graph. -/
def oldEnd (x : Fin 4 → E × Bool) : (Away x ⊕ Bool) × Bool → E × Bool
  | (Sum.inl e, b) => (e.1, b)
  | (Sum.inr i, b) => flipDir (x (slot i b))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem at'_oldEnd (h : Star ends v x) (d : (Away x ⊕ Bool) × Bool) :
    at' ends (oldEnd x d) = (at' (splitEnds h) d).1 := by
  rcases d with ⟨e | i, b⟩ <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem oldEnd_injective (h : Star ends v x) : Function.Injective (oldEnd x) := by
  rintro ⟨e | i, b⟩ ⟨e' | j, b'⟩ hd
  · have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    obtain rfl : e = e' := Subtype.ext h1
    obtain rfl : b = b' := h2
    rfl
  · exact absurd (congrArg Prod.fst hd).symm (e.2 _)
  · exact absurd (congrArg Prod.fst hd) (e'.2 _)
  · have h1 : slot i b = slot j b' := h.edge_injective (congrArg Prod.fst hd :)
    have h2 := congrArg pairOf h1
    have h3 := congrArg sideOf h1
    rw [pairOf_slot, pairOf_slot] at h2
    rw [sideOf_slot, sideOf_slot] at h3
    rw [h2, h3]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem exists_oldEnd (h : Star ends v x) {d : E × Bool} (hd : at' ends d ≠ v) :
    ∃ d', oldEnd x d' = d := by
  rcases d with ⟨e, b⟩
  rcases cases_edge h e with ⟨e', rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(Sum.inl e', b), rfl⟩
  · refine ⟨(Sum.inr (pairOf k), sideOf k), ?_⟩
    simp only [oldEnd, slot_pairOf]
    have h1 : b ≠ (x k).2 := by
      rintro rfl
      exact hd (h.at_eq k)
    have h2 : b = !(x k).2 := by
      revert h1
      cases b <;> cases (x k).2 <;> simp
    rw [h2]
    rfl

omit [Fintype V] in
theorem isFourRegular_split [Fintype (Away x ⊕ Bool)] [DecidableEq (Away x ⊕ Bool)]
    (h : Star ends v x) (h4 : IsFourRegular ends) : IsFourRegular (splitEnds h) := by
  rintro ⟨w, hw⟩
  rw [← h4 w]
  refine card_bij (fun d _ ↦ oldEnd x d) (fun d hd ↦ ?_)
    (fun d _ d' _ hdd ↦ oldEnd_injective h hdd) fun d hd ↦ ?_
  · refine mem_filter.mpr ⟨mem_univ _, (at'_oldEnd h d).trans ?_⟩
    exact congrArg Subtype.val (mem_filter.mp hd).2
  · have hd := (mem_filter.mp hd).2
    obtain ⟨d', rfl⟩ := exists_oldEnd h (hd ▸ hw)
    exact ⟨d', mem_filter.mpr ⟨mem_univ _, Subtype.ext ((at'_oldEnd h d').symm.trans hd)⟩, rfl⟩

omit [Fintype V] in
/-- A cut of the split graph and the cut of the same set in the graph. -/
theorem card_cut_split [Fintype (Away x ⊕ Bool)] [DecidableEq (Away x ⊕ Bool)] (h : Star ends v x)
    (X : Finset {w // w ≠ v}) :
    #(cut ends (X.map (Function.Embedding.subtype _))) = #(cut (splitEnds h) X) +
      #{k | at' ends (flipDir (x k)) ∈ X.map (Function.Embedding.subtype _) ∧
        at' ends (flipDir (x (slot (pairOf k) (!sideOf k)))) ∈
          X.map (Function.Embedding.subtype _)} := by
  set X' := X.map (Function.Embedding.subtype fun w ↦ w ≠ v) with hX'
  have hmem (w : {w // w ≠ v}) : w.1 ∈ X' ↔ w ∈ X :=
    mem_map' (Function.Embedding.subtype fun w ↦ w ≠ v)
  have hv : v ∉ X' := by simp [hX']
  set N : Finset (Fin 4) := {k | at' ends (flipDir (x k)) ∈ X' ∧
    at' ends (flipDir (x (slot (pairOf k) (!sideOf k)))) ∈ X'} with hN
  have h1 : cut ends X' = (cut (splitEnds h) X).image (oldEnd x) ∪ N.image fun k ↦
      flipDir (x k) := by
    ext d
    constructor
    · intro hd
      obtain ⟨h2, h3⟩ := mem_cut.mp hd
      obtain ⟨⟨e | i, b⟩, rfl⟩ := exists_oldEnd h (d := d) fun h4 ↦ hv (h4 ▸ h2)
      · refine mem_union_left _ (mem_image_of_mem _ (mem_cut.mpr ⟨?_, ?_⟩))
        · rwa [← hmem, ← at'_oldEnd]
        · rwa [← hmem]
      · by_cases h4 : at' ends (flipDir (x (slot i (!b)))) ∈ X'
        · refine mem_union_right _ (mem_image.mpr ⟨slot i b, ?_, rfl⟩)
          exact mem_filter.mpr ⟨mem_univ _, h2, by rwa [pairOf_slot, sideOf_slot]⟩
        · refine mem_union_left _ (mem_image_of_mem _ (mem_cut.mpr ⟨?_, ?_⟩))
          · rwa [← hmem, ← at'_oldEnd]
          · rwa [← hmem]
    · intro hd
      rcases mem_union.mp hd with hd | hd
      · obtain ⟨⟨e | i, b⟩, hd', rfl⟩ := mem_image.mp hd
        · obtain ⟨h2, h3⟩ := mem_cut.mp hd'
          rw [← hmem] at h2 h3
          exact mem_cut.mpr ⟨h2, h3⟩
        · obtain ⟨h2, h3⟩ := mem_cut.mp hd'
          rw [← hmem] at h2
          refine mem_cut.mpr ⟨h2, ?_⟩
          simp only [oldEnd, flipDir_flipDir, h.at_eq]
          exact hv
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
        exact mem_cut.mpr ⟨(mem_filter.mp hk).2.1, by rwa [flipDir_flipDir, h.at_eq]⟩
  have h2 : Disjoint ((cut (splitEnds h) X).image (oldEnd x)) (N.image fun k ↦ flipDir (x k)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd'
    obtain ⟨d', hd', h3⟩ := mem_image.mp hd
    have h4 : d' = (Sum.inr (pairOf k), sideOf k) := oldEnd_injective h (h3.trans (by
      simp only [oldEnd, slot_pairOf]))
    subst h4
    have h5 := (mem_cut.mp hd').2
    rw [← hmem] at h5
    exact h5 (mem_filter.mp hk).2.2
  have h3 : Function.Injective fun k ↦ flipDir (x k) := fun j k hjk ↦
    h.edge_injective (congrArg Prod.fst hjk :)
  rw [h1, card_union_of_disjoint h2, card_image_of_injective _ (oldEnd_injective h),
    card_image_of_injective _ h3]

/-- The two edges `x j`, `x k` can be separated from the other two at `v` by a cut of four edges. -/
def IsTight (ends : E → Bool → V) (v : V) (x : Fin 4 → E × Bool) (j k : Fin 4) : Prop :=
  ∃ X : Finset V, v ∉ X ∧ (∀ i, at' ends (flipDir (x i)) ∈ X ↔ i = j ∨ i = k) ∧ #(cut ends X) = 4

private theorem pair_cases (P : Fin 4 → Prop) [DecidablePred P] : (∀ i, P i ↔ i = 0 ∨ i = 1) ∨
    (∀ i, P i ↔ i = 2 ∨ i = 3) ∨ #{k | P k ∧ P (slot (pairOf k) (!sideOf k))} = 0 ∨
    (#{k | P k ∧ P (slot (pairOf k) (!sideOf k))} = 2 ∧ #{k | P k} = 3) ∨
    (#{k | P k ∧ P (slot (pairOf k) (!sideOf k))} = 4 ∧ #{k | P k} = 4) := by
  have h8 : ∀ p : Fin 4 → Bool, (∀ i, p i = true ↔ i = 0 ∨ i = 1) ∨
    (∀ i, p i = true ↔ i = 2 ∨ i = 3) ∨
    #{k | p k = true ∧ p (slot (pairOf k) (!sideOf k)) = true} = 0 ∨
    (#{k | p k = true ∧ p (slot (pairOf k) (!sideOf k)) = true} = 2 ∧ #{k | p k = true} = 3) ∨
    (#{k | p k = true ∧ p (slot (pairOf k) (!sideOf k)) = true} = 4 ∧
      #{k | p k = true} = 4) := by decide
  simpa using h8 fun i ↦ decide (P i)

/-- **A split graph of a 4-edge-connected graph is connected.** -/
theorem isConnected_split [Fintype (Away x ⊕ Bool)] [DecidableEq (Away x ⊕ Bool)]
    (h : Star ends v x) (hc : IsFourEdgeConnected ends) : IsConnected (splitEnds h) := by
  refine isConnected_of_cut fun X h1 h2 ↦ card_pos.mp ?_
  have e1 := card_cut_split h X
  set X' := X.map (Function.Embedding.subtype fun w ↦ w ≠ v) with hX'
  have hv : v ∉ X' := by simp [hX']
  have e2 := card_cut_insert h hv
  have h5 := hc X' (h1.map) fun h ↦ hv (h ▸ mem_univ v)
  have h6 := hc (insert v X') (insert_nonempty _ _) fun h7 ↦ h2 (by
    refine eq_univ_of_forall fun w ↦ ?_
    have := h7 ▸ mem_univ w.1
    rcases mem_insert.mp this with h8 | h8
    · exact absurd h8 w.2
    · exact (mem_map' (Function.Embedding.subtype fun w ↦ w ≠ v)).mp h8)
  rcases pair_cases fun i ↦ at' ends (flipDir (x i)) ∈ X' with h8 | h8 | h8 | ⟨h8, h9⟩ | ⟨h8, h9⟩
  · have h9 : #{k | at' ends (flipDir (x k)) ∈ X' ∧
        at' ends (flipDir (x (slot (pairOf k) (!sideOf k)))) ∈ X'} = 2 := by
      simp only [h8]
      decide
    omega
  · have h9 : #{k | at' ends (flipDir (x k)) ∈ X' ∧
        at' ends (flipDir (x (slot (pairOf k) (!sideOf k)))) ∈ X'} = 2 := by
      simp only [h8]
      decide
    omega
  all_goals omega

/-- **A split graph that is not 4-edge-connected comes from a tight pair.** -/
theorem isTight_of_not [Fintype (Away x ⊕ Bool)] [DecidableEq (Away x ⊕ Bool)]
    (h : Star ends v x) (h4 : IsFourRegular ends) (hc : IsFourEdgeConnected ends)
    (hs : ¬ IsFourEdgeConnected (splitEnds h)) : IsTight ends v x 0 1 ∨ IsTight ends v x 2 3 := by
  simp only [IsFourEdgeConnected, not_forall, not_le] at hs
  obtain ⟨X, h1, h2, h3⟩ := hs
  have e1 := card_cut_split h X
  set X' := X.map (Function.Embedding.subtype fun w ↦ w ≠ v) with hX'
  have hv : v ∉ X' := by simp [hX']
  have e2 := card_cut_insert h hv
  have h5 := hc X' (h1.map) fun h ↦ hv (h ▸ mem_univ v)
  have h6 := hc (insert v X') (insert_nonempty _ _) fun h7 ↦ h2 (by
    refine eq_univ_of_forall fun w ↦ ?_
    have := h7 ▸ mem_univ w.1
    rcases mem_insert.mp this with h8 | h8
    · exact absurd h8 w.2
    · exact (mem_map' (Function.Embedding.subtype fun w ↦ w ≠ v)).mp h8)
  obtain ⟨m, hm⟩ := even_card_cut h4 X'
  have key : (∀ i, at' ends (flipDir (x i)) ∈ X' ↔ i = 0 ∨ i = 1) ∨
      ∀ i, at' ends (flipDir (x i)) ∈ X' ↔ i = 2 ∨ i = 3 := by
    revert e1 e2
    generalize #(cut ends X') = a at *
    generalize #(cut ends (insert v X')) = b at *
    generalize #(cut (splitEnds h) X) = c at *
    intro e1 e2
    rcases pair_cases fun i ↦ at' ends (flipDir (x i)) ∈ X' with h8 | h8 | h8 | ⟨h8, h9⟩ | ⟨h8, h9⟩
    · exact Or.inl h8
    · exact Or.inr h8
    all_goals omega
  have h7 : #(cut ends X') = 4 := by
    have h8 : #{k | at' ends (flipDir (x k)) ∈ X'} = 2 := by
      rcases key with h8 | h8 <;> simp only [h8] <;> decide
    have h9 : #{k | at' ends (flipDir (x k)) ∈ X' ∧
        at' ends (flipDir (x (slot (pairOf k) (!sideOf k)))) ∈ X'} = 2 := by
      rcases key with h8 | h8 <;> simp only [h8] <;> decide
    omega
  rcases key with h8 | h8
  · exact Or.inl ⟨X', hv, h8, h7⟩
  · exact Or.inr ⟨X', hv, h8, h7⟩

/-- **Tight pairs with one common edge do not exist.** -/
theorem not_isTight_of_isTight (h : Star ends v x) (hc : IsFourEdgeConnected ends) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h1 : IsTight ends v x i j) :
    ¬ IsTight ends v x i k := by
  rintro ⟨Y, hvY, hY, cY⟩
  obtain ⟨X, hvX, hX, cX⟩ := h1
  obtain ⟨l, hl⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    clear * -
    revert i j k
    decide
  have h2 := hc (X ∩ Y) ⟨_, mem_inter.mpr ⟨(hX i).mpr (Or.inl rfl), (hY i).mpr (Or.inl rfl)⟩⟩
    fun h3 ↦ hvX (mem_inter.mp (h3 ▸ mem_univ v)).1
  have h3 := card_cut_insert h (X := X ∪ Y) (by simp [hvX, hvY])
  have h4 := hc (insert v (X ∪ Y)) (insert_nonempty _ _) fun h5 ↦ by
    have := h5 ▸ mem_univ (at' ends (flipDir (x l)))
    simp [h.far_ne l, hX, hY, hl] at this
  have h5 : #{m | at' ends (flipDir (x m)) ∈ X ∪ Y} = 3 := by
    simp only [mem_union, hX, hY]
    clear * - hij hik hjk
    revert i j k
    decide
  have h6 := card_cut_inter_add_card_cut_union_le (ends := ends) X Y
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Another order of the edge ends. -/
theorem Star.comp (h : Star ends v x) (π : Equiv.Perm (Fin 4)) : Star ends v (x ∘ π) :=
  ⟨h.edge_injective.comp π.injective, fun d ↦ (h.at_iff d).trans
    ⟨fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩⟩⟩

end

/-- The order `0, 2, 1, 3`, for the pairs `{0, 2}` and `{1, 3}`. -/
def permB : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2

/-- The order `0, 3, 1, 2`, for the pairs `{0, 3}` and `{1, 2}`. -/
def permC : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The order `0, 3, 2, 1`. -/
private def permD : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3

private theorem perm_values :
    ((permB * permB) 0 = 0 ∧ (permB * permB) 1 = 1 ∧ (permB * permB) 2 = 2 ∧
      (permB * permB) 3 = 3) ∧
    ((permB * permC) 0 = 0 ∧ (permB * permC) 1 = 3 ∧ (permB * permC) 2 = 2 ∧
      (permB * permC) 3 = 1) ∧
    ((permD * permB) 0 = 0 ∧ (permD * permB) 1 = 2 ∧
      (permD * permB) 2 = 3 ∧ (permD * permB) 3 = 1) ∧
    ((permD * permC) 0 = 0 ∧ (permD * permC) 1 = 1 ∧
      (permD * permC) 2 = 3 ∧ (permD * permC) 3 = 2) ∧
    (permB 0 = 0 ∧ permB 1 = 2 ∧ permB 2 = 1 ∧ permB 3 = 3) ∧
    (permC 0 = 0 ∧ permC 1 = 3 ∧ permC 2 = 1 ∧ permC 3 = 2) := by
  decide

open Classical in
/-- **At least two of the three ways to split a vertex** of a 4-edge-connected graph give a
4-edge-connected graph. The edge ends are numbered in such a way that these are the pairings
`{0, 2}, {1, 3}` and `{0, 3}, {1, 2}`. -/
theorem exists_admissible [Nontrivial V] (h4 : IsFourRegular ends) (hc : IsFourEdgeConnected ends)
    (v : V) : ∃ x, ∃ h : Star ends v x, IsFourEdgeConnected (splitEnds (h.comp permB)) ∧
      IsFourEdgeConnected (splitEnds (h.comp permC)) := by
  obtain ⟨x, h⟩ := exists_star h4 (hc.far_ne h4) v
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := perm_values
  -- if a splitting fails, one of its pairs is tight
  have good (π : Equiv.Perm (Fin 4)) (y : Fin 4 → E × Bool) (hy : y = x ∘ π) (h' : Star ends v y)
      (a b c d : Fin 4) (hd : π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = d)
      (t1 : ¬ IsTight ends v x a b) (t2 : ¬ IsTight ends v x c d) :
      IsFourEdgeConnected (splitEnds h') := by
    subst hy
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
    have hre (j k : Fin 4) (ht : IsTight ends v (x ∘ π) j k) : IsTight ends v x (π j) (π k) := by
      obtain ⟨X, h2, h3, h5⟩ := ht
      refine ⟨X, h2, fun i ↦ ?_, h5⟩
      have := h3 (π.symm i)
      simpa [Equiv.symm_apply_eq] using this
    by_contra hπ
    exact (isTight_of_not h' h4 hc hπ).elim (fun t ↦ t1 (hre _ _ t)) fun t ↦ t2 (hre _ _ t)
  have hsymm {j k : Fin 4} (ht : IsTight ends v x j k) : IsTight ends v x k j := by
    obtain ⟨X, h2, h3, h5⟩ := ht
    exact ⟨X, h2, fun i ↦ (h3 i).trans or_comm, h5⟩
  have no (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t1 : IsTight ends v x i j)
      (t2 : IsTight ends v x i k) : False := not_isTight_of_isTight h hc hij hik hjk t1 t2
  -- the two pairs of a pairing exclude the pairs of the other pairings
  by_cases tB : IsTight ends v x 0 2 ∨ IsTight ends v x 1 3
  · have n01 : ¬ IsTight ends v x 0 1 := fun t ↦ tB.elim
      (no 0 1 2 (by decide) (by decide) (by decide) t)
      (no 1 0 3 (by decide) (by decide) (by decide) (hsymm t))
    have n23 : ¬ IsTight ends v x 2 3 := fun t ↦ tB.elim
      (fun t' ↦ no 2 3 0 (by decide) (by decide) (by decide) t (hsymm t'))
      (fun t' ↦ no 3 2 1 (by decide) (by decide) (by decide) (hsymm t) (hsymm t'))
    have n03 : ¬ IsTight ends v x 0 3 := fun t ↦ tB.elim
      (no 0 3 2 (by decide) (by decide) (by decide) t)
      (fun t' ↦ no 3 0 1 (by decide) (by decide) (by decide) (hsymm t) (hsymm t'))
    have n12 : ¬ IsTight ends v x 1 2 := fun t ↦ tB.elim
      (fun t' ↦ no 2 1 0 (by decide) (by decide) (by decide) (hsymm t) (hsymm t'))
      (no 1 2 3 (by decide) (by decide) (by decide) t)
    exact ⟨x ∘ permB, h.comp permB,
      good (permB * permB) ((x ∘ permB) ∘ permB) rfl ((h.comp permB).comp permB) 0 1 2 3 e1
        n01 n23,
      good (permB * permC) ((x ∘ permB) ∘ permC) rfl ((h.comp permB).comp permC) 0 3 2 1 e2
        n03 fun t ↦ n12 (hsymm t)⟩
  by_cases tC : IsTight ends v x 0 3 ∨ IsTight ends v x 1 2
  · have n01 : ¬ IsTight ends v x 0 1 := fun t ↦ tC.elim
      (no 0 1 3 (by decide) (by decide) (by decide) t)
      (no 1 0 2 (by decide) (by decide) (by decide) (hsymm t))
    have n23 : ¬ IsTight ends v x 2 3 := fun t ↦ tC.elim
      (fun t' ↦ no 3 2 0 (by decide) (by decide) (by decide) (hsymm t) (hsymm t'))
      (fun t' ↦ no 2 3 1 (by decide) (by decide) (by decide) t (hsymm t'))
    rw [not_or] at tB
    exact ⟨x ∘ permD, h.comp permD,
      good (permD * permB) ((x ∘ permD) ∘ permB) rfl ((h.comp permD).comp permB) 0 2 3 1 e3 tB.1
        fun t ↦ tB.2 (hsymm t),
      good (permD * permC) ((x ∘ permD) ∘ permC) rfl ((h.comp permD).comp permC) 0 1 3 2 e4 n01
        fun t ↦ n23 (hsymm t)⟩
  rw [not_or] at tB tC
  exact ⟨x, h, good permB _ rfl _ 0 2 1 3 e5 tB.1 tB.2, good permC _ rfl _ 0 3 1 2 e6 tC.1 tC.2⟩

end ManyBody.EulerianState
