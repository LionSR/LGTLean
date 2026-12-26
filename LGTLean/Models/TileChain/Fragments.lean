/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TileChain.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The fragments of the tile chain: there are `2^ℓ`

arXiv:2602.10205v1, `RK_models.tex`, line 1179, states that the sector of the six-vertex ladder
with the dimension `∼ 2.73^ℓ` "fractures into `∼ 1.62^ℓ` disconnected sectors". The number
`1.62^ℓ` is that of the values of the conserved quantities named there, the projectors `Π_I` onto
the tile `T` at the sites `I`, `I + 1` (lines 1353-1370). They are counted by the Fibonacci
numbers.

**The disconnected sectors are more: on the open chain of length `ℓ` there are exactly `2^ℓ`**
(`card_fragment`). A tile `T` cuts the chain, and in each piece between two of them the number of
tiles `A` minus that of `B` is conserved separately. The source has this charge for the whole chain
only (`eqn:tilechain_charge`).

A *fragment* is a connected component of the graph of tilings by `A`, `B`, `S`, `T` in which two of
them are joined if the Hamiltonian has a matrix element between them (`moveGraph_adj_iff`). Two
tilings are in the same fragment exactly if they have the same normal form (`reachable_iff`), in
which every `S` is replaced by `AB` and the tiles `A` are to the left of the tiles `B` in each
piece. Further operators commute with all terms of the Hamiltonian, for example the exchange of `A`
and `B` in one piece, so that some fragments split into smaller invariant subspaces, which are not
spanned by tilings. This is not considered here.
-/

open Finset

namespace LGT.TileChain

open Tile

/-! ### The moves in the second basis -/

/-- One exchange of `AB` or `BA` with the tile `S`, in this direction. -/
inductive Move : List Tile → List Tile → Prop
  | ab (w : List Tile) : Move (A :: B :: w) (long false :: w)
  | ba (w : List Tile) : Move (B :: A :: w) (long false :: w)
  | cons (a : Tile) {w w' : List Tile} : Move w w' → Move (a :: w) (a :: w')

theorem Move.ne {w w' : List Tile} (h : Move w w') : w ≠ w' := by
  induction h with
  | ab w => simp
  | ba w => simp
  | cons a _ ih => simpa using ih

theorem Move.len_eq {w w' : List Tile} (h : Move w w') : len w = len w' := by
  induction h with
  | ab w => simp [Tile.length]; omega
  | ba w => simp [Tile.length]; omega
  | cons a _ ih => simp [ih]

theorem mem_moves {n : ℕ} {w w' : List Tile} (h : w' ∈ moves [false] n w) :
    (Move w w' ∨ Move w' w) ∧ n + 2 ≤ len w := by
  induction n, w using active.induct generalizing w' with
  | case1 n => cases n <;> simp [moves] at h
  | case2 w =>
    simp only [moves, List.map_cons, List.map_nil, List.mem_singleton] at h
    subst h
    exact ⟨.inl (.ab w), by simp [Tile.length]; omega⟩
  | case3 w =>
    simp only [moves, List.map_cons, List.map_nil, List.mem_singleton] at h
    subst h
    exact ⟨.inl (.ba w), by simp [Tile.length]; omega⟩
  | case4 b w =>
    cases b
    · simp only [moves, ite_true, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl
      · exact ⟨.inr (.ab w), by simp [Tile.length]⟩
      · exact ⟨.inr (.ba w), by simp [Tile.length]⟩
    · simp [moves] at h
  | case5 w h1 h2 h3 h4 =>
    rcases w with _ | ⟨_ | _ | b, _ | ⟨_ | _ | b', w⟩⟩
    all_goals first
      | exact (h1 rfl).elim
      | exact (h2 _ rfl).elim
      | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim
      | simp [moves] at h
  | case6 n w ih =>
    simp only [moves, List.mem_map] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hv
    exact ⟨h1.imp (.cons _) (.cons _), by simp [Tile.length]; omega⟩
  | case7 n w ih =>
    simp only [moves, List.mem_map] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hv
    exact ⟨h1.imp (.cons _) (.cons _), by simp [Tile.length]; omega⟩
  | case8 b w => simp [moves] at h
  | case9 n b w ih =>
    simp only [moves, List.mem_map] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hv
    exact ⟨h1.imp (.cons _) (.cons _), by simp [Tile.length]; omega⟩

theorem exists_cons_mem_moves (a : Tile) {n : ℕ} {w w' : List Tile} (h : w' ∈ moves [false] n w) :
    a :: w' ∈ moves [false] (a.length + n) (a :: w) := by
  rcases a with _ | _ | b
  · rw [show A.length + n = n + 1 from add_comm _ _, moves]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  · rw [show B.length + n = n + 1 from add_comm _ _, moves]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  · rw [show (long b).length + n = n + 2 from add_comm _ _, moves]
    exact List.mem_map.2 ⟨_, h, rfl⟩

theorem Move.exists_mem_moves {w w' : List Tile} (h : Move w w') :
    (∃ n, w' ∈ moves [false] n w) ∧ ∃ n, w ∈ moves [false] n w' := by
  induction h with
  | ab w => exact ⟨⟨0, by simp [moves]⟩, ⟨0, by simp [moves]⟩⟩
  | ba w => exact ⟨⟨0, by simp [moves]⟩, ⟨0, by simp [moves]⟩⟩
  | cons a _ ih =>
    obtain ⟨⟨n, h1⟩, m, h2⟩ := ih
    exact ⟨⟨_, exists_cons_mem_moves a h1⟩, ⟨_, exists_cons_mem_moves a h2⟩⟩

/-! ### The graph of tilings -/

/-- The tilings of a chain of length `ℓ`. -/
abbrev Tiling (ℓ : ℕ) : Type := {w : List Tile // len w = ℓ}

/-- The graph of tilings by `A`, `B`, `S`, `T`, with an edge for each exchange. -/
def moveGraph (ℓ : ℕ) : SimpleGraph (Tiling ℓ) where
  Adj w w' := Move w.val w'.val ∨ Move w'.val w.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h ↦ h.ne rfl) fun h ↦ h.ne rfl⟩

/-- The matrix element of the Hamiltonian between two states of the second basis. -/
noncomputable def element (ℓ : ℕ) (t V : ℝ) (w w' : List Tile) : ℂ :=
  mix (hamiltonian ℓ t V (mixWord w)) w'

theorem element_eq (ℓ : ℕ) (t V : ℝ) {w w' : List Tile} (h : w ≠ w') :
    element ℓ t V w w' =
      -(t * (√2 : ℝ)) * ∑ n ∈ range (ℓ - 1), ((moves [false] n w).count w' : ℂ) := by
  have h1 (n : ℕ) : mix (mix (vec (moves [false] n w))) = vec (moves [false] n w) := mix_mix _
  have h2 (n : ℕ) : (mix (if active n w then mixWord w else 0)) w' = 0 := by
    split_ifs
    · rw [← mix_single, mix_mix, Finsupp.single_eq_of_ne h.symm]
    · simp
  rw [element, hamiltonian, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, kinetic_mixWord,
    potential_mixWord, map_add, map_smul, map_smul, map_smul, h1, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, h2, vec_apply]
  simp only [smul_eq_mul]
  ring

/-- **Two different states of the second basis are joined exactly if the Hamiltonian has a matrix
element between them.** -/
theorem moveGraph_adj_iff {ℓ : ℕ} {t : ℝ} (ht : t ≠ 0) (V : ℝ) {w w' : Tiling ℓ} (h : w ≠ w') :
    (moveGraph ℓ).Adj w w' ↔ element ℓ t V w.val w'.val ≠ 0 := by
  have h' : w.val ≠ w'.val := fun e ↦ h (Subtype.ext e)
  rw [element_eq ℓ t V h', ← Nat.cast_sum]
  have h2 : (-(t * (√2 : ℝ)) : ℂ) ≠ 0 := by simp [ht]
  rw [mul_ne_zero_iff, and_iff_right h2, Nat.cast_ne_zero, Ne, sum_eq_zero_iff]
  push Not
  constructor
  · intro h3
    obtain ⟨n, hn⟩ := h3.elim (fun h ↦ h.exists_mem_moves.1) fun h ↦ h.exists_mem_moves.2
    have h4 := (mem_moves hn).2
    rw [w.property] at h4
    exact ⟨n, mem_range.2 (by omega), (List.count_pos_iff.2 hn).ne'⟩
  · rintro ⟨n, -, hn⟩
    exact (mem_moves (List.count_pos_iff.1 (Nat.pos_of_ne_zero hn))).1

/-! ### The normal form -/

/-- Put a tile `B` behind the tiles `A` at the beginning. -/
def insertB : List Tile → List Tile
  | A :: w => A :: insertB w
  | w => B :: w

/-- The normal form: every `S` is replaced by `AB`, and between two tiles `T` all `A` are moved to
the left of all `B`. -/
def normal : List Tile → List Tile
  | [] => []
  | A :: w => A :: normal w
  | B :: w => insertB (normal w)
  | long false :: w => A :: insertB (normal w)
  | long true :: w => long true :: normal w

@[simp] theorem len_insertB (w : List Tile) : len (insertB w) = len w + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with _ | _ | b
    · simp [insertB, ih]; omega
    · simp [insertB, Tile.length]; omega
    · simp [insertB, Tile.length]; omega

@[simp] theorem len_normal (w : List Tile) : len (normal w) = len w := by
  induction w using normal.induct <;> simp_all [normal, Tile.length] <;> omega

theorem Move.normal_eq {w w' : List Tile} (h : Move w w') : normal w = normal w' := by
  induction h with
  | ab w => rfl
  | ba w => rfl
  | cons a _ ih => rcases a with _ | _ | _ | _ <;> simp [normal, ih]

/-- Two arrangements are connected by moves. -/
abbrev Connected (w w' : List Tile) : Prop := Relation.EqvGen Move w w'

theorem Connected.cons (a : Tile) {w w' : List Tile} (h : Connected w w') :
    Connected (a :: w) (a :: w') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.cons a h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem connected_insertB (w : List Tile) : Connected (B :: w) (insertB w) := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    rcases a with _ | _ | b
    · exact .trans _ (long false :: w) _ (.rel _ _ (.ba w))
        (.trans _ (A :: B :: w) _ (.symm _ _ (.rel _ _ (.ab w))) (Connected.cons A ih))
    · exact .refl _
    · exact .refl _

/-- Every arrangement is connected with its normal form. -/
theorem connected_normal (w : List Tile) : Connected w (normal w) := by
  induction w using normal.induct with
  | case1 => exact .refl _
  | case2 w ih => exact ih.cons A
  | case3 w ih => exact .trans _ _ _ (ih.cons B) (connected_insertB _)
  | case4 w ih =>
    exact .trans _ (A :: B :: w) _ (.symm _ _ (.rel _ _ (.ab w)))
      (Connected.cons A (.trans _ _ _ (ih.cons B) (connected_insertB _)))
  | case5 w ih => exact ih.cons (long true)

theorem Connected.reachable {ℓ : ℕ} {w w' : List Tile} (h : Connected w w') :
    ∀ (hw : len w = ℓ) (hw' : len w' = ℓ), (moveGraph ℓ).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ := by
  have hlen {v v' : List Tile} (h : Connected v v') : len v = len v' := by
    induction h with
    | rel _ _ h => exact h.len_eq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  induction h with
  | rel _ _ h => exact fun _ _ ↦ SimpleGraph.Adj.reachable (.inl h)
  | refl _ => exact fun _ _ ↦ .refl _
  | symm _ _ _ ih => exact fun hw hw' ↦ (ih hw' hw).symm
  | trans _ y _ h1 _ ih1 ih2 =>
    exact fun hw hw' ↦ (ih1 hw ((hlen h1).symm.trans hw)).trans (ih2 _ hw')

theorem normal_eq_of_reachable {ℓ : ℕ} {w w' : Tiling ℓ} (h : (moveGraph ℓ).Reachable w w') :
    normal w.val = normal w'.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h.elim (fun h ↦ h.normal_eq) fun h ↦ h.normal_eq.symm).trans ih

/-- Two tilings are in the same fragment exactly if they have the same normal form. -/
theorem reachable_iff {ℓ : ℕ} (w w' : Tiling ℓ) :
    (moveGraph ℓ).Reachable w w' ↔ normal w.val = normal w'.val := by
  refine ⟨normal_eq_of_reachable, fun h ↦ ?_⟩
  have h1 := (connected_normal w.val).reachable w.property ((len_normal _).trans w.property)
  have h2 := (connected_normal w'.val).reachable w'.property ((len_normal _).trans w'.property)
  have h3 : (⟨normal w.val, (len_normal _).trans w.property⟩ : Tiling ℓ) =
    ⟨normal w'.val, (len_normal _).trans w'.property⟩ := Subtype.ext h
  rw [h3] at h1
  exact h1.trans h2.symm

/-! ### The number of fragments -/

/-- The normal forms of length `n`, and those among them that do not begin with `A`. -/
def normalFormsPair : ℕ → Finset (List Tile) × Finset (List Tile)
  | 0 => ({[]}, {[]})
  | 1 => ({[A], [B]}, {[B]})
  | n + 2 =>
    let b := (normalFormsPair (n + 1)).2.image (B :: ·) ∪
      (normalFormsPair n).1.image (long true :: ·)
    ((normalFormsPair (n + 1)).1.image (A :: ·) ∪ b, b)

/-- The normal forms of length `n`. -/
def normalForms (n : ℕ) : Finset (List Tile) := (normalFormsPair n).1

theorem normal_insertB (w : List Tile) : normal (insertB w) = insertB (normal w) := by
  induction w with
  | nil => rfl
  | cons a w ih => rcases a with _ | _ | _ <;> simp [insertB, normal, ih]

/-- The normal form is a normal form. -/
theorem normal_normal (w : List Tile) : normal (normal w) = normal w := by
  induction w using normal.induct <;> simp_all [normal, normal_insertB]

/-- `B` can be put in front of a normal form exactly if this does not begin with `A`. -/
theorem normal_eq_self_B {w : List Tile} :
    normal (B :: w) = B :: w ↔ normal w = w ∧ insertB w = B :: w := by
  constructor
  · intro h
    have h1 : insertB (normal w) = B :: w := h
    have h2 : normal w = w := by
      rcases h3 : normal w with _ | ⟨_ | _ | _, v⟩ <;> rw [h3] at h1 <;> simp [insertB] at h1 <;>
        simp [h1]
    exact ⟨h2, by rwa [h2] at h1⟩
  · rintro ⟨h1, h2⟩
    rw [normal, h1, h2]

theorem normal_ne_long_false (w : List Tile) : normal (long false :: w) ≠ long false :: w := by
  simp [normal]

theorem mem_normalFormsPair (n : ℕ) :
    (∀ w, w ∈ (normalFormsPair n).1 ↔ len w = n ∧ normal w = w) ∧
      ∀ w, w ∈ (normalFormsPair n).2 ↔ (len w = n ∧ normal w = w) ∧ insertB w = B :: w := by
  induction n using normalFormsPair.induct with
  | case1 =>
    constructor <;> intro w <;> rcases w with _ | ⟨_ | _ | _, w⟩ <;>
      simp [normalFormsPair, Tile.length, normal, insertB]
  | case2 =>
    have h0 (w : List Tile) : 1 + len w = 1 ↔ w = [] := by
      rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [Tile.length]
    have h0' (w : List Tile) : ¬ 2 + len w = 1 := by omega
    constructor <;> intro w <;> rcases w with _ | ⟨_ | _ | b, w⟩ <;>
      simp only [normalFormsPair, mem_insert, mem_singleton, len_cons, Tile.length, h0, h0',
        len_nil, List.cons.injEq, reduceCtorEq, false_and, true_and, false_or, or_false,
        iff_self, insertB, and_true, and_false, zero_ne_one] <;>
      (constructor
       · rintro rfl; simp [normal, insertB]
       · intro h; simp_all)
  | case3 n ih1 ih2 =>
    have hb (w : List Tile) : w ∈ (normalFormsPair (n + 2)).2 ↔
        (len w = n + 2 ∧ normal w = w) ∧ insertB w = B :: w := by
      simp only [normalFormsPair, mem_union, mem_image, ih1.2, ih2.1]
      rcases w with _ | ⟨_ | _ | b, w⟩
      · simp
      · simp [insertB]
      · simp only [List.cons.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false,
          true_and, exists_eq_right, len_cons, Tile.length, normal_eq_self_B, insertB, and_true]
        rw [and_assoc]
        exact and_congr_left fun _ ↦ by omega
      · cases b
        · simp [normal_ne_long_false]
        · simp only [List.cons.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or,
            true_and, exists_eq_right, len_cons, Tile.length, normal, insertB, and_true]
          exact and_congr_left fun _ ↦ by omega
    refine ⟨fun w ↦ ?_, hb⟩
    have h1 : w ∈ (normalFormsPair (n + 2)).1 ↔
        (∃ v ∈ (normalFormsPair (n + 1)).1, A :: v = w) ∨ w ∈ (normalFormsPair (n + 2)).2 := by
      simp only [normalFormsPair, mem_union, mem_image]
    rw [h1, hb]
    simp only [ih1.1]
    rcases w with _ | ⟨_ | _ | b, w⟩
    · simp
    · simp only [List.cons.injEq, true_and, exists_eq_right, insertB, reduceCtorEq, false_and,
        and_false, or_false, len_cons, Tile.length, normal]
      exact and_congr_left fun _ ↦ by omega
    · simp [insertB]
    · simp [insertB]

theorem mem_normalForms {n : ℕ} {w : List Tile} :
    w ∈ normalForms n ↔ len w = n ∧ normal w = w := (mem_normalFormsPair n).1 w

theorem card_normalFormsPair (n : ℕ) :
    (normalFormsPair (n + 1)).2.card = 2 ^ n ∧ (normalFormsPair n).1.card = 2 ^ n ∧
      (normalFormsPair (n + 1)).1.card = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hB : (normalFormsPair (n + 2)).2.card = 2 ^ (n + 1) := by
      rw [normalFormsPair, card_union_of_disjoint, card_image_of_injective _ List.cons_injective,
        card_image_of_injective _ List.cons_injective, h1, h2]
      · ring
      · simp only [disjoint_left, mem_image, not_exists, not_and]
        rintro _ ⟨v, _, rfl⟩ u _
        simp
    refine ⟨hB, h3, ?_⟩
    have h4 : (normalFormsPair (n + 2)).1 =
      (normalFormsPair (n + 1)).1.image (A :: ·) ∪ (normalFormsPair (n + 2)).2 := rfl
    rw [h4, card_union_of_disjoint, card_image_of_injective _ List.cons_injective, h3, hB]
    · ring
    · simp only [disjoint_left, mem_image]
      rintro _ ⟨v, _, rfl⟩ h
      have := ((mem_normalFormsPair (n + 2)).2 _).1 h
      simp [insertB] at this

/-- The fragments: the connected components of the graph of tilings. -/
abbrev Fragment (ℓ : ℕ) : Type := (moveGraph ℓ).ConnectedComponent

/-- The normal form of the tilings in a fragment. -/
def Fragment.normal {ℓ : ℕ} : Fragment ℓ → normalForms ℓ :=
  SimpleGraph.ConnectedComponent.lift
    (fun w ↦ ⟨TileChain.normal w.val, mem_normalForms.2
      ⟨(len_normal _).trans w.property, normal_normal _⟩⟩)
    fun _ _ p _ ↦ Subtype.ext (normal_eq_of_reachable ⟨p⟩)

theorem Fragment.normal_bijective {ℓ : ℕ} : Function.Bijective (Fragment.normal (ℓ := ℓ)) := by
  constructor
  · intro F G
    induction F using SimpleGraph.ConnectedComponent.ind with
    | h w =>
      induction G using SimpleGraph.ConnectedComponent.ind with
      | h w' =>
        intro h
        exact SimpleGraph.ConnectedComponent.sound ((reachable_iff w w').2 (congrArg Subtype.val h))
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := mem_normalForms.1 hw
    exact ⟨(moveGraph ℓ).connectedComponentMk ⟨w, h1⟩, Subtype.ext h2⟩

/-- **There are exactly `2^ℓ` fragments** of the open chain of length `ℓ`. -/
theorem card_fragment (ℓ : ℕ) : Nat.card (Fragment ℓ) = 2 ^ ℓ := by
  rw [Nat.card_eq_of_bijective _ Fragment.normal_bijective, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  exact (card_normalFormsPair ℓ).2.1

end LGT.TileChain
