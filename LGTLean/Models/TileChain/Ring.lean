/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TileChain.Growth

/-!
# The fragments of the tile chain on a ring

The tile chain of `LGTLean/Models/TileChain/Defs.lean` with periodic boundary conditions: the last
and the first site are neighbours as well, so that a long tile can cover the bond between them, and
`AB`, `BA` on this bond are exchanged with `S` (`RingMove`). This is the geometry of the six-vertex
model on a narrow torus in arXiv:2602.10205v1, `RK_models.tex`, for which the source writes the
Hamiltonian only with the terms of an open chain (line 865). The moves here are those of the open
chain in every position on the ring; that they are the matrix elements of the Hamiltonian is proved
for the open chain only (`moveGraph_adj_iff`).

**On the ring of length `ℓ ≥ 2` there are `2^ℓ + ℓ - 1` fragments** (`card_ringFragment`).

**The proof.** A ring without tiles `T` is labelled by its number of tiles `A` minus that of `B`,
which gives `ℓ + 1` fragments. If a tile `T` covers the bond between the last and the first site,
the others form an open chain of length `ℓ - 2`, which gives `2^{ℓ-2}` fragments. Otherwise the ring
is read from its first tile `T` on; the label consists of the position `p` of this tile and the
normal form `u` of the open chain of length `ℓ - 2` that follows (`cutLabel`), where the part of `u`
behind its last tile `T` has at least the length `p`. There are `3 · 2^{ℓ-2} - 2` such pairs
(`sum_tail`).
-/

open Finset

namespace LGT.TileChain

open Tile

/-! ### Connected arrangements -/

theorem Move.append_right {w w' : List Tile} (h : Move w w') (z : List Tile) :
    Move (w ++ z) (w' ++ z) := by
  induction h with
  | ab w => exact .ab _
  | ba w => exact .ba _
  | cons a _ ih => exact .cons a ih

theorem Move.append_left {w w' : List Tile} (h : Move w w') (z : List Tile) :
    Move (z ++ w) (z ++ w') := by
  induction z with
  | nil => exact h
  | cons a z ih => exact .cons a ih

theorem connected_iff {w w' : List Tile} : Connected w w' ↔ normal w = normal w' := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact h.normal_eq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  · intro h
    refine .trans _ _ _ (connected_normal w) ?_
    rw [h]
    exact .symm _ _ (connected_normal w')

theorem Connected.append_left {w w' : List Tile} (h : Connected w w') (z : List Tile) :
    Connected (z ++ w) (z ++ w') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.append_left z)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem Connected.append_right {w w' : List Tile} (h : Connected w w') (z : List Tile) :
    Connected (w ++ z) (w' ++ z) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.append_right z)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2

@[simp] theorem len_append (w w' : List Tile) : len (w ++ w') = len w + len w' := by
  simp [len]

theorem connected_swap (y x : List Tile) :
    Connected (y ++ A :: B :: x) (y ++ B :: A :: x) :=
  Connected.append_left (.trans _ _ _ (.rel _ _ (.ab x)) (.symm _ _ (.rel _ _ (.ba x)))) y

/-! ### Tilings of a ring -/

/-- An arrangement of tiles on a ring: either no tile covers the bond between the last site and the
first site, or a long tile does, and the others form an arrangement on the sites between. -/
inductive RingState
  | cut (w : List Tile)
  | across (b : Bool) (w : List Tile)

open RingState

/-- The length of the ring. -/
def RingState.length : RingState → ℕ
  | cut w => len w
  | across _ w => len w + 2

/-- One exchange of `AB` or `BA` with `S` on the ring, in this direction. -/
inductive RingMove : RingState → RingState → Prop
  | cut {w w' : List Tile} : Move w w' → RingMove (cut w) (cut w')
  | across (b : Bool) {w w' : List Tile} : Move w w' → RingMove (across b w) (across b w')
  | ab (w : List Tile) : RingMove (cut (B :: w ++ [A])) (across false w)
  | ba (w : List Tile) : RingMove (cut (A :: w ++ [B])) (across false w)

theorem RingMove.ne {s s' : RingState} (h : RingMove s s') : s ≠ s' := by
  cases h with
  | cut h => simpa using h.ne
  | across b h => simpa using h.ne
  | ab w => simp
  | ba w => simp

theorem RingMove.length_eq {s s' : RingState} (h : RingMove s s') : s.length = s'.length := by
  cases h with
  | cut h => exact h.len_eq
  | across b h => simp [RingState.length, h.len_eq]
  | ab w => simp [RingState.length, Tile.length]; omega
  | ba w => simp [RingState.length, Tile.length]; omega

/-- Two arrangements on a ring are connected by moves. -/
abbrev RingConnected (s s' : RingState) : Prop := Relation.EqvGen RingMove s s'

theorem Connected.cut {w w' : List Tile} (h : Connected w w') :
    RingConnected (cut w) (cut w') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.cut h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem Connected.across (b : Bool) {w w' : List Tile} (h : Connected w w') :
    RingConnected (across b w) (across b w') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.across b h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2

/-! ### Rotating a tile `T` to the beginning -/

/-- The ring with the tile `T` followed by the arrangements `z` and `u`, cut at the distance `p`
from the end of `u`. -/
def rotate (p : ℕ) (z : List Tile) : List Tile → RingState
  | [] => cut (long true :: z)
  | a :: w =>
    if p ≤ len w then rotate p (z ++ [a]) w
    else if p = len (a :: w) then cut (a :: w ++ long true :: z)
    else across (a = long true) (w ++ long true :: z)

theorem rotate_append (x y z : List Tile) :
    rotate (len x) z (y ++ x) = cut (x ++ long true :: (z ++ y)) := by
  induction y generalizing z with
  | nil =>
    rcases x with _ | ⟨a, x⟩
    · simp [rotate]
    · have h : ¬ len (a :: x) ≤ len x := by rcases a with _ | _ | _ <;> simp [Tile.length]
      rw [List.nil_append, rotate, ite_eq_right h, ite_eq_left rfl, List.append_nil]
  | cons a y ih =>
    rw [List.cons_append, rotate, ite_eq_left (by simp), ih]
    simp

theorem rotate_move_left {z z' : List Tile} (h : Move z z') (p : ℕ) (u : List Tile) :
    RingConnected (rotate p z u) (rotate p z' u) := by
  induction u generalizing z z' with
  | nil => exact .rel _ _ (.cut (.cons _ h))
  | cons a w ih =>
    simp only [rotate]
    split_ifs
    · exact ih (h.append_right _)
    · exact .rel _ _ (.cut (Move.append_left (.cons _ h) (a :: w)))
    · exact .rel _ _ (.across _ (Move.append_left (.cons _ h) w))

theorem rotate_move {u u' : List Tile} (h : Move u u') (p : ℕ) (hp : p ≤ len u)
    (z : List Tile) : RingConnected (rotate p z u) (rotate p z u') := by
  induction h generalizing z with
  | ab w =>
    simp only [len_cons, Tile.length] at hp
    rcases (show p ≤ len w ∨ p = 1 + len w ∨ p = 2 + len w by omega) with h | rfl | rfl
    · have h1 : rotate p z (A :: B :: w) = rotate p (z ++ [A, B]) w := by
        rw [rotate, ite_eq_left (by simp [Tile.length]; omega), rotate, ite_eq_left h]
        simp
      rw [h1, rotate, ite_eq_left h]
      exact rotate_move_left (Move.append_left (.ab []) z) p w
    · have h1 : rotate (1 + len w) z (A :: B :: w) = cut (B :: (w ++ long true :: z) ++ [A]) := by
        rw [rotate, ite_eq_left (by simp [Tile.length]), rotate, ite_eq_right (by omega),
          ite_eq_left (by simp [Tile.length])]
        simp
      have h2 : rotate (1 + len w) z (long false :: w) = across false (w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by omega), ite_eq_right (by simp [Tile.length])]
        simp
      rw [h1, h2]
      exact .rel _ _ (.ab _)
    · have h1 : rotate (2 + len w) z (A :: B :: w) = cut (A :: B :: w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by simp [Tile.length]),
          ite_eq_left (by simp [Tile.length]; omega)]
      have h2 : rotate (2 + len w) z (long false :: w) =
          cut (long false :: w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by omega), ite_eq_left (by simp [Tile.length])]
      rw [h1, h2]
      exact .rel _ _ (.cut (.ab _))
  | ba w =>
    simp only [len_cons, Tile.length] at hp
    rcases (show p ≤ len w ∨ p = 1 + len w ∨ p = 2 + len w by omega) with h | rfl | rfl
    · have h1 : rotate p z (B :: A :: w) = rotate p (z ++ [B, A]) w := by
        rw [rotate, ite_eq_left (by simp [Tile.length]; omega), rotate, ite_eq_left h]
        simp
      rw [h1, rotate, ite_eq_left h]
      exact rotate_move_left (Move.append_left (.ba []) z) p w
    · have h1 : rotate (1 + len w) z (B :: A :: w) = cut (A :: (w ++ long true :: z) ++ [B]) := by
        rw [rotate, ite_eq_left (by simp [Tile.length]), rotate, ite_eq_right (by omega),
          ite_eq_left (by simp [Tile.length])]
        simp
      have h2 : rotate (1 + len w) z (long false :: w) = across false (w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by omega), ite_eq_right (by simp [Tile.length])]
        simp
      rw [h1, h2]
      exact .rel _ _ (.ba _)
    · have h1 : rotate (2 + len w) z (B :: A :: w) = cut (B :: A :: w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by simp [Tile.length]),
          ite_eq_left (by simp [Tile.length]; omega)]
      have h2 : rotate (2 + len w) z (long false :: w) =
          cut (long false :: w ++ long true :: z) := by
        rw [rotate, ite_eq_right (by omega), ite_eq_left (by simp [Tile.length])]
      rw [h1, h2]
      exact .rel _ _ (.cut (.ba _))
  | cons a h ih =>
    rename_i w w'
    have hl := (Move.cons a h).len_eq
    rw [rotate, rotate, hl, h.len_eq]
    by_cases h1 : p ≤ len w'
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact ih (h1.trans h.len_eq.ge) _
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : p = len (a :: w')
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact .rel _ _ (.cut ((Move.cons a h).append_right _))
      · rw [ite_eq_right h2, ite_eq_right h2]
        exact .rel _ _ (.across _ (h.append_right _))

theorem Connected.len_eq {w w' : List Tile} (h : Connected w w') : len w = len w' := by
  rw [← len_normal w, connected_iff.1 h, len_normal]

theorem rotate_connected {u u' : List Tile} (h : Connected u u') (p : ℕ) (hp : p ≤ len u)
    (z : List Tile) : RingConnected (rotate p z u) (rotate p z u') := by
  induction h with
  | rel _ _ h => exact rotate_move h p hp z
  | refl _ => exact .refl _
  | symm _ _ h ih => exact .symm _ _ (ih (hp.trans (Connected.len_eq h).ge))
  | trans _ _ _ h _ h1 h2 => exact .trans _ _ _ (h1 hp) (h2 (hp.trans (Connected.len_eq h).le))

/-! ### The label of a fragment -/

/-- The labels: the normal form of a ring without tiles `T`; the position of the first tile `T` and
the normal form of the rest, read from there; the normal form of the rest if a tile `T` covers the
bond between the last and the first site. -/
abbrev Label : Type := List Tile ⊕ (ℕ × List Tile) ⊕ List Tile

/-- The label of the arrangement `x ++ w`, where `x` has no tiles `T`. -/
def cutLabel (x : List Tile) : List Tile → Label
  | [] => .inl (normal x)
  | long true :: y => .inr (.inl (len x, normal (y ++ x)))
  | a :: w => cutLabel (x ++ [a]) w

/-- The label of an arrangement on the ring. -/
def label : RingState → Label
  | cut w => cutLabel [] w
  | across false w => cutLabel [] (A :: w ++ [B])
  | across true w => .inr (.inr (normal w))

theorem cutLabel_of_not_mem {w : List Tile} (h : long true ∉ w) (x : List Tile) :
    cutLabel x w = .inl (normal (x ++ w)) := by
  induction w generalizing x with
  | nil => simp [cutLabel]
  | cons a w ih =>
    have h1 : long true ∉ w := fun h' ↦ h (List.mem_cons_of_mem _ h')
    rcases a with _ | _ | _ | _
    · rw [cutLabel, ih h1] <;> simp
    · rw [cutLabel, ih h1] <;> simp
    · rw [cutLabel, ih h1] <;> simp
    · simp at h

theorem cutLabel_append {w : List Tile} (h : long true ∉ w) (x y : List Tile) :
    cutLabel x (w ++ long true :: y) = .inr (.inl (len (x ++ w), normal (y ++ (x ++ w)))) := by
  induction w generalizing x with
  | nil => simp [cutLabel]
  | cons a w ih =>
    have h1 : long true ∉ w := fun h' ↦ h (List.mem_cons_of_mem _ h')
    rcases a with _ | _ | _ | _
    · rw [List.cons_append, cutLabel, ih h1] <;> simp
    · rw [List.cons_append, cutLabel, ih h1] <;> simp
    · rw [List.cons_append, cutLabel, ih h1] <;> simp
    · simp at h

/-- Every arrangement has no tile `T`, or a first one. -/
theorem exists_eq_append (w : List Tile) :
    long true ∉ w ∨ ∃ x y, long true ∉ x ∧ w = x ++ long true :: y := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases ha : a = long true
    · subst ha
      exact .inr ⟨[], w, by simp, rfl⟩
    · rcases ih with h | ⟨x, y, h, rfl⟩
      · exact .inl (by simp [h, Ne.symm ha])
      · exact .inr ⟨a :: x, y, by simp [h, Ne.symm ha], rfl⟩

theorem cutLabel_congr {x x' : List Tile} (h : Connected x x') (w : List Tile) :
    cutLabel x w = cutLabel x' w := by
  induction w generalizing x x' with
  | nil => simp [cutLabel, connected_iff.1 h]
  | cons a w ih =>
    rcases a with _ | _ | _ | _
    · exact ih (h.append_right _)
    · exact ih (h.append_right _)
    · exact ih (h.append_right _)
    · simp [cutLabel, h.len_eq, connected_iff.1 (h.append_left w)]

theorem cutLabel_move {w w' : List Tile} (h : Move w w') (x : List Tile) :
    cutLabel x w = cutLabel x w' := by
  induction h generalizing x with
  | ab w =>
    simp only [cutLabel, List.append_assoc]
    exact cutLabel_congr (.rel _ _ (Move.append_left (.ab []) x)) w
  | ba w =>
    simp only [cutLabel, List.append_assoc]
    exact cutLabel_congr (.rel _ _ (Move.append_left (.ba []) x)) w
  | cons a h ih =>
    rename_i w w'
    rcases a with _ | _ | _ | _
    · exact ih _
    · exact ih _
    · exact ih _
    · simp [cutLabel, (h.append_right x).normal_eq]

/-- Without tiles `T` a tile `A` or `B` can be moved from the end to the beginning. -/
theorem connected_rotate {w : List Tile} (h : long true ∉ w) {a : Tile} (ha : a = A ∨ a = B) :
    Connected (w ++ [a]) (a :: w) := by
  induction w with
  | nil => exact .refl _
  | cons c w ih =>
    have h1 := (ih fun h' ↦ h (List.mem_cons_of_mem _ h')).cons c
    refine .trans _ _ _ h1 (connected_iff.2 ?_)
    rcases ha with rfl | rfl <;> rcases c with _ | _ | _ | _ <;>
      first
        | rfl
        | simp at h

theorem cutLabel_swap (w : List Tile) :
    cutLabel [] (B :: w ++ [A]) = cutLabel [] (A :: w ++ [B]) := by
  rcases exists_eq_append w with h | ⟨x, y, h, rfl⟩
  · rw [cutLabel_of_not_mem (by simp [h]), cutLabel_of_not_mem (by simp [h])]
    have h1 : Connected (B :: (w ++ [A])) (B :: A :: w) := (connected_rotate h (.inl rfl)).cons B
    have h2 : Connected (A :: (w ++ [B])) (A :: B :: w) := (connected_rotate h (.inr rfl)).cons A
    have h3 : normal (B :: A :: w) = normal (A :: B :: w) := rfl
    simp only [List.nil_append, List.cons_append]
    rw [connected_iff.1 h1, connected_iff.1 h2, h3]
  · have e (a b : Tile) : a :: (x ++ long true :: y) ++ [b] =
        (a :: x) ++ long true :: (y ++ [b]) := by simp
    rw [e, e, cutLabel_append (by simp [h]), cutLabel_append (by simp [h])]
    have := connected_iff.1 (connected_swap y x)
    simp only [List.nil_append, len_cons, Tile.length, List.append_assoc, List.cons_append]
    rw [this]

theorem RingMove.label_eq {s s' : RingState} (h : RingMove s s') : label s = label s' := by
  cases h with
  | cut h => exact cutLabel_move h _
  | across b h =>
    cases b
    · exact cutLabel_move ((Move.cons A h).append_right _) _
    · simp [label, h.normal_eq]
  | ab w => exact cutLabel_swap w
  | ba w => rfl

/-- Every arrangement in which no tile `T` covers the bond between the last and the first site is
connected with one in which no long tile does. -/
theorem exists_cut (s : RingState) :
    (∃ w, s = across true w) ∨ ∃ w, RingConnected s (cut w) := by
  rcases s with w | ⟨_ | _, w⟩
  · exact .inr ⟨w, .refl _⟩
  · exact .inr ⟨_, .symm _ _ (.rel _ _ (.ba w))⟩
  · exact .inl ⟨w, rfl⟩

theorem RingConnected.label_eq {s s' : RingState} (h : RingConnected s s') :
    label s = label s' := by
  induction h with
  | rel _ _ h => exact h.label_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- **Two arrangements on a ring are connected exactly if they have the same label.** -/
theorem ringConnected_iff {s s' : RingState} : RingConnected s s' ↔ label s = label s' := by
  refine ⟨RingConnected.label_eq, fun h ↦ ?_⟩
  have key (w w' : List Tile) (h : cutLabel [] w = cutLabel [] w') :
      RingConnected (cut w) (cut w') := by
    rcases exists_eq_append w with h1 | ⟨x, y, h1, rfl⟩ <;>
      rcases exists_eq_append w' with h2 | ⟨x', y', h2, rfl⟩
    · rw [cutLabel_of_not_mem h1, cutLabel_of_not_mem h2] at h
      exact (connected_iff.2 (by simpa using h)).cut
    · rw [cutLabel_of_not_mem h1, cutLabel_append h2] at h
      simp at h
    · rw [cutLabel_append h1, cutLabel_of_not_mem h2] at h
      simp at h
    · rw [cutLabel_append h1, cutLabel_append h2] at h
      simp only [List.nil_append, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have h3 := rotate_connected (connected_iff.2 h.2) (len x) (by simp) []
      rw [rotate_append, h.1, rotate_append] at h3
      simpa using h3
  have cut_ne (w w' : List Tile) : cutLabel [] w ≠ .inr (.inr w') := by
    rcases exists_eq_append w with h1 | ⟨x, y, h1, rfl⟩
    · rw [cutLabel_of_not_mem h1]; simp
    · rw [cutLabel_append h1]; simp
  rcases exists_cut s with ⟨w, rfl⟩ | ⟨w, h1⟩ <;> rcases exists_cut s' with ⟨w', rfl⟩ | ⟨w', h2⟩
  · exact (connected_iff.2 (by simpa [label] using h)).across true
  · rw [h2.label_eq] at h
    exact absurd h.symm (cut_ne _ _)
  · rw [h1.label_eq] at h
    exact absurd h (cut_ne _ _)
  · exact .trans _ _ _ h1 (.trans _ _ _
      (key w w' (h1.label_eq.symm.trans (h.trans h2.label_eq))) (.symm _ _ h2))

/-! ### The number of labels -/

/-- The length of the part behind the last tile `T`. -/
def tail : List Tile → ℕ
  | [] => 0
  | a :: w => if long true ∈ w then tail w else if a = long true then len w else len (a :: w)

theorem tail_of_not_mem {w : List Tile} (h : long true ∉ w) : tail w = len w := by
  rcases w with _ | ⟨a, w⟩
  · rfl
  · simp only [List.mem_cons, not_or] at h
    rw [tail, ite_eq_right h.2, ite_eq_right (Ne.symm h.1)]

theorem tail_append (y : List Tile) {x : List Tile} (h : long true ∉ x) :
    tail (y ++ long true :: x) = len x := by
  induction y with
  | nil => simp [tail, h]
  | cons a y ih => rw [List.cons_append, tail, ite_eq_left (by simp), ih]

theorem Move.tail_eq {w w' : List Tile} (h : Move w w') : tail w = tail w' := by
  induction h with
  | ab w => by_cases h : long true ∈ w <;> simp [tail, h, Tile.length]; omega
  | ba w => by_cases h : long true ∈ w <;> simp [tail, h, Tile.length]; omega
  | cons a h ih => simp only [tail, h.mem_iff, ih, h.len_eq, len_cons]

theorem Connected.tail_eq {w w' : List Tile} (h : Connected w w') : tail w = tail w' := by
  induction h with
  | rel _ _ h => exact h.tail_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem tail_normal (w : List Tile) : tail (normal w) = tail w :=
  (connected_normal w).tail_eq.symm

/-- The labels for a ring of length `n + 2`. -/
def labels (n : ℕ) : Finset Label :=
  ((normalForms (n + 2)).filter fun w ↦ long true ∉ w).disjSum
    ((((normalForms n).sigma fun u ↦ range (tail u + 1)).image fun p ↦ (p.2, p.1)).disjSum
      (normalForms n))

theorem Connected.mem_iff {w w' : List Tile} (h : Connected w w') :
    long true ∈ w ↔ long true ∈ w' := by
  induction h with
  | rel _ _ h => exact h.mem_iff
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem normal_mem_normalForms (w : List Tile) : normal w ∈ normalForms (len w) :=
  mem_normalForms.2 ⟨len_normal w, normal_normal w⟩

theorem len_le_tail (y : List Tile) {x : List Tile} (h : long true ∉ x) :
    len x ≤ tail (y ++ x) := by
  induction y with
  | nil => exact (tail_of_not_mem h).ge
  | cons a y ih =>
    rw [List.cons_append, tail]
    split_ifs
    · exact ih
    · simp
    · simp only [len_cons, len_append]; omega

theorem label_mem (n : ℕ) {s : RingState} (hs : s.length = n + 2) : label s ∈ labels n := by
  have key (w : List Tile) (hw : len w = n + 2) : cutLabel [] w ∈ labels n := by
    rcases exists_eq_append w with h | ⟨x, y, h, rfl⟩
    · rw [cutLabel_of_not_mem h, labels, inl_mem_disjSum, mem_filter, List.nil_append, ← hw]
      exact ⟨normal_mem_normalForms w, fun h' ↦ h ((connected_normal w).mem_iff.2 h')⟩
    · rw [cutLabel_append h, labels, inr_mem_disjSum, inl_mem_disjSum, mem_image]
      refine ⟨⟨normal (y ++ x), len x⟩, ?_, by simp⟩
      rw [mem_sigma, mem_range, Nat.lt_succ_iff, tail_normal]
      refine ⟨?_, len_le_tail y h⟩
      have h1 : len (y ++ x) = n := by simp [Tile.length] at hw ⊢; omega
      exact h1 ▸ normal_mem_normalForms (y ++ x)
  rcases s with w | ⟨_ | _, w⟩
  · exact key w hs
  · exact key _ (by simp [RingState.length, Tile.length] at hs ⊢; omega)
  · have h1 : len w = n := by simpa [RingState.length] using hs
    rw [label, labels, inr_mem_disjSum, inr_mem_disjSum, ← h1]
    exact normal_mem_normalForms w

theorem not_mem_insertB {w : List Tile} (h : long false ∉ w) : long false ∉ insertB w := by
  induction w with
  | nil => simp [insertB]
  | cons a w ih =>
    rcases a with _ | _ | _
    · simpa [insertB] using ih (by simpa using h)
    · simpa [insertB] using h
    · simpa [insertB] using h

theorem not_mem_normal (w : List Tile) : long false ∉ normal w := by
  induction w using normal.induct with
  | case1 => simp [normal]
  | case2 w ih => simpa [normal] using ih
  | case3 w ih => exact not_mem_insertB ih
  | case4 w ih => simpa [normal] using not_mem_insertB ih
  | case5 w ih => simpa [normal] using ih

/-- A normal form can be cut at every site behind the last tile `T`. -/
theorem exists_split {u : List Tile} (hu : long false ∉ u) {p : ℕ} (hp : p ≤ tail u) :
    ∃ y x, u = y ++ x ∧ len x = p ∧ long true ∉ x := by
  induction u with
  | nil => exact ⟨[], [], rfl, by simpa [tail, eq_comm] using hp, by simp⟩
  | cons a w ih =>
    have hw : long false ∉ w := fun h ↦ hu (List.mem_cons_of_mem _ h)
    have step (h : p ≤ tail w) : ∃ y x, a :: w = y ++ x ∧ len x = p ∧ long true ∉ x := by
      obtain ⟨y, x, rfl, h1, h2⟩ := ih hw h
      exact ⟨a :: y, x, rfl, h1, h2⟩
    rw [tail] at hp
    split_ifs at hp with h1 h2
    · exact step hp
    · exact step (by rwa [tail_of_not_mem h1])
    · have ha : a.length = 1 := by
        rcases a with _ | _ | _ | _
        · rfl
        · rfl
        · simp at hu
        · simp at h2
      rw [len_cons, ha] at hp
      rcases (show p ≤ len w ∨ p = 1 + len w by omega) with h | h
      · exact step (by rwa [tail_of_not_mem h1])
      · exact ⟨[], a :: w, rfl, by rw [len_cons, ha, h], by simp [h1, Ne.symm h2]⟩

theorem exists_label_eq (n : ℕ) {l : Label} (hl : l ∈ labels n) :
    ∃ s : RingState, s.length = n + 2 ∧ label s = l := by
  rcases l with w | ⟨p, u⟩ | w
  · rw [labels, inl_mem_disjSum, mem_filter, mem_normalForms] at hl
    exact ⟨cut w, hl.1.1, by rw [label, cutLabel_of_not_mem hl.2, List.nil_append, hl.1.2]⟩
  · rw [labels, inr_mem_disjSum, inl_mem_disjSum, mem_image] at hl
    obtain ⟨⟨u', p'⟩, h1, h2⟩ := hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [mem_sigma, mem_range, Nat.lt_succ_iff, mem_normalForms] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    obtain ⟨y, x, h4, h5, h6⟩ := exists_split (h2 ▸ not_mem_normal _) h3
    change u' = _ at h4
    change len x = p' at h5
    change len u' = n at h1
    change normal u' = u' at h2
    refine ⟨cut (x ++ long true :: y), ?_, ?_⟩
    · rw [h4] at h1
      simp [RingState.length, Tile.length] at h1 ⊢
      omega
    · rw [label, cutLabel_append h6, List.nil_append, ← h4, h2, h5]
  · rw [labels, inr_mem_disjSum, inr_mem_disjSum, mem_normalForms] at hl
    exact ⟨across true w, by rw [RingState.length, hl.1], by rw [label, hl.2]⟩

theorem tail_cons_of_length {a : Tile} (ha : a.length = 1) (u : List Tile) :
    tail (a :: u) + 1 = (tail u + 1) + if long true ∉ u then 1 else 0 := by
  have h1 : a ≠ long true := by rintro rfl; simp [Tile.length] at ha
  rw [tail]
  by_cases h : long true ∈ u
  · simp [h]
  · simp [h, h1, ha, tail_of_not_mem h]; omega

theorem tail_cons_long (u : List Tile) : tail (long true :: u) = tail u := by
  rw [tail]
  split_ifs with h
  · rfl
  · exact (tail_of_not_mem h).symm
  · contradiction

/-- The sums that are needed for the number of labels. -/
theorem sum_tail (n : ℕ) :
    ((∑ u ∈ (normalFormsPair n).1, (tail u + 1)) + 2 = 3 * 2 ^ n ∧
      ((normalFormsPair n).1.filter fun u ↦ long true ∉ u).card = n + 1) ∧
    ((∑ u ∈ (normalFormsPair (n + 1)).1, (tail u + 1)) + 2 = 3 * 2 ^ (n + 1) ∧
      ((normalFormsPair (n + 1)).1.filter fun u ↦ long true ∉ u).card = n + 2) ∧
    ((∑ u ∈ (normalFormsPair (n + 1)).2, (tail u + 1)) + (n + 1) = 3 * 2 ^ n ∧
      ((normalFormsPair (n + 1)).2.filter fun u ↦ long true ∉ u).card = 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := ih
    have hd1 : Disjoint ((normalFormsPair (n + 1)).2.image (B :: ·))
        ((normalFormsPair n).1.image (long true :: ·)) := by
      simp only [disjoint_left, mem_image, not_exists, not_and]
      rintro _ ⟨v, _, rfl⟩ u _
      simp
    have hd2 : Disjoint ((normalFormsPair (n + 1)).1.image (A :: ·))
        (normalFormsPair (n + 2)).2 := by
      simp only [disjoint_left, mem_image]
      rintro _ ⟨v, _, rfl⟩ h
      have := ((mem_normalFormsPair (n + 2)).2 _).1 h
      simp [insertB] at this
    have e1 : (normalFormsPair (n + 2)).2 = (normalFormsPair (n + 1)).2.image (B :: ·) ∪
      (normalFormsPair n).1.image (long true :: ·) := rfl
    have e2 : (normalFormsPair (n + 2)).1 =
      (normalFormsPair (n + 1)).1.image (A :: ·) ∪ (normalFormsPair (n + 2)).2 := rfl
    have hB : (∑ u ∈ (normalFormsPair (n + 2)).2, (tail u + 1)) + (n + 2) = 3 * 2 ^ (n + 1) ∧
        ((normalFormsPair (n + 2)).2.filter fun u ↦ long true ∉ u).card = 1 := by
      constructor
      · rw [e1, sum_union hd1, sum_image List.cons_injective.injOn,
          sum_image List.cons_injective.injOn]
        simp only [tail_cons_of_length (a := B) rfl, tail_cons_long, sum_add_distrib (s :=
          (normalFormsPair (n + 1)).2) (f := fun u ↦ tail u + 1), ← card_filter, h6]
        rw [pow_succ]
        omega
      · rw [e1, filter_union, filter_image, filter_image]
        simp only [List.mem_cons, reduceCtorEq, false_or, true_or, not_true_eq_false, filter_false,
          image_empty, union_empty]
        rw [card_image_of_injective _ List.cons_injective, h6]
    refine ⟨⟨h3, h4⟩, ⟨?_, ?_⟩, hB⟩
    · have hB1 := hB.1
      rw [e2, sum_union hd2, sum_image List.cons_injective.injOn]
      simp only [tail_cons_of_length (a := A) rfl, sum_add_distrib (s :=
          (normalFormsPair (n + 1)).1) (f := fun u ↦ tail u + 1), ← card_filter, h4]
      rw [pow_succ 2 (n + 1)]
      omega
    · rw [e2, filter_union, card_union_of_disjoint
        (disjoint_filter_filter hd2), hB.2, filter_image]
      simp only [List.mem_cons, reduceCtorEq, false_or]
      rw [card_image_of_injective _ List.cons_injective, h4]

theorem card_labels (n : ℕ) : (labels n).card = 2 ^ (n + 2) + (n + 1) := by
  have h1 := (sum_tail n).1.1
  have h2 := (sum_tail (n + 1)).2.1.2
  have h3 := (card_normalFormsPair n).2.1
  rw [labels, card_disjSum, card_disjSum, card_image_of_injective, card_sigma]
  · simp only [card_range]
    change _ = _ at h2
    unfold normalForms
    rw [h2, h3, pow_add]
    omega
  · rintro ⟨u, p⟩ ⟨u', p'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-! ### The number of fragments -/

/-- The tilings of a ring of length `ℓ`. -/
abbrev RingTiling (ℓ : ℕ) : Type := {s : RingState // s.length = ℓ}

/-- The graph of tilings of a ring, with an edge for each exchange. -/
def ringGraph (ℓ : ℕ) : SimpleGraph (RingTiling ℓ) where
  Adj s s' := RingMove s.val s'.val ∨ RingMove s'.val s.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h ↦ h.ne rfl) fun h ↦ h.ne rfl⟩

theorem ringGraph_reachable_iff {ℓ : ℕ} (s s' : RingTiling ℓ) :
    (ringGraph ℓ).Reachable s s' ↔ label s.val = label s'.val := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (h.elim (fun h ↦ h.label_eq) fun h ↦ h.label_eq.symm).trans ih
  · intro h
    have hlen {v v' : RingState} (h : RingConnected v v') : v.length = v'.length := by
      induction h with
      | rel _ _ h => exact h.length_eq
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    suffices H : ∀ {v v' : RingState} (_ : RingConnected v v') (hv : v.length = ℓ)
        (hv' : v'.length = ℓ), (ringGraph ℓ).Reachable ⟨v, hv⟩ ⟨v', hv'⟩ from
      H (ringConnected_iff.2 h) s.property s'.property
    intro v v' h
    induction h with
    | rel _ _ h => exact fun _ _ ↦ SimpleGraph.Adj.reachable (.inl h)
    | refl _ => exact fun _ _ ↦ .refl _
    | symm _ _ _ ih => exact fun hv hv' ↦ (ih hv' hv).symm
    | trans _ y _ h1 _ ih1 ih2 =>
      exact fun hv hv' ↦ (ih1 hv ((hlen h1).symm.trans hv)).trans (ih2 _ hv')

/-- **On the ring of length `ℓ = n + 2` there are `2^ℓ + ℓ - 1` fragments.** -/
theorem card_ringFragment (n : ℕ) :
    Nat.card (ringGraph (n + 2)).ConnectedComponent = 2 ^ (n + 2) + (n + 1) := by
  let f : (ringGraph (n + 2)).ConnectedComponent → labels n :=
    SimpleGraph.ConnectedComponent.lift (fun s ↦ ⟨label s.val, label_mem n s.property⟩)
      fun s s' p _ ↦ Subtype.ext ((ringGraph_reachable_iff s s').1 ⟨p⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro F G
      induction F using SimpleGraph.ConnectedComponent.ind with
      | h s =>
        induction G using SimpleGraph.ConnectedComponent.ind with
        | h s' =>
          intro h
          exact SimpleGraph.ConnectedComponent.sound
            ((ringGraph_reachable_iff s s').2 (congrArg Subtype.val h))
    · rintro ⟨l, hl⟩
      obtain ⟨s, h1, h2⟩ := exists_label_eq n hl
      exact ⟨(ringGraph (n + 2)).connectedComponentMk ⟨s, h1⟩, Subtype.ext h2⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe, card_labels]

end LGT.TileChain
