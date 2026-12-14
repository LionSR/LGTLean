/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangle
import Mathlib.Data.List.ReduceOption

/-!
# The links at a vertex of the square lattice on a rectangle

Every vertex `(a, b)` of the square lattice `LGT.squareRectangle m n` on the rectangle of
`(m + 1) × (n + 1)` vertices has at most four links: the link to the right `(a, b) → (a + 1, b)`
when `a < m`, the link up `(a, b) → (a, b + 1)` when `b < n`, the link to the left
`(a - 1, b) → (a, b)` when `0 < a`, and the link down `(a, b - 1) → (a, b)` when `0 < b`. They are
the links `h, v, h', v'` of Zohar and Cirac (arXiv:1805.05347, Fig. 1e and Fig. 2a), here as
optional links that are absent at the boundary.

For computations with explicit coordinates, `LGT.rectangleVertex`, `LGT.rectangleHor` and
`LGT.rectangleVert` name the vertex `(a, b)` and the links from `(a, b)` to the right and up for
natural numbers `a`, `b`.

## Main definitions

* `LGT.rectangleRight`, `LGT.rectangleUp`, `LGT.rectangleLeft`, `LGT.rectangleDown` — the links at
  a vertex in the four directions, if they exist.
* `LGT.rectangleVertex`, `LGT.rectangleHor`, `LGT.rectangleVert` — vertices and links by natural
  coordinates.

## Main results

* `LGT.rectangleLinks_iff` — the four links are exactly the links at the vertex.
* `LGT.nodup_rectangleLinks` — the four links are distinct.
-/

namespace LGT

variable {m n : ℕ}

/-- The link to the right of a vertex `(a, b)` of the rectangle, from `(a, b)` to `(a + 1, b)`,
if `a < m`. -/
def rectangleRight (x : Fin (m + 1) × Fin (n + 1)) :
    Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  if h : (x.1 : ℕ) < m then some (.inl (⟨x.1, h⟩, x.2)) else none

/-- The link up from a vertex `(a, b)` of the rectangle, from `(a, b)` to `(a, b + 1)`, if
`b < n`. -/
def rectangleUp (x : Fin (m + 1) × Fin (n + 1)) :
    Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  if h : (x.2 : ℕ) < n then some (.inr (x.1, ⟨x.2, h⟩)) else none

/-- The link to the left of a vertex `(a, b)` of the rectangle, from `(a - 1, b)` to `(a, b)`, if
`0 < a`. -/
def rectangleLeft (x : Fin (m + 1) × Fin (n + 1)) :
    Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  if h : 0 < (x.1 : ℕ) then some (.inl (⟨x.1 - 1, by have := x.1.isLt; omega⟩, x.2)) else none

/-- The link down from a vertex `(a, b)` of the rectangle, from `(a, b - 1)` to `(a, b)`, if
`0 < b`. -/
def rectangleDown (x : Fin (m + 1) × Fin (n + 1)) :
    Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  if h : 0 < (x.2 : ℕ) then some (.inr (x.1, ⟨x.2 - 1, by have := x.2.isLt; omega⟩)) else none

@[simp] theorem rectangleRight_castSucc (i : Fin m) (b : Fin (n + 1)) :
    rectangleRight (i.castSucc, b) = some (.inl (i, b)) := by
  simp [rectangleRight]

@[simp] theorem rectangleLeft_succ (i : Fin m) (b : Fin (n + 1)) :
    rectangleLeft (i.succ, b) = some (.inl (i, b)) := by
  simp [rectangleLeft]

@[simp] theorem rectangleUp_castSucc (a : Fin (m + 1)) (j : Fin n) :
    rectangleUp (a, j.castSucc) = some (.inr (a, j)) := by
  simp [rectangleUp]

@[simp] theorem rectangleDown_succ (a : Fin (m + 1)) (j : Fin n) :
    rectangleDown (a, j.succ) = some (.inr (a, j)) := by
  simp [rectangleDown]

/-- **The four optional links are the links at the vertex**: a link is one of them exactly when
the vertex is one of its ends. -/
theorem rectangleLinks_iff (x : Fin (m + 1) × Fin (n + 1))
    (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    (some e = rectangleRight x ∨ some e = rectangleUp x ∨ some e = rectangleLeft x ∨
      some e = rectangleDown x) ↔
      (squareRectangle m n).src e = x ∨ (squareRectangle m n).dst e = x := by
  obtain ⟨a, b⟩ := x
  rcases e with ⟨i, b'⟩ | ⟨a', j⟩
  · simp only [rectangleRight, rectangleUp, rectangleLeft, rectangleDown]
    split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega
  · simp only [rectangleRight, rectangleUp, rectangleLeft, rectangleDown]
    split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

/-- **The four links at a vertex are distinct.** -/
theorem nodup_rectangleLinks (x : Fin (m + 1) × Fin (n + 1)) :
    [rectangleRight x, rectangleUp x, rectangleLeft x, rectangleDown x].reduceOption.Nodup := by
  obtain ⟨a, b⟩ := x
  simp only [rectangleRight, rectangleUp, rectangleLeft, rectangleDown]
  split_ifs <;> simp [List.reduceOption, Fin.ext_iff] <;> omega

/-- A link of the rectangle joins two different vertices. -/
theorem rectangle_src_ne_dst (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    (squareRectangle m n).src e ≠ (squareRectangle m n).dst e := by
  rcases e with ⟨i, b⟩ | ⟨a, j⟩ <;> simp [Prod.ext_iff, Fin.ext_iff]

/-! ### Natural coordinates -/

/-- The vertex `(a, b)` of the rectangle, for natural numbers `a ≤ m`, `b ≤ n`. -/
abbrev rectangleVertex (m n a b : ℕ) : Fin (m + 1) × Fin (n + 1) :=
  (Fin.ofNat (m + 1) a, Fin.ofNat (n + 1) b)

/-- The horizontal link from `(a, b)` to `(a + 1, b)`, for natural numbers `a < m`, `b ≤ n`. -/
abbrev rectangleHor (m n : ℕ) [NeZero m] (a b : ℕ) :
    (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) :=
  .inl (Fin.ofNat m a, Fin.ofNat (n + 1) b)

/-- The vertical link from `(a, b)` to `(a, b + 1)`, for natural numbers `a ≤ m`, `b < n`. -/
abbrev rectangleVert (m n : ℕ) [NeZero n] (a b : ℕ) :
    (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) :=
  .inr (Fin.ofNat (m + 1) a, Fin.ofNat n b)

theorem ofNat_eq_castSucc {k a : ℕ} [NeZero k] (h : a < k) :
    Fin.ofNat (k + 1) a = (Fin.ofNat k a).castSucc := by
  ext
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show a < k + 1 by omega)]

theorem ofNat_add_one_eq_succ {k a : ℕ} [NeZero k] (h : a < k) :
    Fin.ofNat (k + 1) (a + 1) = (Fin.ofNat k a).succ := by
  ext
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show a + 1 < k + 1 by omega)]

section Coordinates

variable {a b : ℕ}

theorem src_rectangleHor [NeZero m] [NeZero n] (ha : a < m) :
    (squareRectangle m n).src (rectangleHor m n a b) = rectangleVertex m n a b := by
  change ((Fin.ofNat m a).castSucc, _) = _
  rw [← ofNat_eq_castSucc ha]

theorem dst_rectangleHor [NeZero m] [NeZero n] (ha : a < m) :
    (squareRectangle m n).dst (rectangleHor m n a b) = rectangleVertex m n (a + 1) b := by
  change ((Fin.ofNat m a).succ, _) = _
  rw [← ofNat_add_one_eq_succ ha]

theorem src_rectangleVert [NeZero m] [NeZero n] (hb : b < n) :
    (squareRectangle m n).src (rectangleVert m n a b) = rectangleVertex m n a b := by
  change (_, (Fin.ofNat n b).castSucc) = _
  rw [← ofNat_eq_castSucc hb]

theorem dst_rectangleVert [NeZero m] [NeZero n] (hb : b < n) :
    (squareRectangle m n).dst (rectangleVert m n a b) = rectangleVertex m n a (b + 1) := by
  change (_, (Fin.ofNat n b).succ) = _
  rw [← ofNat_add_one_eq_succ hb]

theorem rectangleRight_vertex [NeZero m] (ha : a < m) :
    rectangleRight (rectangleVertex m n a b) = some (rectangleHor m n a b) := by
  rw [rectangleVertex, ofNat_eq_castSucc ha, rectangleRight_castSucc]

theorem rectangleUp_vertex [NeZero n] (hb : b < n) :
    rectangleUp (rectangleVertex m n a b) = some (rectangleVert m n a b) := by
  rw [rectangleVertex, ofNat_eq_castSucc hb, rectangleUp_castSucc]

theorem rectangleLeft_vertex [NeZero m] (ha₀ : 0 < a) (ha : a ≤ m) :
    rectangleLeft (rectangleVertex m n a b) = some (rectangleHor m n (a - 1) b) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha₀
  rw [rectangleVertex, zero_add, ofNat_add_one_eq_succ (show a < m by omega), rectangleLeft_succ,
    Nat.add_sub_cancel]

theorem rectangleDown_vertex [NeZero n] (hb₀ : 0 < b) (hb : b ≤ n) :
    rectangleDown (rectangleVertex m n a b) = some (rectangleVert m n a (b - 1)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb₀
  rw [rectangleVertex, zero_add, ofNat_add_one_eq_succ (show b < n by omega), rectangleDown_succ,
    Nat.add_sub_cancel]

/-- Horizontal links with different first coordinates below `m` are different. -/
theorem rectangleHor_inj [NeZero m] {a a' b : ℕ} (ha : a < m) (ha' : a' < m)
    (h : rectangleHor m n a b = rectangleHor m n a' b) : a = a' := by
  have := congrArg Fin.val (Prod.ext_iff.1 (Sum.inl_injective h)).1
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this

/-- Vertical links with different second coordinates below `n` are different. -/
theorem rectangleVert_inj [NeZero n] {a b b' : ℕ} (hb : b < n) (hb' : b' < n)
    (h : rectangleVert m n a b = rectangleVert m n a b') : b = b' := by
  have := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr_injective h)).2
  simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using this

end Coordinates

end LGT
