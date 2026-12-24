/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenRectanglePlaquettes
import LGTLean.Gauge.Lattices.SquareRectangleLinks

/-!
# The links at a vertex of the open rectangle

Every vertex `(a, b)` of the open rectangle `LGT.openRectangle m n` has exactly four links, one in
each direction: the links of the rectangle `LGT.squareRectangle m n` at `(a, b)`
(`LGT.rectangleRight`, `LGT.rectangleUp`, `LGT.rectangleLeft`, `LGT.rectangleDown`), and in a
direction where the rectangle has none, the dangling link of Fig. 3a of Zohar and Cirac
(arXiv:1805.05347, lines 373–380): the link to the right from `(m, b)` and the link up from
`(a, n)` leave the rectangle, the link to the left into `(0, b)` and the link down into `(a, 0)`
enter it. These are the links `h, v, h', v'` of Fig. 1e and 2a at every vertex of the open lattice.

## Main definitions

* `LGT.openRight`, `LGT.openUp`, `LGT.openLeft`, `LGT.openDown` — the four links at a vertex of
  the open rectangle.

## Main results

* `LGT.openLinks_iff` — the four links are exactly the links at the vertex.
* `LGT.nodup_openLinks` — the four links are distinct.
* `LGT.openRectangle_src_ne_dst` — the open rectangle has no loops.
-/

namespace LGT

variable {m n : ℕ}

/-- The link to the right of a vertex `(a, b)` of the open rectangle: the link of the rectangle to
`(a + 1, b)` when `a < m`, and the dangling link leaving `(m, b)` when `a = m`. Source:
arXiv:1805.05347, Fig. 1e and 3a. -/
def openRight (x : Fin (m + 1) × Fin (n + 1)) : OpenRectangleLink m n :=
  (rectangleRight x).elim (.inr (.inl (.inl x.2))) Sum.inl

/-- The link up from a vertex `(a, b)` of the open rectangle: the link of the rectangle to
`(a, b + 1)` when `b < n`, and the dangling link leaving `(a, n)` when `b = n`. Source:
arXiv:1805.05347, Fig. 1e and 3a. -/
def openUp (x : Fin (m + 1) × Fin (n + 1)) : OpenRectangleLink m n :=
  (rectangleUp x).elim (.inr (.inl (.inr x.1))) Sum.inl

/-- The link to the left of a vertex `(a, b)` of the open rectangle: the link of the rectangle from
`(a - 1, b)` when `0 < a`, and the dangling link entering `(0, b)` when `a = 0`. Source:
arXiv:1805.05347, Fig. 1e and 3a. -/
def openLeft (x : Fin (m + 1) × Fin (n + 1)) : OpenRectangleLink m n :=
  (rectangleLeft x).elim (.inr (.inr (.inl x.2))) Sum.inl

/-- The link down from a vertex `(a, b)` of the open rectangle: the link of the rectangle from
`(a, b - 1)` when `0 < b`, and the dangling link entering `(a, 0)` when `b = 0`. Source:
arXiv:1805.05347, Fig. 1e and 3a. -/
def openDown (x : Fin (m + 1) × Fin (n + 1)) : OpenRectangleLink m n :=
  (rectangleDown x).elim (.inr (.inr (.inr x.1))) Sum.inl

/-- The four links `openRight x`, `openUp x`, `openLeft x`, `openDown x` are exactly the links at
the vertex `x` of the open rectangle. -/
theorem openLinks_iff (x : Fin (m + 1) × Fin (n + 1)) (ℓ : OpenRectangleLink m n) :
    ℓ ∈ [openRight x, openUp x, openLeft x, openDown x] ↔
      (openRectangle m n).src ℓ = some x ∨ (openRectangle m n).dst ℓ = some x := by
  obtain ⟨a, b⟩ := x
  rcases ℓ with ⟨i, b'⟩ | ⟨a', j⟩ | (y | x) | (y | x) <;>
    simp only [openRight, openUp, openLeft, openDown, rectangleRight, rectangleUp, rectangleLeft,
      rectangleDown] <;> split_ifs <;> simp [Lattice.withOutside, Prod.ext_iff, Fin.ext_iff] <;>
    omega

/-- The four links at a vertex of the open rectangle are distinct. -/
theorem nodup_openLinks (x : Fin (m + 1) × Fin (n + 1)) :
    [openRight x, openUp x, openLeft x, openDown x].Nodup := by
  obtain ⟨a, b⟩ := x
  simp only [openRight, openUp, openLeft, openDown, rectangleRight, rectangleUp, rectangleLeft,
    rectangleDown]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- No link of the open rectangle is a loop. -/
theorem openRectangle_src_ne_dst (ℓ : OpenRectangleLink m n) :
    (openRectangle m n).src ℓ ≠ (openRectangle m n).dst ℓ := by
  rcases ℓ with e | (y | x) | (y | x)
  · exact fun h ↦ rectangle_src_ne_dst e (Option.some_injective _ h)
  all_goals simp [Lattice.withOutside]

@[simp] theorem openRight_castSucc (i : Fin m) (b : Fin (n + 1)) :
    openRight (i.castSucc, b) = .inl (.inl (i, b)) := by
  simp [openRight]

@[simp] theorem openRight_last (y : Fin (n + 1)) :
    openRight (Fin.last m, y) = .inr (.inl (.inl y)) := by
  simp [openRight, rectangleRight]

@[simp] theorem openUp_castSucc (a : Fin (m + 1)) (j : Fin n) :
    openUp (a, j.castSucc) = .inl (.inr (a, j)) := by
  simp [openUp]

@[simp] theorem openUp_last (x : Fin (m + 1)) :
    openUp (x, Fin.last n) = .inr (.inl (.inr x)) := by
  simp [openUp, rectangleUp]

@[simp] theorem openLeft_succ (i : Fin m) (b : Fin (n + 1)) :
    openLeft (i.succ, b) = .inl (.inl (i, b)) := by
  simp [openLeft]

@[simp] theorem openLeft_zero (y : Fin (n + 1)) :
    openLeft ((0 : Fin (m + 1)), y) = .inr (.inr (.inl y)) := by
  simp [openLeft, rectangleLeft]

@[simp] theorem openDown_succ (a : Fin (m + 1)) (j : Fin n) :
    openDown (a, j.succ) = .inl (.inr (a, j)) := by
  simp [openDown]

@[simp] theorem openDown_zero (x : Fin (m + 1)) :
    openDown (x, (0 : Fin (n + 1))) = .inr (.inr (.inr x)) := by
  simp [openDown, rectangleDown]

/-- The link up is none of the horizontal links, of the links leaving to the right and of the
links entering the rectangle. -/
@[simp] theorem openUp_ne (x : Fin (m + 1) × Fin (n + 1)) :
    (∀ e, openUp x ≠ .inl (.inl e)) ∧ (∀ y, openUp x ≠ .inr (.inl (.inl y))) ∧
      ∀ z, openUp x ≠ .inr (.inr z) := by
  simp only [openUp, rectangleUp]
  split_ifs <;> simp

/-- The link to the left is none of the vertical links, of the links leaving the rectangle and of
the links entering it from below. -/
@[simp] theorem openLeft_ne (x : Fin (m + 1) × Fin (n + 1)) :
    (∀ e, openLeft x ≠ .inl (.inr e)) ∧ (∀ z, openLeft x ≠ .inr (.inl z)) ∧
      ∀ a, openLeft x ≠ .inr (.inr (.inr a)) := by
  simp only [openLeft, rectangleLeft]
  split_ifs <;> simp

/-- The link down is none of the horizontal links, of the links leaving the rectangle and of the
links entering it from the left. -/
@[simp] theorem openDown_ne (x : Fin (m + 1) × Fin (n + 1)) :
    (∀ e, openDown x ≠ .inl (.inl e)) ∧ (∀ z, openDown x ≠ .inr (.inl z)) ∧
      ∀ y, openDown x ≠ .inr (.inr (.inl y)) := by
  simp only [openDown, rectangleDown]
  split_ifs <;> simp

/-- The link to the left of `(i, b)` is not the link from `(i, b')` to `(i + 1, b')`. -/
@[simp] theorem openLeft_castSucc_ne (i : Fin m) (b b' : Fin (n + 1)) :
    openLeft (i.castSucc, b) ≠ .inl (.inl (i, b')) := by
  simp only [openLeft, rectangleLeft]
  split_ifs with h
  · simp only [Fin.val_castSucc] at h
    simp [Fin.ext_iff]
    omega
  · simp

/-- The link up from `(a, j + 1)` is not the link from `(a', j)` to `(a', j + 1)`. -/
@[simp] theorem openUp_succ_ne (a a' : Fin (m + 1)) (j : Fin n) :
    openUp (a, j.succ) ≠ .inl (.inr (a', j)) := by
  simp only [openUp, rectangleUp]
  split_ifs <;> simp [Fin.ext_iff]

/-- The link down from `(a, j)` is not the link from `(a', j)` to `(a', j + 1)`. -/
@[simp] theorem openDown_castSucc_ne (a a' : Fin (m + 1)) (j : Fin n) :
    openDown (a, j.castSucc) ≠ .inl (.inr (a', j)) := by
  simp only [openDown, rectangleDown]
  split_ifs with h
  · simp only [Fin.val_castSucc] at h
    simp [Fin.ext_iff]
    omega
  · simp

end LGT
