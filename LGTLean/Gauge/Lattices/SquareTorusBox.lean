/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusRectangle

/-!
# The boundary of a rectangle on the square torus

On the torus `squareTorus L` the vertices are `ZMod L × ZMod L`, and the links are `(v, false)` in
the first and `(v, true)` in the second direction. This file writes the vertices as
`pos y i j = y + (i, j)` with natural numbers `i`, `j`, and defines the boundary of the `l × w`
rectangle with the corners `(1, 1)` and `(l + 1, w + 1)` as a closed path: `l` links in the first
direction, `w` in the second, and back. The coordinates start one step outside the rectangle.
Vertices with different coordinates below `L` are different; for `l + 1, w + 1 < L` this applies to
all vertices of the boundary.

## Main definitions

* `LGT.SquareTorus.pos`: the vertex with given coordinates.
* `LGT.SquareTorus.boxPath`: the boundary of the rectangle.
* `LGT.SquareTorus.IsSide`: the links of the boundary.

## Main results

* `LGT.SquareTorus.holonomy_boxPath`: the holonomy around the rectangle as a product over the four
  sides.
-/

namespace LGT

namespace SquareTorus

variable {L : ℕ}

/-- The vertex `i` steps in the first and `j` in the second direction from `y`. -/
def pos (y : ZMod L × ZMod L) (i j : ℕ) : ZMod L × ZMod L :=
  (y.1 + i, y.2 + j)

/-- For coordinates below `L`, two vertices `pos y i j` and `pos y i' j'` agree only if their
coordinates agree. -/
theorem pos_inj (y : ZMod L × ZMod L) {i j i' j' : ℕ} (hi : i < L) (hj : j < L) (hi' : i' < L)
    (hj' : j' < L) : pos y i j = pos y i' j' ↔ i = i' ∧ j = j' := by
  simp only [pos, Prod.mk.injEq, add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, hi,
    hj, hi', hj']

/-- Every vertex has coordinates below `L` relative to `y`. -/
theorem exists_pos [NeZero L] (y v : ZMod L × ZMod L) : ∃ i < L, ∃ j < L, pos y i j = v :=
  ⟨(v.1 - y.1).val, ZMod.val_lt _, (v.2 - y.2).val, ZMod.val_lt _, by simp [pos]⟩

theorem exists_eq_pos_one (x : ZMod L × ZMod L) : ∃ y, x = pos y 1 1 :=
  ⟨x - (1, 1), by simp [pos]⟩

theorem pos_add_unitVec (y : ZMod L × ZMod L) (i j : ℕ) (a : Bool) :
    pos y i j + unitVec a = if a then pos y i (j + 1) else pos y (i + 1) j := by
  cases a <;> simp [pos, unitVec, add_assoc]

theorem sideLink_false_pos (y : ZMod L × ZMod L) (i j n : ℕ) :
    sideLink false (pos y i j) false n = (pos y (i + n) j, false) := by
  simp [sideLink, side, pos, add_assoc]

theorem sideLink_true_pos (y : ZMod L × ZMod L) (i j n : ℕ) :
    sideLink true (pos y i j) false n = (pos y i (j + n), true) := by
  simp [sideLink, side, pos, add_assoc]

/-- The straight path along `n` links in the direction `a` from the vertex with the coordinates
`(i, j)`. -/
def straight (y : ZMod L × ZMod L) (i j n : ℕ) (a : Bool) :
    (squareTorus L).Path (pos y i j) (if a then pos y i (j + n) else pos y (i + n) j) :=
  (sidePath a (pos y i j) false n).cast (side_zero a _)
    (by cases a <;> simp [side, pos, add_assoc])

/-- **The boundary of the `l × w` rectangle** with the lower left corner `(1, 1)`. -/
def boxPath (y : ZMod L × ZMod L) (l w : ℕ) : (squareTorus L).Path (pos y 1 1) (pos y 1 1) :=
  (straight y 1 1 l false).append
    ((straight y (1 + l) 1 w true).append
      ((straight y 1 (1 + w) l false).reverse.append (straight y 1 1 w true).reverse))

variable {G : Type*} [Group G] (g : (ZMod L × ZMod L) × Bool → G)

theorem holonomy_straight (y : ZMod L × ZMod L) (i j n : ℕ) (a : Bool) :
    (straight y i j n a).holonomy g = (sidePath a (pos y i j) false n).holonomy g := by
  rw [straight, Lattice.Path.holonomy_cast]

/-- **The holonomy around the rectangle** is the product of the holonomies of the lower and the
right side and of the inverse holonomies of the upper and the left side. -/
theorem holonomy_boxPath (y : ZMod L × ZMod L) (l w : ℕ) :
    (boxPath y l w).holonomy g =
      (sidePath false (pos y 1 1) false l).holonomy g *
        ((sidePath true (pos y (1 + l) 1) false w).holonomy g *
          (((sidePath false (pos y 1 (1 + w)) false l).holonomy g)⁻¹ *
            ((sidePath true (pos y 1 1) false w).holonomy g)⁻¹)) := by
  simp only [← holonomy_straight]
  exact (Lattice.Path.holonomy_append ..).trans (congrArg _ ((Lattice.Path.holonomy_append ..).trans
    (congrArg _ ((Lattice.Path.holonomy_append ..).trans (by
      rw [Lattice.Path.holonomy_reverse, Lattice.Path.holonomy_reverse])))))

/-- The links of the boundary of the rectangle. -/
def IsSide (y : ZMod L × ZMod L) (l w : ℕ) (e : (ZMod L × ZMod L) × Bool) : Prop :=
  (∃ i, 1 ≤ i ∧ i ≤ l ∧ (e = (pos y i 1, false) ∨ e = (pos y i (w + 1), false))) ∨
    ∃ j, 1 ≤ j ∧ j ≤ w ∧ (e = (pos y 1 j, true) ∨ e = (pos y (l + 1) j, true))

end SquareTorus

end LGT
