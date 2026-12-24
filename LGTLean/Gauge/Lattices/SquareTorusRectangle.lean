/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLegs
import Mathlib.Data.ZMod.Basic

/-!
# Rectangles of width one on the square torus

A strip of `l` plaquettes starts at a vertex `x` and runs in one of the two directions `a`. This
file has its links and its boundary, the closed path of the `l × 1` Wilson loop for `a = false` and
of the `1 × l` Wilson loop for `a = true` (`LGT.SquareTorus.rectanglePath`).
-/

namespace LGT

namespace SquareTorus

variable {L : ℕ}

/-- The vertices of the bottom side (`r = false`) and of the top side (`r = true`) of a strip that
starts at `x` and runs in the direction `a`. -/
def side (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) : ZMod L × ZMod L :=
  x + (if a then ((0 : ZMod L), (i : ZMod L)) else (i, 0)) + if r then unitVec (!a) else 0

/-- The links of the two sides. -/
def sideLink (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) : (ZMod L × ZMod L) × Bool :=
  (side a x r i, a)

/-- The rungs. -/
def rungLink (a : Bool) (x : ZMod L × ZMod L) (i : ℕ) : (ZMod L × ZMod L) × Bool :=
  (side a x false i, !a)

theorem side_succ (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) :
    side a x r (i + 1) = side a x r i + unitVec a := by
  cases a <;> cases r <;> ext <;> simp [side, unitVec] <;> ring

theorem side_true (a : Bool) (x : ZMod L × ZMod L) (i : ℕ) :
    side a x true i = side a x false i + unitVec (!a) := by
  simp [side]

@[simp]
theorem side_zero (a : Bool) (x : ZMod L × ZMod L) : side a x false 0 = x := by
  cases a <;> simp [side]

private theorem natCast_inj_of_lt {i j : ℕ} (hi : i < L) (hj : j < L) :
    (i : ZMod L) = j ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- The steps over a rung between the vertices of the two sides. -/
theorem side_eq_nbr_iff (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) (r r' p : Bool) {i j : ℕ}
    (hi : i < L) (hj : j < L) :
    side a x r' j = nbr (side a x r i) (!a, p) ↔ j = i ∧ r' = p ∧ r = !p := by
  have : Fact (1 < L) := ⟨by lia⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
    have h3 := (natCast_inj_of_lt (L := L) (i := 2) (j := 0) (by lia) (by lia)).mp
      (by push_cast; rw [← one_add_one_eq_two, h])
    lia
  have h3 : (-1 : ZMod L) ≠ 1 := fun h ↦ h2 (by nth_rw 1 [← h]; ring)
  rw [← natCast_inj_of_lt hj hi]
  cases a <;> cases r <;> cases r' <;> cases p <;>
    simp [side, nbr, unitVec, Prod.ext_iff, add_assoc, sub_eq_add_neg, h2.symm, h3.symm]

theorem sideLink_inj (hL : 2 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {r r' : Bool} {i j : ℕ}
    (hi : i < L) (hj : j < L) : sideLink a x r i = sideLink a x r' j ↔ r = r' ∧ i = j := by
  have : Fact (1 < L) := ⟨by lia⟩
  rw [← natCast_inj_of_lt hi hj]
  cases a <;> cases r <;> cases r' <;>
    simp [sideLink, side, unitVec, Prod.ext_iff, add_assoc]

/-! ### The boundary -/

/-- The path along `n` links of a side. -/
def sidePath (a : Bool) (x : ZMod L × ZMod L) (r : Bool) :
    ∀ n : ℕ, (squareTorus L).Path (side a x r 0) (side a x r n)
  | 0 => .nil _
  | n + 1 => (sidePath a x r n).append
      ((Lattice.Path.forward (Λ := squareTorus L) (sideLink a x r n) (.nil _)).cast
        (show (squareTorus L).src (sideLink a x r n) = side a x r n from rfl)
          ((squareTorus_dst _).trans (side_succ a x r n).symm))

/-- The path along a rung, from the bottom to the top. -/
def rungPath (a : Bool) (x : ZMod L × ZMod L) (n : ℕ) :
    (squareTorus L).Path (side a x false n) (side a x true n) :=
  (Lattice.Path.forward (Λ := squareTorus L) (rungLink a x n) (.nil _)).cast
    (show (squareTorus L).src (rungLink a x n) = side a x false n from rfl)
      ((squareTorus_dst _).trans (side_true a x n).symm)

/-- **The boundary of a strip of `l` plaquettes**: along the bottom side, up the last rung, back
along the top side and down the first rung. -/
def rectanglePath (a : Bool) (x : ZMod L × ZMod L) (l : ℕ) : (squareTorus L).Path x x :=
  ((sidePath a x false l).append ((rungPath a x l).append
    ((sidePath a x true l).reverse.append (rungPath a x 0).reverse))).cast
      (side_zero a x) (side_zero a x)

variable {G : Type*} [Group G] (g : (ZMod L × ZMod L) × Bool → G)

@[simp]
theorem holonomy_sidePath_zero (a : Bool) (x : ZMod L × ZMod L) (r : Bool) :
    (sidePath a x r 0).holonomy g = 1 :=
  rfl

theorem holonomy_sidePath_succ (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (n : ℕ) :
    (sidePath a x r (n + 1)).holonomy g =
      (sidePath a x r n).holonomy g * g (sideLink a x r n) := by
  rw [sidePath, Lattice.Path.holonomy_append, Lattice.Path.holonomy_cast]
  simp [Lattice.Path.holonomy]

theorem holonomy_rungPath (a : Bool) (x : ZMod L × ZMod L) (n : ℕ) :
    (rungPath a x n).holonomy g = g (rungLink a x n) := by
  rw [rungPath, Lattice.Path.holonomy_cast]
  simp [Lattice.Path.holonomy]

/-- The holonomy around a strip. -/
theorem holonomy_rectanglePath (a : Bool) (x : ZMod L × ZMod L) (l : ℕ) :
    (rectanglePath a x l).holonomy g =
      (sidePath a x false l).holonomy g * (g (rungLink a x l) *
        (((sidePath a x true l).holonomy g)⁻¹ * (g (rungLink a x 0))⁻¹)) := by
  rw [rectanglePath, Lattice.Path.holonomy_cast, Lattice.Path.holonomy_append,
    Lattice.Path.holonomy_append, Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse,
    Lattice.Path.holonomy_reverse, holonomy_rungPath, holonomy_rungPath]

end SquareTorus

end LGT
