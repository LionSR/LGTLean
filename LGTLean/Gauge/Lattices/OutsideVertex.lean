/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangle
import Mathlib.Data.Fin.SuccPred

/-!
# The lattice with an outside vertex

A lattice with open boundary conditions, as in arXiv:1805.05347, Fig. 3a (lines 372–375), ends in
links that have only one vertex: the dangling links at the boundary, which carry gauge fields
like the others. A link of a `LGT.Lattice` has two ends. The dangling links are modelled by one
added vertex, the *outside vertex*, at which all of them end: `LGT.Lattice.withOutside Λ a b` has
the vertices `some x` for the vertices `x` of `Λ` and the outside vertex `none`, the links of `Λ`,
a dangling link from `a i` to the outside for every `i : A` and a dangling link from the outside
to `b j` for every `j : B`. No Gauss law is imposed at the outside vertex.

On the rectangle of `(m + 1) × (n + 1)` vertices, `LGT.openRectangle m n` adds, at every boundary
vertex, a dangling link in each direction in which the rectangle has no link: to the right of the
right column and above the top row, pointing outwards, and to the left of the left column and
below the bottom row, pointing inwards, so that every vertex has the four links `h, v, h', v'`
of Fig. 1e. Both are connected (`LGT.Lattice.withOutside_connected`,
`LGT.openRectangle_connected`), the hypothesis of the statements with an outside vertex in
`LGTLean/Reduction/FermionElimination/Z2Equivalence.lean`.

## Main definitions

* `LGT.Lattice.withOutside` — the lattice with an outside vertex and dangling links.
* `LGT.Lattice.Path.liftOutside` — a path of `Λ` as a path of the lattice with an outside vertex.
* `LGT.openRectangle` — the rectangle with the dangling links of Fig. 3a.

## Main results

* `LGT.squareRectangle_connected` — the rectangle is connected.
* `LGT.Lattice.withOutside_connected` — a connected lattice with at least one dangling link stays
  connected with its outside vertex.
* `LGT.openRectangle_connected` — the open rectangle is connected.
-/

namespace LGT

namespace Lattice

variable {V E A B : Type*}

/-- **The lattice with an outside vertex**: the vertices of `Λ` and one more vertex `none`, the
links of `Λ`, a dangling link from `a i` to the outside vertex for every `i : A` and one from the
outside vertex to `b j` for every `j : B`. The dangling links of the open lattice of
arXiv:1805.05347, Fig. 3a (lines 372–375), end at the outside vertex. -/
def withOutside (Λ : Lattice V E) (a : A → V) (b : B → V) : Lattice (Option V) (E ⊕ A ⊕ B) where
  src
    | .inl e => some (Λ.src e)
    | .inr (.inl i) => some (a i)
    | .inr (.inr _) => none
  dst
    | .inl e => some (Λ.dst e)
    | .inr (.inl _) => none
    | .inr (.inr j) => some (b j)

variable {Λ : Lattice V E} {a : A → V} {b : B → V}

/-- A path of `Λ` as a path of the lattice with an outside vertex. -/
def Path.liftOutside : ∀ {x y : V}, Λ.Path x y → (Λ.withOutside a b).Path (some x) (some y)
  | _, _, .nil v => .nil (some v)
  | _, _, .forward e p => .forward (Sum.inl e) p.liftOutside
  | _, _, .backward e p => .backward (Sum.inl e) p.liftOutside

/-- The holonomy of a lifted path is the holonomy of the path in the restriction of the
configuration to the links of `Λ`. -/
theorem Path.holonomy_liftOutside {G : Type*} [Group G] (g : E ⊕ A ⊕ B → G) :
    ∀ {x y : V} (p : Λ.Path x y),
      (p.liftOutside (a := a) (b := b)).holonomy g = p.holonomy (g ∘ Sum.inl)
  | _, _, .nil _ => rfl
  | _, _, .forward e p => congrArg (g (Sum.inl e) * ·) (holonomy_liftOutside g p)
  | _, _, .backward e p => congrArg ((g (Sum.inl e))⁻¹ * ·) (holonomy_liftOutside g p)

/-- Every vertex is joined to the outside vertex when `Λ` is connected and has a dangling
link. -/
theorem withOutside_nonempty_path_none (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (hd : Nonempty A ∨ Nonempty B) (x : V) :
    Nonempty ((Λ.withOutside a b).Path (some x) none) := by
  rcases hd with ⟨⟨i⟩⟩ | ⟨⟨j⟩⟩
  · exact ⟨((hconn x (a i)).some.liftOutside).append (.forward (Sum.inr (Sum.inl i)) (.nil none))⟩
  · exact ⟨((hconn x (b j)).some.liftOutside).append (.backward (Sum.inr (Sum.inr j)) (.nil none))⟩

/-- **The lattice with an outside vertex is connected** when `Λ` is connected and has at least
one dangling link. -/
theorem withOutside_connected (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (hd : Nonempty A ∨ Nonempty B) (x y : Option V) :
    Nonempty ((Λ.withOutside a b).Path x y) := by
  have hnone : ∀ x : Option V, Nonempty ((Λ.withOutside a b).Path x none) := fun
    | none => ⟨.nil none⟩
    | some x => withOutside_nonempty_path_none hconn hd x
  exact ⟨(hnone x).some.append (hnone y).some.reverse⟩

end Lattice

/-! ### The open rectangle -/

/-- Every vertex of the rectangle is joined to the corner `(0, 0)`. -/
theorem squareRectangle_nonempty_path_zero (m n : ℕ) :
    ∀ (k : ℕ) (v : Fin (m + 1) × Fin (n + 1)), (v.1 : ℕ) + v.2 = k →
      Nonempty ((squareRectangle m n).Path v (0, 0)) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨x, y⟩ h
    obtain rfl : x = 0 := Fin.ext (by simp only [Fin.val_zero] at h ⊢; omega)
    obtain rfl : y = 0 := Fin.ext (by simp only [Fin.val_zero] at h ⊢; omega)
    exact ⟨.nil _⟩
  | succ k ih =>
    rintro ⟨x, y⟩ h
    by_cases hx : x = 0
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (show y ≠ 0 by
        rintro rfl; subst hx; simp at h)
      obtain ⟨p⟩ := ih (x, j.castSucc) (by simp only [Fin.val_succ] at h ⊢; simp at *; omega)
      exact ⟨.backward (Sum.inr (x, j)) p⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hx
      obtain ⟨p⟩ := ih (i.castSucc, y) (by simp only [Fin.val_succ] at h ⊢; simp at *; omega)
      exact ⟨.backward (Sum.inl (i, y)) p⟩

/-- **The rectangle is connected.** -/
theorem squareRectangle_connected (m n : ℕ) (x y : Fin (m + 1) × Fin (n + 1)) :
    Nonempty ((squareRectangle m n).Path x y) :=
  ⟨(squareRectangle_nonempty_path_zero m n _ x rfl).some.append
    (squareRectangle_nonempty_path_zero m n _ y rfl).some.reverse⟩

/-- **The open rectangle of the source**, arXiv:1805.05347, Fig. 3a (lines 372–375): the
rectangle of `(m + 1) × (n + 1)` vertices with a dangling link at every boundary vertex in every
direction in which the rectangle has no link, all ending at the outside vertex. The outward
dangling links leave the right column (`inl y`, horizontal) and the top row (`inr x`,
vertical); the inward ones enter the left column (`inl y`) and the bottom row (`inr x`). -/
abbrev openRectangle (m n : ℕ) :
    Lattice (Option (Fin (m + 1) × Fin (n + 1)))
      (((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) ⊕
        (Fin (n + 1) ⊕ Fin (m + 1)) ⊕ (Fin (n + 1) ⊕ Fin (m + 1))) :=
  (squareRectangle m n).withOutside
    (fun | .inl y => (Fin.last m, y) | .inr x => (x, Fin.last n))
    (fun | .inl y => (0, y) | .inr x => (x, 0))

/-- **The open rectangle is connected.** -/
theorem openRectangle_connected (m n : ℕ) (x y : Option (Fin (m + 1) × Fin (n + 1))) :
    Nonempty ((openRectangle m n).Path x y) :=
  Lattice.withOutside_connected (squareRectangle_connected m n) (.inl ⟨.inl 0⟩) x y

end LGT
