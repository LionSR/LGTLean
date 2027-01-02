/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Gauge.ForestSchedule
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# Completing a configuration to a flat one along a forest of the dual lattice

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice `LGT.squareDual L` has the plaquettes as vertices and the same
links, where a link joins the two plaquettes on its sides.

Let `D` be a set of links. The hypothesis `(squareDual L).Peels D S w` says that the list `w`
removes the links of `D` one after the other, such that each link, when it is removed, has a side
`v` (given by a Boolean in `w`) that is not a side of any link still left, and `S` is the set of
these plaquettes `v`. Such a list exists for a forest `D`.

Given arbitrary values on all links, go through `w` and replace the value on each link by the one
which makes the product around the chosen plaquette equal to `1`. The result is flat at every
plaquette of `S`, and its values outside `D` are the given ones. This works in every group: each
step uses two multiplications and one inverse.

The sides of a plaquette `v` are written `side v s d`, where `d` is the direction of the link and
`s = false` for the sides that start at `v`.

## Main definitions

* `LGT.QuantumDouble.missingSide`: one side of a flat plaquette in terms of the other three.
* `LGT.QuantumDouble.repair`, `LGT.QuantumDouble.fill`: the change of one link and the iteration
  over a list.

## Main results

* `LGT.QuantumDouble.fill_outside`: the links outside `D` keep their values.
* `LGT.QuantumDouble.fill_solves`: the result is flat on `S`.
-/

open Finset LGT.GroupElement LGT.SquareDual

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type*} [Group G] {D : Finset ((ZMod L × ZMod L) × Bool)}
  {S : Finset (ZMod L × ZMod L)} {w : List (((ZMod L × ZMod L) × Bool) × Bool)}

/-- The value on the side `side v s d` of the plaquette `v` for which the product around `v` is `1`,
computed from the values of `x` on the other three sides. -/
def missingSide (v : 𝒱) (s d : Bool) (x : ℰ → G) : G :=
  let a := x (side v false false)
  let b := x (side v true true)
  let c := x (side v true false)
  let t := x (side v false true)
  match s, d with
  | false, false => t * c * b⁻¹
  | true, true => a⁻¹ * t * c
  | true, false => t⁻¹ * a * b
  | false, true => a * b * c⁻¹

/-- Change the value on the link `e` so that the plaquette `face e s` on one of its two sides
becomes flat, for a link with two different plaquettes on its sides. -/
def repair (x : ℰ → G) (e : ℰ) (s : Bool) : ℰ → G :=
  Function.update x e (missingSide (face e s) s e.2 x)

/-- Apply `repair` for the links and sides in the list `w`, from left to right. -/
def fill (w : List (ℰ × Bool)) (x : ℰ → G) : ℰ → G :=
  w.foldl (fun y p ↦ repair y p.1 p.2) x

/-- If the list `w` consists of the links of `D`, each once, then `fill w x` agrees with `x` outside
`D`. -/
theorem fill_outside (h : (squareDual L).Peels D S w) (x : ℰ → G) {a : ℰ} (ha : a ∉ D) :
    fill w x a = x a := by
  induction h generalizing x with
  | nil => rfl
  | @cons e s D S w he hd hv t ih =>
    have h1 : a ≠ e := fun h ↦ ha (mem_insert.2 (Or.inl h))
    change fill w (repair x e s) a = _
    rw [ih _ (fun h ↦ ha (mem_insert_of_mem h)), repair, Function.update_of_ne h1]

/-- The plaquette `v` is flat if and only if the products along its two paths from `v` to the
opposite corner are equal. -/
theorem face_iff (v : 𝒱) (x : ℰ → G) :
    (squarePlaquette v).holonomy x = 1 ↔ x (side v false false) * x (side v true true) =
      x (side v false true) * x (side v true false) := by
  rw [holonomy_squarePlaquette, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rfl

private theorem repair_lemma (x y : ℰ → G) (v : 𝒱) (s d : Bool)
    (h : ∀ a b, y (side v a b) = if a = s ∧ b = d then missingSide v s d x
      else x (side v a b)) : (squarePlaquette v).holonomy y = 1 := by
  rw [face_iff, h, h, h, h]
  cases s <;> cases d <;> simp [missingSide, mul_assoc]

/-- If the two plaquettes at the link `e` are different, then `e` is exactly one of the four
sides of each of them. -/
theorem side_eq_link {e : ℰ} (hd : (squareDual L).src e ≠ (squareDual L).dst e)
    (s a b : Bool) : side (face e s) a b = e ↔ a = s ∧ b = e.2 := by
  constructor
  · intro he
    have ht : face e a = face e s :=
      (congrArg (face · a) he).symm.trans (face_side _ _ _)
    refine ⟨?_, congrArg Prod.snd he⟩
    cases s <;> cases a <;> first | rfl | exact (hd ht).elim | exact (hd ht.symm).elim
  rintro ⟨rfl, rfl⟩
  exact side_face _ _

/-- If `w` removes the links of `D` with the plaquettes `S`, each link last at its plaquette, then
`fill w x` is flat at every plaquette of `S`, for every configuration `x`. -/
theorem fill_solves (h : (squareDual L).Peels D S w) (x : ℰ → G) :
    ∀ v ∈ S, (squarePlaquette v).holonomy (fill w x) = 1 := by
  induction h generalizing x with
  | nil => simp
  | @cons e s D S w he hd hv t ih =>
    change ∀ v ∈ insert (face e s) S, (squarePlaquette v).holonomy (fill w (repair x e s)) = 1
    intro v hv'
    rcases mem_insert.1 hv' with rfl | hv'
    · apply repair_lemma x _ _ s e.2
      intro a b
      have hn : side (face e s) a b ∉ D := by
        intro ha
        change face e s ∉ _ at hv
        exact hv (by simpa only [face_side] using face_mem ha a)
      rw [fill_outside t _ hn, repair, Function.update_apply]
      simp only [side_eq_link hd]
    exact ih _ _ hv'

end LGT.QuantumDouble
