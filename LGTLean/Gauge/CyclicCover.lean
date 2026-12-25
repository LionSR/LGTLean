/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import Mathlib.Data.ZMod.Basic

/-!
# Lattices repeated along a ring

Let `Γ` be a finite lattice and `C` a set of its links, the links that cross a cut. The *cyclic
cover* of length `N` has the vertices `(x, j)` and the links `(e, j)` for `j` modulo `N`
(`LGT.Lattice.cyclicCover`): a link `e` outside `C` joins vertices of the same layer `j`, and a link
`e` in `C` leads from the layer `j - 1` to the layer `j`.

A row of the square lattice with its horizontal links and with the vertical links as loops, all in
`C`, gives the square lattice on a torus of circumference `N` in the vertical direction and of the
width of the row. The row may be closed or open, it may consist of several rows of the square
lattice, for a state whose tensors have a period larger than one, and it may have any dimension.

A path is lifted to the cover from every layer (`LGT.Lattice.Path.lift`). The lift of a path without
links of `C` stays in its layer; a path that crosses the cut once upwards and returns to its vertex
gives a line in the direction of the ring (`LGT.Lattice.Path.column`). Two of these lines and two
paths inside of layers bound a rectangle (`LGT.Lattice.Path.rectangle`), and the holonomy of the
rectangle is a product of holonomies of paths of `Γ` in the gauge fields of the single layers
(`LGT.Lattice.Path.holonomy_rectangle`).

Source for the use of the construction: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115,
`SU2PEPS.tex`, lines 1227–1250 (the rows of a cylinder) and lines 1516–1527 (rectangular Wilson
loops).
-/

namespace LGT

namespace Lattice

variable {X E : Type*}

/-- **The cyclic cover** of length `N` of a lattice `Γ` with the links `C` crossing a cut: the links
outside `C` stay in a layer, the links in `C` lead from the layer `j - 1` to the layer `j`. -/
def cyclicCover (Γ : Lattice X E) (C : Set E) [DecidablePred (· ∈ C)] (N : ℕ) :
    Lattice (X × ZMod N) (E × ZMod N) where
  src e := (Γ.src e.1, if e.1 ∈ C then e.2 - 1 else e.2)
  dst e := (Γ.dst e.1, e.2)

namespace Path

variable {Γ : Lattice X E} (C : Set E) [DecidablePred (· ∈ C)] {N : ℕ}

/-- The layer in which the lift of a path that starts in the layer `j` ends. -/
def endLayer : ∀ {x y : X}, Γ.Path x y → ZMod N → ZMod N
  | _, _, nil _, j => j
  | _, _, forward e p, j => p.endLayer (if e ∈ C then j + 1 else j)
  | _, _, backward e p, j => p.endLayer (if e ∈ C then j - 1 else j)

private theorem src_lift (e : E) (j : ZMod N) :
    (Γ.cyclicCover C N).src (e, if e ∈ C then j + 1 else j) = (Γ.src e, j) := by
  by_cases h : e ∈ C <;> simp [cyclicCover, h]

/-- **The lift of a path** to the cyclic cover, starting in the layer `j`. -/
def lift : ∀ {x y : X} (p : Γ.Path x y) (j : ZMod N),
    (Γ.cyclicCover C N).Path (x, j) (y, p.endLayer C j)
  | _, _, nil x, j => nil (x, j)
  | _, _, forward e p, j =>
    (forward (Λ := Γ.cyclicCover C N) (e, if e ∈ C then j + 1 else j) (p.lift _)).cast
      (src_lift C e j) rfl
  | _, _, backward e p, j => backward (Λ := Γ.cyclicCover C N) (e, j) (p.lift _)

/-- The gauge field on the lift of a path starting with a link followed forwards. -/
theorem holonomy_lift_forward {G : Type*} [Group G] (g : E × ZMod N → G) (e : E) {y : X}
    (p : Γ.Path (Γ.dst e) y) (j : ZMod N) :
    ((forward e p).lift C j).holonomy g = g (e, if e ∈ C then j + 1 else j) *
      (p.lift C (if e ∈ C then j + 1 else j)).holonomy g :=
  holonomy_cast (Λ := Γ.cyclicCover C N) g (src_lift C e j) rfl _

/-- The gauge field on the lift of a path starting with a link followed backwards. -/
theorem holonomy_lift_backward {G : Type*} [Group G] (g : E × ZMod N → G) (e : E) {y : X}
    (p : Γ.Path (Γ.src e) y) (j : ZMod N) :
    ((backward e p).lift C j).holonomy g = (g (e, j))⁻¹ *
      (p.lift C (if e ∈ C then j - 1 else j)).holonomy g :=
  rfl

/-- A path without links of the cut returns to its layer. -/
theorem endLayer_of_forall_notMem : ∀ {x y : X} (p : Γ.Path x y),
    (∀ t ∈ p.steps, t.1 ∉ C) → ∀ j : ZMod N, p.endLayer C j = j
  | _, _, nil _, _, _ => rfl
  | _, _, forward e p, h, j => by
    have he : e ∉ C := h (e, false) (by simp)
    rw [endLayer, ite_eq_right he]
    exact endLayer_of_forall_notMem p (fun t ht ↦ h t (by simp [ht])) j
  | _, _, backward e p, h, j => by
    have he : e ∉ C := h (e, true) (by simp)
    rw [endLayer, ite_eq_right he]
    exact endLayer_of_forall_notMem p (fun t ht ↦ h t (by simp [ht])) j

variable {G : Type*} [Group G]

/-- **The holonomy of the lift of a path without links of the cut** is the holonomy of the path in
the gauge field of its layer. -/
theorem holonomy_lift_of_forall_notMem (g : E × ZMod N → G) : ∀ {x y : X} (p : Γ.Path x y),
    (∀ t ∈ p.steps, t.1 ∉ C) → ∀ j : ZMod N,
      (p.lift C j).holonomy g = p.holonomy fun e ↦ g (e, j)
  | _, _, nil _, _, _ => rfl
  | _, _, forward e p, h, j => by
    have he : e ∉ C := h (e, false) (by simp)
    rw [holonomy_lift_forward, holonomy, ite_eq_right he,
      holonomy_lift_of_forall_notMem g p (fun t ht ↦ h t (by simp [ht])) j]
  | _, _, backward e p, h, j => by
    have he : e ∉ C := h (e, true) (by simp)
    rw [holonomy_lift_backward, holonomy, ite_eq_right he,
      holonomy_lift_of_forall_notMem g p (fun t ht ↦ h t (by simp [ht])) j]

section Column

variable {C} {e : E} (he : e ∈ C) (c : Γ.Path (Γ.dst e) (Γ.src e)) (hc : ∀ t ∈ c.steps, t.1 ∉ C)

/-- The lift of a path that crosses the cut once, along `e`, and returns to its vertex. -/
def columnStep (j : ZMod N) : (Γ.cyclicCover C N).Path (Γ.src e, j) (Γ.src e, j + 1) :=
  ((forward e c).lift C j).cast rfl (by
    rw [endLayer, ite_eq_left he, endLayer_of_forall_notMem C c hc])

/-- **A line in the direction of the ring**: `T` steps, each with one link of the cut, from the
layer `j` to the layer `j + T`. -/
def column : ∀ (T : ℕ) (j : ZMod N),
    (Γ.cyclicCover C N).Path (Γ.src e, j) (Γ.src e, j + (T : ZMod N))
  | 0, j => (nil (Γ.src e, j)).cast rfl (by rw [Nat.cast_zero, add_zero])
  | T + 1, j => (column T j).append ((columnStep he c hc (j + (T : ZMod N))).cast rfl (by
      rw [Nat.cast_succ, add_assoc]))

/-- The holonomy of one step of the line is that of the path of `Γ` in the gauge field of the layer
in which the step ends. -/
theorem holonomy_columnStep (g : E × ZMod N → G) (j : ZMod N) :
    (columnStep he c hc j).holonomy g = (forward e c).holonomy fun e ↦ g (e, j + 1) := by
  rw [columnStep, holonomy_cast, holonomy_lift_forward, holonomy, ite_eq_left he,
    holonomy_lift_of_forall_notMem C g c hc]

theorem holonomy_column (g : E × ZMod N → G) (j : ZMod N) : ∀ T : ℕ,
    (column he c hc T j).holonomy g =
      ((List.range T).map fun i : ℕ ↦ (forward e c).holonomy fun e ↦ g (e, j + i + 1)).prod
  | 0 => by
    rw [column, holonomy_cast]
    rfl
  | T + 1 => by
    rw [column, holonomy_append, holonomy_column g j T, holonomy_cast, holonomy_columnStep,
      List.prod_range_succ]

end Column

section Rectangle

variable {C} {e₁ e₂ : E} (he₁ : e₁ ∈ C) (c₁ : Γ.Path (Γ.dst e₁) (Γ.src e₁))
  (hc₁ : ∀ t ∈ c₁.steps, t.1 ∉ C) (he₂ : e₂ ∈ C) (c₂ : Γ.Path (Γ.dst e₂) (Γ.src e₂))
  (hc₂ : ∀ t ∈ c₂.steps, t.1 ∉ C) (p q : Γ.Path (Γ.src e₁) (Γ.src e₂))
  (hp : ∀ t ∈ p.steps, t.1 ∉ C) (hq : ∀ t ∈ q.steps, t.1 ∉ C)

/-- A path inside a layer. -/
def inLayer {x y : X} (p : Γ.Path x y) (hp : ∀ t ∈ p.steps, t.1 ∉ C) (j : ZMod N) :
    (Γ.cyclicCover C N).Path (x, j) (y, j) :=
  (p.lift C j).cast rfl (by rw [endLayer_of_forall_notMem C p hp])

theorem holonomy_inLayer {x y : X} (p : Γ.Path x y) (hp : ∀ t ∈ p.steps, t.1 ∉ C) (j : ZMod N)
    (g : E × ZMod N → G) : (p.inLayer hp j).holonomy g = p.holonomy fun e ↦ g (e, j) := by
  rw [inLayer, holonomy_cast, holonomy_lift_of_forall_notMem C g p hp]

/-- **A rectangle of height `T`**: the path `p` in the layer `0`, the line `c₂` up to the layer `T`,
the path `q` backwards in the layer `T`, and the line `c₁` down to the layer `0`. -/
def rectangle (N T : ℕ) : (Γ.cyclicCover C N).Path (Γ.src e₁, 0) (Γ.src e₁, 0) :=
  (((p.inLayer hp 0).append (column he₂ c₂ hc₂ T 0)).append
    (q.inLayer hq (0 + (T : ZMod N))).reverse).append (column he₁ c₁ hc₁ T 0).reverse

/-- **The holonomy of a rectangle** as a product over the layers. The gauge field of the layer `0`
occurs in the path `p`, that of the layer `T` in `q` and in the last steps of the two lines, and
those of the layers between them in one step of each line. -/
theorem holonomy_rectangle (g : E × ZMod N → G) (T : ℕ) :
    (rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq N T).holonomy g =
      (p.holonomy fun e ↦ g (e, 0)) *
        ((List.range T).map fun i : ℕ ↦
          (forward e₂ c₂).holonomy fun e ↦ g (e, (i : ZMod N) + 1)).prod *
          (q.holonomy fun e ↦ g (e, (T : ZMod N)))⁻¹ *
        (((List.range T).map fun i : ℕ ↦
          (forward e₁ c₁).holonomy fun e ↦ g (e, (i : ZMod N) + 1)).prod)⁻¹ := by
  rw [rectangle, holonomy_append, holonomy_append, holonomy_append, holonomy_reverse,
    holonomy_reverse, holonomy_column, holonomy_column, holonomy_inLayer, holonomy_inLayer]
  simp only [zero_add]

end Rectangle

end Path

end Lattice

end LGT
