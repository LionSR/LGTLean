/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Schedule
import LGTLean.Gauge.Lattice

/-!
# Producing a gauge orbit with two-site gates

Use one physical link register as a buffer in each block. Boundary
vertices remain available until the inter-block links have been
computed. Interior vertices can be forgotten on their last use.
A marked link carries a control symbol before gauge transformation.
The group may be noncommutative.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep

variable {V E I M G : Type} [Group G]

/-- Data of the blocked lattice. Markers such as winding variables
can be placed on several links. -/
structure Layout (V E I M : Type) where
  graph : Lattice V E
  root : V
  mark : E → Option M
  owner : V → I
  core : Finset V
  pivot : I → E

/-- A register may store vertex, control and physical link values. -/
structure Bag (V E M : Type) where
  vertices : Finset V
  controls : Finset M
  links : Finset E

/-- Maximum number of symbols, including work space. -/
def Bag.fits (b : ℕ) (a : Bag V E M) :=
  a.vertices.card + a.controls.card + a.links.card ≤ b

namespace Layout

variable (l : Layout V E I M)

/-- Independent vertex gauges except at the root, and independent control values. -/
abbrev Input (l : Layout V E I M) (G : Type) [One G] :=
  {k : V → G // k l.root = 1} × (M → G)

/-- Fixed field before the gauge transformation. -/
def initial (x : l.Input G) (e : E) : G :=
  match l.mark e with
  | none => 1
  | some m => x.2 m

/-- Desired output in link coordinates. -/
def result (x : l.Input G) (e : E) : G :=
  x.1.val (l.graph.src e) * l.initial x e * (x.1.val (l.graph.dst e))⁻¹

/-- The register contains the same data on both inputs. -/
def agrees (a : Bag V E M) (x y : l.Input G) : Prop :=
  (∀ v ∈ a.vertices, x.1.val v = y.1.val v) ∧
  (∀ m ∈ a.controls, x.2 m = y.2 m) ∧ (∀ e ∈ a.links, l.result x e = l.result y e)

/-- Capacity is charged on a sufficient record. This also handles
correlated lists of outputs with many redundant labels. -/
def Small (b : ℕ) (a : Bag V E M) : Prop :=
  ∃ p : Bag V E M, p.fits b ∧
    ∀ {G : Type} [Group G] (x y : l.Input G), l.agrees p x y → l.agrees a x y

theorem small {b : ℕ} {a : Bag V E M} (h : a.fits b) : l.Small b a :=
  ⟨a, h, fun _ _ hh ↦ hh⟩

/-- The root costs no storage. -/
theorem small_erase [DecidableEq V] {b : ℕ} {a : Bag V E M}
    (h : (a.vertices.erase l.root).card + a.controls.card + a.links.card ≤ b) :
    l.Small b a := by
  refine ⟨⟨a.vertices.erase l.root, a.controls, a.links⟩, h,
    fun x y hh ↦ ⟨fun v hv ↦ ?_, hh.2⟩⟩
  by_cases he : v = l.root
  · subst v
    exact x.1.property.trans y.1.property.symm
  exact hh.1 _ (mem_erase.2 ⟨he, hv⟩)

variable (G) in
/-- A reversible routing certificate, parameterized by memory per site and joins. -/
abbrev Route (b n : ℕ) :=
  ManyBody.Routing.Path (S := E) (l.Small b) (l.agrees (G := G)) n

variable {l} {x y : l.Input G} {e : E}

theorem result_iff (h : l.mark e = none) (he : l.result x e = l.result y e) :
    x.1.val (l.graph.src e) = y.1.val (l.graph.src e) ↔
      x.1.val (l.graph.dst e) = y.1.val (l.graph.dst e) := by
  simp only [result, initial, h, mul_one] at he
  constructor <;> intro hh <;> rw [hh] at he <;> simpa using he

theorem recover_control {m : M} (h : l.mark e = some m)
    (hs : x.1.val (l.graph.src e) = y.1.val (l.graph.src e))
    (hd : x.1.val (l.graph.dst e) = y.1.val (l.graph.dst e))
    (he : l.result x e = l.result y e) : x.2 m = y.2 m := by
  simpa only [result, initial, h, hs, hd, mul_left_inj, mul_right_inj] using he

end Layout

end LGT.GaugeSweep

end
