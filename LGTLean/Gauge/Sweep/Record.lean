/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Schedule
import LGTLean.Gauge.Lattice

/-!
# Records for computing gauge-transformed link values

Let a directed graph with a root vertex be given, let `G` be a group, not necessarily commutative,
and let some of the links carry a mark `m`. An input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. It
determines the link values

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`,

without the middle factor on links without a mark. In the application the graph is a torus, and the
marks are the two directions in which a link can cross the periodic seam; the `u e` are then the
gauge transform by `k` of the configuration that is `c m` on the links that cross the seam in the
direction `m`, and `1` elsewhere.

The files of this directory compute all `u e` by gates on two sites, one site for each link, with
few gates and little memory at each site. This file has the bookkeeping. The data of the
computation is `LGT.GaugeSweep.Layout`, which also divides the vertices into blocks. The memory of
a site is described by a record `LGT.GaugeSweep.Bag`, the sets of vertices `v`, marks `m` and links
`e` whose values `k v`, `c m`, `u e` it contains. What matters about a record is which inputs it
distinguishes, the relation `LGT.GaugeSweep.Layout.agrees`. A program is a sequence of changes of
the records, each at one site (at no cost) or at two sites (at cost one), that preserve the joint
information at the sites involved (`LGT.GaugeSweep.Layout.Route`).

## Main definitions

* `LGT.GaugeSweep.Layout` — the graph with root, marks, blocks, boundary vertices and pivots.
* `LGT.GaugeSweep.Bag` — the record of a site.
* `LGT.GaugeSweep.Layout.result` — the value `u e` of a link.
* `LGT.GaugeSweep.Layout.Small` — a record determined by at most `b` group elements.
* `LGT.GaugeSweep.Layout.Route` — a reversible program of bounded memory and cost.

## Main results

* `LGT.GaugeSweep.Layout.result_iff` — on an unmarked link with known value, the gauge at one end
  determines the gauge at the other.
* `LGT.GaugeSweep.Layout.recover_control` — the gauges at both ends and the value of a marked link
  determine the control value.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep

variable {V E I M G : Type} [Group G]

/-- A directed graph divided into blocks, with a root, marked links, boundary vertices and a pivot
link in each block. Several links may carry the same mark; on a torus the marks are the two
directions in which a link can cross the periodic seam. -/
structure Layout (V E I M : Type) where
  /-- The directed graph, with the vertices `V` and the links `E`. -/
  graph : Lattice V E
  /-- The vertex at which the gauge transformation is `1`. -/
  root : V
  /-- The mark of a link, if it has one. A marked link has the control value of its mark as its
  value before the gauge transformation, an unmarked link has the value `1`. -/
  mark : E → Option M
  /-- The block of a vertex. -/
  owner : V → I
  /-- The boundary vertices. Their gauges stay in the buffers of the blocks until all interior
  links have been computed. -/
  core : Finset V
  /-- The link whose site is the buffer of a block. -/
  pivot : I → E

/-- The record of a site: which gauges, control values and link values it stores. -/
structure Bag (V E M : Type) where
  /-- The vertices `v` whose gauge `k v` is stored. -/
  vertices : Finset V
  /-- The marks `m` whose control value `c m` is stored. -/
  controls : Finset M
  /-- The links `e` whose value `u e` is stored. -/
  links : Finset E

/-- The record has at most `b` entries. -/
def Bag.fits (b : ℕ) (a : Bag V E M) :=
  a.vertices.card + a.controls.card + a.links.card ≤ b

namespace Layout

variable (l : Layout V E I M)

/-- The inputs `x = (k, c)` of the computation: a gauge transformation `k : V → G` with
`k root = 1` and a control value `c m : G` for every mark `m`. -/
abbrev Input (l : Layout V E I M) (G : Type) [One G] :=
  {k : V → G // k l.root = 1} × (M → G)

/-- The value of a link before the gauge transformation: `c m` on a link with the mark `m`, and `1`
on an unmarked link. -/
def initial (x : l.Input G) (e : E) : G :=
  match l.mark e with
  | none => 1
  | some m => x.2 m

/-- The value of a link after the gauge transformation,
`k (src e) * l.initial x e * (k (dst e))⁻¹`. -/
def result (x : l.Input G) (e : E) : G :=
  x.1.val (l.graph.src e) * l.initial x e * (x.1.val (l.graph.dst e))⁻¹

/-- The record `a` has the same content for the inputs `x` and `y`: all gauges, control values and
link values listed in `a` coincide. -/
def agrees (a : Bag V E M) (x y : l.Input G) : Prop :=
  (∀ v ∈ a.vertices, x.1.val v = y.1.val v) ∧
  (∀ m ∈ a.controls, x.2 m = y.2 m) ∧ (∀ e ∈ a.links, l.result x e = l.result y e)

/-- The record `a` is determined, for every group, by a record with at most `b` entries. The record
`a` itself may have more entries, if some of them are functions of the others. -/
def Small (b : ℕ) (a : Bag V E M) : Prop :=
  ∃ p : Bag V E M, p.fits b ∧
    ∀ {G : Type} [Group G] (x y : l.Input G), l.agrees p x y → l.agrees a x y

/-- A record with at most `b` entries is determined by `b` group elements. -/
theorem small {b : ℕ} {a : Bag V E M} (h : a.fits b) : l.Small b a :=
  ⟨a, h, fun _ _ hh ↦ hh⟩

/-- The root needs no memory, because its gauge is always `1`: the record `a` is determined by `b`
group elements if it has at most `b` entries other than the root. -/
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
/-- `l.Route G b n A B`: a reversible program of cost at most `n`, with one site for every link,
leads from the records `A` to the records `B`. Each step changes one site at no cost or two sites
at cost one, keeps the joint information at the sites involved, and the records before and after it
are determined by `b` group elements per site. -/
abbrev Route (b n : ℕ) :=
  ManyBody.Routing.Path (S := E) (l.Small b) (l.agrees (G := G)) n

variable {l} {x y : l.Input G} {e : E}

/-- Let the unmarked link `e` have the same value for the inputs `x` and `y`. Then the gauges of
`x` and `y` agree at the source of `e` if and only if they agree at its end. -/
theorem result_iff (h : l.mark e = none) (he : l.result x e = l.result y e) :
    x.1.val (l.graph.src e) = y.1.val (l.graph.src e) ↔
      x.1.val (l.graph.dst e) = y.1.val (l.graph.dst e) := by
  simp only [result, initial, h, mul_one] at he
  constructor <;> intro hh <;> rw [hh] at he <;> simpa using he

/-- If two inputs have the same gauges at both ends of a link with the mark `m`, and the same value
of this link, then they have the same control value at `m`. -/
theorem recover_control {m : M} (h : l.mark e = some m)
    (hs : x.1.val (l.graph.src e) = y.1.val (l.graph.src e))
    (hd : x.1.val (l.graph.dst e) = y.1.val (l.graph.dst e))
    (he : l.result x e = l.result y e) : x.2 m = y.2 m := by
  simpa only [result, initial, h, hs, hd, mul_left_inj, mul_right_inj] using he

end Layout

end LGT.GaugeSweep

end
