/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeCircuit
import LGTLean.Net.Routing.Parallel
import LGTLean.Net.Routing.Near

/-!
# A gauge transformation off the spanning tree, one end of the links at a time

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The spanning tree with the root `(0, 0)` consists of the horizontal links that do
not end in the column `x = 0` and the vertical links of this column that do not end in the row
`y = 0`. As in `LGTLean.Models.PureGauge.TreeRegisters`, a configuration `z` is a set of
coordinates: the value on the tree link that enters a vertex `v` is the gauge at `v` (`gauges z`,
equal to `1` at the root), and `unpack z` is the gauge transform by `gauges z` of the configuration
that is `1` on the tree and `z` off the tree.

On the `L² + 1` links `e` outside the tree, `unpack` is `z e ↦ k (src e) * z e * (k (dst e))⁻¹` with
`k = gauges z`. It is the composition of two maps which multiply by the gauge at one end only,
`half false` at the source and `half true` at the target. Each of them leaves the tree links fixed,
so that the gauges do not change in between. The new value at `e` depends on `z e` and on the tree
link that enters the chosen end of `e` (`endReads`). Two links in the same direction with the same
end are equal (`end_inj`), so the updates of all links in one direction can be done in parallel.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.Dyadic.endpoint`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.endReads`, `LGT.QuantumDouble.TreeRegisters.Dyadic.half`:
  one end of a link, the registers it needs, and the one-sided transformation.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.treeSet_card`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.outside_card`: the tree has `L² - 1` links, its complement
  `L² + 1`.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.halves`: the two one-sided transformations give `unpack`
  off the tree.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.half_triangular`: the one-sided transformation is
  invertible link by link.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- The starting points of the links `e` and `f` have distance at most `t` in the `ℓ¹` distance
of the torus. -/
def near (t : ℕ) (e f : ℰ) := (linkGeometry L).dist e f ≤ t

open scoped Classical in
/-- The links of the spanning tree of the torus as a finite set. -/
def treeSet (L : ℕ) [NeZero L] : Finset (TorusLink L L) :=
  univ.filter fun e ↦ e ∈ squareTorusTreeLinks

@[simp] theorem mem_treeSet {e : ℰ} : e ∈ treeSet L ↔ e ∈ squareTorusTreeLinks := by
  simp [treeSet]

/-- The spanning tree has `L² - 1` links. -/
theorem treeSet_card (L : ℕ) [NeZero L] : (treeSet L).card = L ^ 2 - 1 := by
  have he : treeSet L = ((univ : Finset (ZMod L × ZMod L)).erase 0).image parent := by
    ext e
    rw [mem_treeSet, mem_image]
    constructor
    · intro h
      exact ⟨_, mem_erase.2 ⟨(tree_step h).1, mem_univ _⟩, (tree_step h).2.1⟩
    rintro ⟨v, hv, rfl⟩
    exact parent_mem (mem_erase.1 hv).1
  rw [he, card_image_of_injective _ (Function.LeftInverse.injective parent_dst),
    card_erase_of_mem (mem_univ _)]
  simp [sq]

/-- There are `L² + 1` links outside the spanning tree. -/
theorem outside_card (L : ℕ) [NeZero L] : (treeSet L)ᶜ.card = L ^ 2 + 1 := by
  rw [card_compl, treeSet_card]
  have : 0 < L ^ 2 := pow_pos (NeZero.pos _) _
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, TorusLink]
  rw [← sq]
  omega

/-- The vertex `dst e` for `b = true` and `src e` for `b = false`. -/
def endpoint (b : Bool) (e : ℰ) := if b then (squareTorus L).dst e else (squareTorus L).src e

omit [NeZero L] in
/-- Two links in the same direction with the same source, or with the same target, are equal. -/
theorem end_inj {b : Bool} {e f : ℰ} (h : e.2.toNat = f.2.toNat)
    (he : endpoint b e = endpoint b f) : e = f := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases f with ⟨⟨z, w⟩, c⟩
  cases b <;> cases d <;> cases c <;> simp_all [endpoint, Bool.toNat]

/-- The registers on which the one-sided transformation at the link `e` depends: `e` itself and,
unless the chosen end is the origin, the tree link that enters this end. -/
def endReads (b : Bool) (e : ℰ) := insert e (control (endpoint b e))

omit [NeZero L] in
/-- The registers used by the one-sided transformation at `e` are among those used by `unpack`. -/
theorem mem_endReads {b : Bool} {e f : ℰ} (h : f ∈ endReads b e) : f ∈ reads e := by
  cases b <;> simp [endReads, endpoint, mem_reads] at * <;> tauto

/-- The gauge transformation by `gauges x` at one end of the links outside the tree:
multiplication on the right by the inverse gauge at the target for `b = true`, and on the
left by the gauge at the source for `b = false`. The values on the tree do not change. -/
def half (b : Bool) (x : ℰ → G) (e : ℰ) : G :=
  if e ∈ treeSet L then x e else if b then x e * (gauges x (endpoint b e))⁻¹
    else gauges x (endpoint b e) * x e

/-- The one-sided transformation does not change the gauges, which are stored on the tree. -/
theorem half_gauges (x : ℰ → G) (b : Bool) : gauges (half b x) = gauges x := by
  funext v
  apply gauges_congr
  intro e he
  obtain ⟨hv, rfl⟩ := mem_control.1 he
  exact ite_eq_left (mem_treeSet.2 (parent_mem hv))

/-- The new value at `e` depends only on the values on `endReads b e`. -/
theorem half_reads (b : Bool) : Reads (half (L := L) (G := G) b) (endReads b) := by
  refine ⟨fun _ ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  have he : gauges x (endpoint b e) = gauges y (endpoint b e) :=
    gauges_congr fun _ hi ↦ h _ (mem_insert_of_mem hi)
  rw [half, half, he, h _ (mem_insert_self ..)]

/-- The value at `e` before the one-sided transformation is determined by the value after it and the
values on links of smaller order, where the tree links come first. -/
theorem half_triangular (b : Bool) : Triangular (half (L := L) (G := G) b) order := by
  intro e x y h he
  by_cases ht : e ∈ treeSet L
  · simpa only [half, ht, ↓reduceIte] using he
  have hv : gauges x (endpoint b e) = gauges y (endpoint b e) := by
    apply gauges_congr
    intro u hu
    obtain ⟨hne, rfl⟩ := mem_control.1 hu
    apply h
    rw [order_parent hne, order, ite_eq_right (mt mem_treeSet.2 ht)]
    exact level_lt _
  cases b <;> simpa only [half, ht, hv, Bool.false_eq_true, ↓reduceIte,
    mul_left_inj, mul_right_inj] using he

/-- The composition of the two one-sided transformations is `unpack` outside the tree and the
identity on the tree. -/
theorem halves (x : ℰ → G) (e : ℰ) :
    half true (half false x) e = if e ∈ treeSet L then x e else unpack x e := by
  by_cases ht : e ∈ treeSet L
  · simp only [half, ht, ↓reduceIte]
  rw [half, ite_eq_right ht, ite_eq_left rfl, half_gauges]
  simp [half, ht, unpack, gaugeAct, background, mt mem_treeSet.2 ht, endpoint]

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
