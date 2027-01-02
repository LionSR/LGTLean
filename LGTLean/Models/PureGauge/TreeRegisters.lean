/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleGeneral
import LGTLean.Net.ReversibleUpdate

/-!
# Coordinates of a gauge field adapted to a spanning tree of the square torus

Setting: the `L × L` square torus with vertices `(x, y) ∈ (ℤ/L)²` and links `(x, y, false)` to
`(x + 1, y)` and `(x, y, true)` to `(x, y + 1)`, with an element of a group `G` on every link. The
spanning tree `squareTorusTreeLinks`, rooted at the origin, consists of the horizontal links that
do not wrap around the torus and the vertical links of the column `x = 0` that do not wrap. Every
vertex `v ≠ 0` has one incoming tree link, `parent v`.

A configuration `g` of the links is determined by a gauge transformation `k` with `k(0) = 1` and a
configuration `h` that equals `1` on the tree: `g_e = k(src e) h_e k(dst e)⁻¹`. Since there are as
many tree links as vertices `v ≠ 0`, the pair `(k, h)` can be stored in one family
`y : links → G`, with `k(v)` on the link `parent v` and `h` on the links outside the tree, and
`unpack` is the map `y ↦ g`.

The file shows that the output `g_e` depends on at most three coordinates of `y`, and that
`unpack` is triangular: for a suitable order of the links, `y_e` is determined by `g_e` and by the
coordinates of smaller order among those on which `g_e` depends. The group may be nonabelian. The
triangular form implies, for a finite group, that any set of outputs can be updated in place by a
reversible operation
(`LGTLean/Net/ReversibleUpdate.lean`).

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.parent`, `LGT.QuantumDouble.TreeRegisters.reads`,
  `LGT.QuantumDouble.TreeRegisters.order`, `LGT.QuantumDouble.TreeRegisters.unpack`

## Main results

* `LGT.QuantumDouble.TreeRegisters.unpack_reads`, `LGT.QuantumDouble.TreeRegisters.triangular`
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- The tree link that ends at the vertex `v ≠ 0`: the vertical link from `(0, y - 1)` for
`v = (0, y)`, and the horizontal link from `(x - 1, y)` for `v = (x, y)` with `x ≠ 0`. The value
at the origin is not used. -/
def parent (v : 𝒱) : ℰ :=
  if v.1 = 0 then ((0, v.2 - 1), true) else ((v.1 - 1, v.2), false)

omit [NeZero L] in
/-- The link `parent v` ends at `v`. -/
theorem parent_dst (v : 𝒱) : (squareTorus L).dst (parent v) = v := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0 <;> simp [parent, hx]

omit [NeZero L] in
/-- For `v ≠ 0` the link `parent v` belongs to the tree. -/
theorem parent_mem {v : 𝒱} (hv : v ≠ 0) : parent v ∈ squareTorusTreeLinks := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy ↦ hv (Prod.ext hx hy)
    simp [parent, squareTorusTreeLinks, hx, hy]
  · simp [parent, squareTorusTreeLinks, hx]

/-- The distance `x + y` of the vertex `(x, y)`, `0 ≤ x, y < L`, from the root along the tree. -/
def level (v : 𝒱) := v.1.val + v.2.val

/-- A tree link `e` ends at a vertex other than the origin, it is the parent link of this vertex,
and its source is closer to the root than its end. -/
theorem tree_step {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    (squareTorus L).dst e ≠ 0 ∧ parent ((squareTorus L).dst e) = e ∧
      level ((squareTorus L).src e) < level ((squareTorus L).dst e) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  change (d = false ∧ x + 1 ≠ 0) ∨ (d = true ∧ x = 0 ∧ y + 1 ≠ 0) at he
  rcases he with ⟨rfl, hx⟩ | ⟨rfl, rfl, hy⟩
  · change x + 1 ≠ 0 at hx
    refine ⟨fun h ↦ hx (congrArg Prod.fst h), ?_, ?_⟩
    · simp [parent, hx]
    · simp [level, val_add_one_of_ne_zero hx]
  · change y + 1 ≠ 0 at hy
    refine ⟨fun h ↦ hy (congrArg Prod.snd h), ?_, ?_⟩
    · simp [parent]
    · simp [level, val_add_one_of_ne_zero hy]

open scoped Classical in
/-- The order of the coordinates in which `unpack` is triangular: the distance from the root of
the end of `e` for a tree link, and `2 L`, larger than all these distances, for the other links.
-/
def order (e : ℰ) := if e ∈ squareTorusTreeLinks then level ((squareTorus L).dst e) else 2 * L

theorem level_lt (v : 𝒱) : level v < 2 * L := by
  have := v.1.val_lt
  have := v.2.val_lt
  unfold level
  omega

omit [NeZero L] in
theorem order_parent {v : 𝒱} (hv : v ≠ 0) : order (parent v) = level v := by
  rw [order, ite_eq_left (parent_mem hv), parent_dst]

/-- The coordinate that holds the gauge transformation at `v`, as a set: `{parent v}` for `v ≠ 0`,
and empty at the origin, where the gauge transformation is `1`. -/
def control (v : 𝒱) : Finset ℰ := if v = 0 then ∅ else {parent v}

omit [NeZero L] in
theorem mem_control {e : ℰ} {v : 𝒱} : e ∈ control v ↔ v ≠ 0 ∧ e = parent v := by
  by_cases h : v = 0 <;> simp [control, h]

/-- The links whose coordinates determine the output `(unpack y)_e`: `e` itself and the parent
links of its two ends, as far as these are not the origin. -/
def reads (e : ℰ) : Finset ℰ :=
  insert e (control ((squareTorus L).src e) ∪ control ((squareTorus L).dst e))

omit [NeZero L] in
theorem mem_reads {e f : ℰ} :
    f ∈ reads e ↔ f = e ∨
      f ∈ control ((squareTorus L).src e) ∨ f ∈ control ((squareTorus L).dst e) := by
  simp [reads]

variable {G : Type} [Group G]

/-- The gauge transformation stored in the coordinates `y`: `1` at the origin and `y_{parent v}`
at `v ≠ 0`. -/
def gauges (y : ℰ → G) (v : 𝒱) : G := if v = 0 then 1 else y (parent v)

open scoped Classical in
/-- The configuration in tree gauge stored in the coordinates `y`: `1` on the tree and `y_e` on
the other links. -/
def background (y : ℰ → G) (e : ℰ) : G := if e ∈ squareTorusTreeLinks then 1 else y e

/-- The configuration `g_e = k(src e) h_e k(dst e)⁻¹` with the coordinates `y`, where
`k = gauges y` and `h = background y`. -/
def unpack (y : ℰ → G) : ℰ → G := gaugeAct (Λ := squareTorus L) (gauges y) (background y)

theorem gauges_dst (y : ℰ → G) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    gauges y ((squareTorus L).dst e) = y e := by
  simp only [gauges, (tree_step he).1, ↓reduceIte, (tree_step he).2.1]

omit [NeZero L] in
theorem gauges_congr {v : 𝒱} {x y : ℰ → G} (h : ∀ u ∈ control v, x u = y u) :
    gauges x v = gauges y v := by
  by_cases hv : v = 0
  · simp [hv, gauges]
  · simpa [gauges, hv] using h _ (mem_control.2 ⟨hv, rfl⟩)

omit [NeZero L] in
/-- The output `(unpack y)_e` depends only on the coordinates in `reads e`, and `e ∈ reads e`. -/
theorem unpack_reads : Reads (unpack (L := L) (G := G)) reads := by
  refine ⟨fun v ↦ mem_reads.2 (Or.inl rfl), fun e x y h ↦ ?_⟩
  have hs : gauges x ((squareTorus L).src e) = gauges y ((squareTorus L).src e) :=
    gauges_congr fun u hu ↦ h u (mem_reads.2 (.inr (.inl hu)))
  have ht : gauges x ((squareTorus L).dst e) = gauges y ((squareTorus L).dst e) :=
    gauges_congr fun u hu ↦ h u (mem_reads.2 (.inr (.inr hu)))
  simp only [unpack, gaugeAct, hs, ht, background, h e (mem_reads.2 (.inl rfl))]

/-- **`unpack` is triangular**: if `x` and `y` agree on the links of order smaller than that of
`e` and `(unpack x)_e = (unpack y)_e`, then `x_e = y_e`. -/
theorem triangular : Triangular (unpack (L := L) (G := G)) order := by
  intro e x y h he
  have hv (v : 𝒱) (hlt : level v < order e) : gauges x v = gauges y v := by
    apply gauges_congr
    intro u hu
    obtain ⟨hne, rfl⟩ := mem_control.1 hu
    exact h _ ((order_parent hne).trans_lt hlt)
  by_cases hm : e ∈ squareTorusTreeLinks
  · have hr : order e = level ((squareTorus L).dst e) := by simp [order, hm]
    have h1 := hv ((squareTorus L).src e) ((tree_step hm).2.2.trans_eq hr.symm)
    simpa only [unpack, gaugeAct, h1, gauges_dst _ hm, background, hm, ↓reduceIte,
      mul_one, mul_right_inj, _root_.inv_inj] using he
  · have hr : order e = 2 * L := by simp [order, hm]
    have h1 (v) := hv v ((level_lt v).trans_eq hr.symm)
    simpa only [unpack, gaugeAct, h1, background, hm, ↓reduceIte, mul_left_inj, mul_right_inj]
      using he

end LGT.QuantumDouble.TreeRegisters

end
