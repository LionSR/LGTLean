/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Gauge.SpanningForest

/-!
# Flat configurations on the torus with one plaquette removed

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `G` be an arbitrary group. Consider the configurations that are flat at all
plaquettes except possibly `(-1, -1)` (`LGT.QuantumDouble.FlatAway (-1, -1)`). Their windings
`LGT.QuantumDouble.winding x` are the products along the row `y = 0` and along the column `x = 0`,
starting at the origin.

For every pair `(a, b)`, commuting or not, the configuration `windingConfig a b`, with the value `a`
on the horizontal links that end in the column `0`, `b` on the vertical links that end in the row
`0`, and `1` elsewhere, belongs to this set and has the windings `(a, b)`. Two configurations of the
set are equal if they have the same windings and agree on a spanning tree of the torus: after the
gauge transformation along the standard tree both become `windingConfig a b`, and the two gauge
transformations agree because they agree along the spanning tree.

## Main results

* `LGT.QuantumDouble.winding_puncture`: `windingConfig a b` is flat away from `(-1, -1)`.
* `LGT.QuantumDouble.FlatAway.eq_of_winding`: uniqueness.
-/

open Finset ManyBody LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

omit [NeZero L] in
/-- For every pair of group elements the configuration `windingConfig i.1 i.2` is flat at all
plaquettes except possibly `(-1, -1)`. -/
theorem winding_puncture (i : G × G) :
    FlatAway (-1, -1) (windingConfig (L := L) i.1 i.2) := by
  intro v hv
  simp only [holonomy_squarePlaquette, windingConfig, ite_true, Bool.false_eq_true, ite_false]
  split_ifs with h1 h2 <;> try simp
  exact (hv (Prod.ext (eq_neg_of_add_eq_zero_left h1)
    (eq_neg_of_add_eq_zero_left h2))).elim

variable {x y : (ZMod L × ZMod L) × Bool → G}

/-- Let `D` be a spanning tree of the torus, that is, a forest with `L² - 1` links. Two
configurations that are flat at all plaquettes except possibly `(-1, -1)`, agree on `D` and
have the same windings are equal. -/
theorem FlatAway.eq_of_winding (hx : FlatAway (-1, -1) x)
    (hy : FlatAway (-1, -1) y) (hD : (squareTorus L).ForestOn D)
    (hc : D.card + 1 = L ^ 2) (h : ∀ e ∈ D, x e = y e) (hi : winding x = winding y) :
    x = y := by
  have ha := hx.tree
  rw [hi, ← hy.tree] at ha
  have he : treeGauge x = treeGauge y := by
    have hcard : D.card + 1 = Fintype.card 𝒱 := by
      rw [hc, Fintype.card_prod, ZMod.card, sq]
    funext v
    refine hD.propagate hcard (0, 0) (fun a ↦ treeGauge x a = treeGauge y a)
      (by simp [treeGauge]) (fun e he ↦ ?_) v
    have hh := congrFun ha e
    simp only [gaugeAct, h e he] at hh
    constructor <;> intro hv <;> rw [hv] at hh <;> simpa using hh
  rw [he] at ha
  have hh := congrArg (gaugeAct (Λ := squareTorus L) (treeGauge y)⁻¹) ha
  simpa only [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one] using hh

end LGT.QuantumDouble

end
