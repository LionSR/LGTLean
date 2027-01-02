/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Gauge.SpanningForest

/-!
# Two free windings on the punctured torus

For an arbitrary group, choose a spanning tree and prescribe the link
labels on that tree. There is a unique flat field away from the corner
with those labels and any specified pair of windings.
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
theorem winding_puncture (i : G × G) :
    FlatAway (-1, -1) (windingConfig (L := L) i.1 i.2) := by
  intro v hv
  simp only [holonomy_squarePlaquette, windingConfig, ite_true, Bool.false_eq_true, ite_false]
  split_ifs with h1 h2 <;> try simp
  exact (hv (Prod.ext (eq_neg_of_add_eq_zero_left h1)
    (eq_neg_of_add_eq_zero_left h2))).elim

variable {x y : (ZMod L × ZMod L) × Bool → G}

/-- Uniqueness from the two winding labels and the values on one
spanning tree. No finiteness, commutativity or flatness at the corner. -/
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
