/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Puncture
import LGTLean.Models.PureGauge.Double.LogicalPair

/-!
# Ground states as functions of the windings, extended to a punctured torus

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `G` be a group. The windings `winding x` of a configuration `x` are the
products along the row `y = 0` and the column `x = 0`. The configuration `windingConfig a b` has the
value `a` on the horizontal links that end in the column `0`, `b` on the vertical links that end in
the row `0`, and `1` elsewhere.

For an arbitrary function `f` of two group elements let `orbitWave L f` be the function with the
value `f (winding x)` on the configurations `x` that are flat at all plaquettes except possibly
`(-1, -1)`, and `0` on all others. This set contains configurations with every pair of windings. The
function `orbitWave L f` is in the ground space of the quantum double, that is, it is gauge
invariant and vanishes off the flat configurations, if and only if `f` vanishes on noncommuting
pairs and is invariant under simultaneous conjugation (`TreeRegisters.IsLogical f`). Every ground
function is of this form.

## Main definitions

* `LGT.QuantumDouble.orbitWave`.

## Main results

* `LGT.QuantumDouble.orbitWave_ground`: when the function is in the ground space.
* `LGT.QuantumDouble.orbitWave_complete`: every ground function is of this form.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

variable {x : (ZMod L × ZMod L) × Bool → G} {f : G × G → ℂ}

open scoped Classical in
/-- The function with the value `f (winding x)` on the configurations that are flat at all
plaquettes except possibly `(-1, -1)`, and `0` on all others. -/
def orbitWave (L : ℕ) [NeZero L] (f : G × G → ℂ) (x : ((ZMod L × ZMod L) × Bool) → G) :=
  if FlatAway (-1, -1) x then f (winding x) else 0

/-- On a configuration that is flat at all plaquettes except possibly `(-1, -1)` the value is
`f (winding x)`. -/
theorem orbitWave_apply (h : FlatAway (-1, -1) x) :
    orbitWave L f x = f (winding x) :=
  ite_eq_left h

/-- The function `orbitWave L f` vanishes on the configurations that are not flat at some plaquette
other than `(-1, -1)`. -/
theorem orbitWave_support (h : orbitWave L f x ≠ 0) : FlatAway (-1, -1) x :=
  Classical.byContradiction fun hn ↦ h (ite_eq_right hn)

/-- The value of `orbitWave L f` at `windingConfig i.1 i.2` is `f i`. -/
@[simp] theorem orbitWave_seams (i : G × G) :
    orbitWave L f (windingConfig i.1 i.2) = f i := by
  rw [orbitWave_apply (winding_puncture i), winding_windingConfig]

/-- The function `orbitWave L f` is a ground function if and only if `f` vanishes on
noncommuting pairs and is invariant under simultaneous conjugation. -/
theorem orbitWave_ground :
    IsGround (orbitWave L f) ↔ IsLogical f := by
  constructor
  · intro h
    simpa only [orbitWave_seams] using h.logical
  intro hf
  refine ⟨fun x hx ↦ ?_, fun k x ↦ ?_⟩
  · have hp := orbitWave_support hx
    rw [orbitWave_apply hp] at hx
    rw [← isFlat_gaugeAct_iff _ (treeGauge x), hp.tree]
    exact isFlat_windingConfig (hf.support _ hx)
  by_cases hp : FlatAway (-1, -1) x
  · rw [orbitWave_apply (hp.gauge k), orbitWave_apply hp, winding_gaugeAct, hf.conjugate]
  have hn : ¬ FlatAway (-1, -1) (gaugeAct (Λ := squareTorus L) k x) := by
    intro ht
    have hh := ht.gauge k⁻¹
    rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one] at hh
    exact hp hh
  rw [orbitWave, ite_eq_right hn, orbitWave, ite_eq_right hp]

/-- Every ground function `v` is `orbitWave L f` for the function
`f (a, b) = v (windingConfig a b)`. -/
theorem orbitWave_complete {v : (ℰ → G) → ℂ} (hv : IsGround v) :
    v = orbitWave L (fun i : G × G ↦ v (windingConfig i.1 i.2)) := by
  funext x
  by_cases h : FlatAway (-1, -1) x
  · rw [orbitWave_apply h, ← h.tree, hv.gauge]
  have hh : v x = 0 := not_ne_iff.1 fun hn ↦ h (fun y _ ↦ hv.flat x hn y)
  rw [orbitWave, ite_eq_right h, hh]

end LGT.QuantumDouble

end
