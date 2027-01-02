/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# The ground states of a quantum double as functions of the two windings

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. A configuration `x : links → G` is changed by a gauge transformation
`k : vertices → G` to `k (src e) * x e * (k (dst e))⁻¹` (`LGT.GroupElement.gaugeAct`). It is flat if
its product around every plaquette is `1` (`LGT.GroupElement.IsFlat`).

The configuration `windingConfig a b` has the value `a` on the horizontal links that end in the
column `0`, `b` on the vertical links that end in the row `0`, and `1` elsewhere; the windings
`winding x` are the products along the row `y = 0` and the column `x = 0`.

If `v` is a function of the configurations that is gauge invariant and vanishes off the flat ones
(`IsGround v`), then `f (a, b) = v (windingConfig a b)` vanishes unless `a` and `b` commute, and
`f (h a h⁻¹, h b h⁻¹) = f (a, b)` for all `h`. This file shows that conversely every function `f`
with these two properties (`IsLogical f`) arises in this way, from `v x = f (winding x)` on flat
configurations `x`.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.IsLogical`, `LGT.QuantumDouble.TreeRegisters.IsGround`.

## Main results

* `LGT.QuantumDouble.TreeRegisters.IsGround.logical`: the function of the windings of a ground
  state.
* `LGT.QuantumDouble.TreeRegisters.IsLogical.exists_ground`: the ground state with a given function
  of the windings.
-/

open Finset LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {G : Type*} [Group G]

/-- A function of two group elements that vanishes on pairs that do not commute and is invariant
under simultaneous conjugation. For a commutative group every function has these properties. -/
structure IsLogical (f : G × G → ℂ) : Prop where
  /-- The function vanishes on pairs that do not commute. -/
  support : ∀ i, f i ≠ 0 → Commute i.1 i.2
  /-- The function is invariant under simultaneous conjugation. -/
  conjugate : ∀ (h : G) i, f (h * i.1 * h⁻¹, h * i.2 * h⁻¹) = f i

/-- For a commutative group every function of two group elements satisfies `IsLogical`. -/
theorem isLogical_of_comm {A : Type*} [CommGroup A] (f : A × A → ℂ) : IsLogical f :=
  ⟨fun _ _ ↦ mul_comm _ _, fun h i ↦ by simp⟩

/-- The functions of the link configurations of the torus that are gauge invariant and vanish
off the flat configurations. -/
abbrev IsGround (v : (ℰ → G) → ℂ) := GroundWave (squareTorusPlaquettes L) v

/-- For a ground function `v` the function `(a, b) ↦ v (windingConfig a b)` vanishes on pairs
that do not commute and is invariant under simultaneous conjugation. -/
theorem IsGround.logical {v : (ℰ → G) → ℂ} (h : IsGround v) :
    IsLogical (fun i : G × G ↦ v (windingConfig i.1 i.2)) := by
  refine ⟨fun i hi ↦ ?_, fun k i ↦ ?_⟩
  · simpa only [winding_windingConfig] using commute_winding (h.flat _ hi)
  · rw [← gaugeAct_const_windingConfig, h.gauge]

variable (L) in
/-- Every function `f` that vanishes on noncommuting pairs and is invariant under simultaneous
conjugation is `(a, b) ↦ u (windingConfig a b)` for some ground function `u`. -/
theorem IsLogical.exists_ground {f : G × G → ℂ} (hf : IsLogical f) :
    ∃ u : (ℰ → G) → ℂ, IsGround u ∧ ∀ i : G × G, u (windingConfig i.1 i.2) = f i := by
  classical
  refine ⟨fun x ↦ if IsFlat (squareTorusPlaquettes L) x then f (winding x) else 0,
    ⟨fun x hx ↦ ?_, fun k x ↦ ?_⟩, fun i ↦ ?_⟩
  · exact Classical.byContradiction fun h ↦ hx (ite_eq_right h)
  · rw [isFlat_gaugeAct_iff, winding_gaugeAct, hf.conjugate]
  simp only [winding_windingConfig, Prod.mk.eta]
  by_cases h : f i = 0
  · simp [h]
  exact ite_eq_left (isFlat_windingConfig (hf.support _ h))

end LGT.QuantumDouble.TreeRegisters

end
