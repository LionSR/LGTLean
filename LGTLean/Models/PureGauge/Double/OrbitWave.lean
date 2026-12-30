/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Puncture
import LGTLean.Models.PureGauge.Double.LogicalPair

/-!
# The orbit wave function on a punctured torus

Keep both windings free. Filling the last plaquette restricts
their support to commuting pairs and imposing the last gauge
condition requires invariance under simultaneous conjugation.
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
/-- The wave obtained by uniformly superposing the rooted gauges. -/
def orbitWave (L : ℕ) [NeZero L] (f : G × G → ℂ) (x : ((ZMod L × ZMod L) × Bool) → G) :=
  if FlatAway (-1, -1) x then f (winding x) else 0

theorem orbitWave_apply (h : FlatAway (-1, -1) x) :
    orbitWave L f x = f (winding x) :=
  ite_eq_left h

theorem orbitWave_support (h : orbitWave L f x ≠ 0) : FlatAway (-1, -1) x :=
  Classical.byContradiction fun hn ↦ h (ite_eq_right hn)

@[simp] theorem orbitWave_seams (i : G × G) :
    orbitWave L f (windingConfig i.1 i.2) = f i := by
  rw [orbitWave_apply (winding_puncture i), winding_windingConfig]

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

theorem orbitWave_complete {v : (ℰ → G) → ℂ} (hv : IsGround v) :
    v = orbitWave L (fun i : G × G ↦ v (windingConfig i.1 i.2)) := by
  funext x
  by_cases h : FlatAway (-1, -1) x
  · rw [orbitWave_apply h, ← h.tree, hv.gauge]
  have hh : v x = 0 := not_ne_iff.1 fun hn ↦ h (fun y _ ↦ hv.flat x hn y)
  rw [orbitWave, ite_eq_right h, hh]

end LGT.QuantumDouble

end
