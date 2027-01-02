/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Readout
import LGTLean.Models.PureGauge.Double.LogicalPair
import LGTLean.Net.UniformMarginal.BellForm

/-!
# The entanglement of ground states across a common spanning tree

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `D` be a spanning tree of the torus and of its dual lattice, given with the lists of
`LGT.QuantumDouble.Reader`. The bijection `readout` sends a configuration `c` of the links outside
`D` to a configuration `b` on `D` and a pair `i` of group elements. In the coordinates `(a, b, i)`,
with `a` the configuration on `D`, a function `u` of all links is in the ground space if and only if

    u (a, b, i) = f i  if a = b,   and  0  if a ≠ b,

for a function `f` of two group elements that vanishes on noncommuting pairs and is invariant under
simultaneous conjugation (`IsLogical f`). Then `f (g, h) = u (windingConfig g h)`.

So after a permutation of the basis vectors outside `D`, which does not depend on the state, a
ground state is the product of a maximally entangled state between `D` and a copy of `D` with the
state `f` of two further registers. The form on the right is `ManyBody.BellCut.Form`.

## Main results

* `LGT.QuantumDouble.Reader.form`: ground functions have this form.
* `LGT.QuantumDouble.Reader.ground_iff`: the characterization of the ground functions.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.QuantumDouble.TreeRegisters

noncomputable section

namespace LGT.QuantumDouble.Reader

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D

variable [DecidableEq G] (r : Reader D)
  {u v : (((ZMod L × ZMod L) × Bool) → G) → ℂ}

/-- A ground function `u` takes the value `u (windingConfig i.1 i.2)` at the configuration with the
values `a` on `D` and `readout.symm (a, i)` outside `D`, and vanishes at the one with the values `a`
on `D` and `readout.symm (b, i)` outside `D` if `a ≠ b`. -/
theorem form (hu : IsGround u) : BellCut.Form (cutEquiv 𝕏 D) r.readout u
    (fun i : G × G ↦ u (windingConfig i.1 i.2)) := by
  intro a b i
  split_ifs with h
  · subst b
    rw [r.diagonal]
    unfold sew
    exact hu.gauge _ _
  by_contra hn
  exact h ((r.diagonal_iff a b i).1 (fun v _ ↦ hu.flat _ hn v))

/-- The ground functions are the functions of the form `BellCut.Form` with respect to `readout`,
with a function `f` of two group elements that vanishes on noncommuting pairs and is
invariant under simultaneous conjugation. -/
theorem ground_iff :
    IsGround u ↔ ∃ f : G × G → ℂ, IsLogical f ∧ BellCut.Form (cutEquiv 𝕏 D) r.readout u f := by
  constructor
  · exact fun hu ↦ ⟨_, hu.logical, r.form hu⟩
  rintro ⟨f, hf, hu⟩
  obtain ⟨w, hw, he⟩ := hf.exists_ground L
  have hx := r.form hw
  rw [show (fun i : G × G ↦ w (windingConfig i.1 i.2)) = f from funext he] at hx
  exact hu.unique hx ▸ hw

end LGT.QuantumDouble.Reader

end
