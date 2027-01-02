/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.TorusFlux

/-!
# Flat configurations supported on a set of links, for a commutative group

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice `LGT.squareDual L` has the plaquettes as vertices and the same
links, where a link joins the two plaquettes on its sides.

Let `A` be a nontrivial finite commutative group and `D` a set of links. Suppose that the constant
configuration `1` is the only flat configuration with values in `A` that equals `1` outside `D`.
Then `D` contains no cycle of the dual lattice.

Proof. Let `S ⊆ D` be nonempty. The holonomies around the plaquettes determine a configuration that
is `1` outside `S`, because the quotient of two such configurations with the same holonomies is
flat. The holonomies are `1` except at the plaquettes with a side in `S`, and their product over all
plaquettes is `1`. So `|A| ^ |S|` is at most `|A| ^ (n - 1)`, where `n` is the number of these
plaquettes, and `|S| < n`. This inequality for all nonempty `S ⊆ D` characterizes forests.

## Main results

* `LGT.QuantumDouble.flux_outside`: the holonomy around a plaquette without a side in `D`.
* `LGT.QuantumDouble.dual_forest_of_no_flat`: the theorem.
-/

open Finset LGT.GroupElement LGT.SquareDual LGT.AbelianDuality

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {A : Type*} [CommGroup A] {D : Finset ((ZMod L × ZMod L) × Bool)}

omit [NeZero L] in
/-- If `x` equals `1` outside `D` and the plaquette `v` has no side in `D`, then the holonomy of `x`
around `v` is `1`. -/
theorem flux_outside {v : 𝒱} (hv : v ∉ (squareDual L).endpoints D)
    (x : ℰ → A) (hx : ∀ e ∉ D, x e = 1) : flux (torusPlaquettes L L) x v = 1 := by
  have h (s d : Bool) : x (side v s d) = 1 := by
    refine hx _ fun he ↦ hv ?_
    simpa only [face_side] using face_mem he s
  have h1 : flux (torusPlaquettes L L) x v =
      x (side v false false) * x (side v true true) * (x (side v true false))⁻¹ *
        (x (side v false true))⁻¹ := flux_torus ..
  rw [h1, h, h, h, h]
  simp

/-- Let `A` be a nontrivial finite commutative group. If the constant configuration `1` is the
only flat configuration with values in `A` that equals `1` outside `D`, then `D` is a forest
of the dual lattice. -/
theorem dual_forest_of_no_flat [Finite A] [Nontrivial A]
    (h : ∀ x : ℰ → A, IsFlat (squareTorusPlaquettes L) x → (∀ e ∉ D, x e = 1) → x = 1) :
    (squareDual L).ForestOn D := by
  rw [Lattice.forestOn_iff_card]
  intro S hs hn
  let i := fun z : S → A ↦ fun e ↦ if he : e ∈ S then z ⟨e, he⟩ else 1
  let f := flux (torusPlaquettes L L) (G := A)
  have hi : Function.Injective i := by
    intro a b he
    funext e
    simpa [i, e.property] using congrFun he e.val
  refine Lattice.card_lt_of_prod_one (A := A) (f := f ∘ i) (Lattice.endpoints_nonempty hn)
    ?_ ?_ (fun z ↦ prod_flux_torus (i z))
  · intro a b hab
    change f (i a) = f (i b) at hab
    apply hi
    refine div_eq_one.1 (h _ ?_ ?_)
    · have h1 : f (i a / i b) = 1 := by rw [map_div, hab, div_self']
      exact fun v ↦ congrFun h1 v
    intro e he
    simp [i, mt (@hs e) he]
  intro z v hv
  exact flux_outside hv (i z) (by intro e he; simp [i, he])

end LGT.QuantumDouble

end
