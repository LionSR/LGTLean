/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.TorusFlux

/-!
# The identity fibre detects dual cycles

If no nontrivial flat field is supported on a given set, the fluxes
of fields on any subset determine all the link values there. Their
product is one. Thus there are strictly more adjacent plaquettes than
links, even after passing to any nonempty subset.
-/

open Finset LGT.GroupElement LGT.SquareDual LGT.AbelianDuality

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {A : Type*} [CommGroup A] {D : Finset ((ZMod L × ZMod L) × Bool)}

omit [NeZero L] in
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
