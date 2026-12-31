/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Twist

/-!
# When the boundary action is a gauge transformation

For fields with a potential, transport to the inner endpoints gives
the same group element in the local frame of the potential. Extend
it through the whole interior. It fixes every interior link.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

/-- The interior gauge written in the frame of the potential. -/
def fill (D : Finset V) (o : V) (g : G) (k : V → G) (v : V) : G :=
  if v ∈ D then k v * ((k o)⁻¹ * g * k o) * (k v)⁻¹ else 1

theorem frame_eq (hr : Λ.Linked C o a) (hx : Λ.PotentialOn C x k) :
    frame Λ D C o g x a = fill D o g k a := by
  rw [frame, fill, transport_eq hr hx]
  split <;> group

theorem twist_eq (hp : Λ.Detour D S M N C K o a b) (hx : Λ.PotentialOn S x k) (g : G) :
    twist Λ D C o g x = gaugeAct (Λ := Λ) (fill D o g k) x := by
  have hc : Λ.PotentialOn C x k := hx.mono (fun e he ↦
    hp.interior e (hp.inside _ he).1 (hp.inside _ he).2)
  funext e
  rw [twist]
  by_cases hs : Λ.src e ∈ D
  · by_cases ht : Λ.dst e ∈ D
    · rw [ite_eq_left ⟨hs, ht⟩, gaugeAct, hx _ (hp.interior e hs ht)]
      simp only [fill, ite_eq_left hs, ite_eq_left ht]
      group
    rw [ite_eq_right (fun h ↦ ht h.2), gaugeAct, gaugeAct,
      frame_eq (hp.outward e hs ht).2 hc]
    simp [frame, fill, ht]
  by_cases ht : Λ.dst e ∈ D
  · rw [ite_eq_right (fun h ↦ hs h.1), gaugeAct, gaugeAct, frame_eq (hp.inward e ht hs).2 hc]
    simp [frame, fill, hs]
  simp [gaugeAct, frame, fill, hs, ht]

/-- The transported variable after twisting is left and right
translation of the twist parameter. In particular the map is a
bijection, even in a group with trivial abelianization. -/
theorem twist_transport (hp : Λ.Detour D S M N C K o a b) (hx : Λ.PotentialOn S x k) (g : G) :
    transport Λ M a b (twist Λ D C o g x) =
      k a * (k o)⁻¹ * g * (k o * (k b)⁻¹) := by
  rw [twist_eq hp hx, transport_gauge hp.route, transport_eq hp.route (hx.mono hp.first)]
  simp only [fill, ite_eq_left hp.inner, ite_eq_right hp.outer]
  group

end LGT.Annulus

end
