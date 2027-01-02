/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Holonomy

/-!
# A boundary action for arbitrary groups

A gauge at the anchor is transported to inner endpoints. Update only
links meeting the exterior, leaving the interior and hence every
control unchanged. This is a genuine action on *all* configurations,
even those whose plaquettes carry flux.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

/-- The field of gauges obtained by transport from the anchor. -/
def frame (Λ : Lattice V E) (D : Finset V) (C : Finset E) (o : V) (g : G)
    (x : E → G) (v : V) : G :=
  if v ∈ D then (transport Λ C o v x)⁻¹ * g * transport Λ C o v x else 1

/-- The controls must lie in the interior so that they are not modified. -/
def twist (Λ : Lattice V E) (D : Finset V) (C : Finset E) (o : V) (g : G)
    (x : E → G) (e : E) : G :=
  if Λ.src e ∈ D ∧ Λ.dst e ∈ D then x e
  else gaugeAct (Λ := Λ) (frame Λ D C o g x) x e

theorem frame_congr (hg : ∀ e ∈ C, x e = y e) :
    frame Λ D C o g x = frame Λ D C o g y := by
  funext v
  simp only [frame, transport_congr hg]

theorem frame_mul (g h : G) (x : E → G) :
    frame Λ D C o (g * h) x = frame Λ D C o g x * frame Λ D C o h x := by
  funext v
  rw [Pi.mul_apply, frame, frame, frame]
  split <;> group

theorem twist_one (x : E → G) : twist Λ D C o 1 x = x := by
  funext e
  simp [twist, gaugeAct, frame]

theorem twist_control (hc : Λ.Collar D C K o) (g : G) (x : E → G) :
    ∀ e ∈ C, twist Λ D C o g x e = x e := by
  intro e he
  rw [twist, ite_eq_left (hc.inside e he)]

theorem twist_mul (hc : Λ.Collar D C K o) (g h : G) (x : E → G) :
    twist Λ D C o (g * h) x = twist Λ D C o g (twist Λ D C o h x) := by
  funext e
  rw [twist, twist, frame_congr (g := g) (D := D) (Λ := Λ) (o := o) (twist_control hc h x),
    frame_mul, ← gaugeAct_gaugeAct]
  split <;> rename_i he <;> simp [gaugeAct, twist, he]

/-- The boundary action as a permutation representation. -/
def action (G : Type*) [Group G] (hc : Λ.Collar D C K o) :
    G →* Equiv.Perm (E → G) where
  toFun g :=
    { toFun := twist Λ D C o g
      invFun := twist Λ D C o g⁻¹
      left_inv := fun x ↦ by rw [← twist_mul hc, inv_mul_cancel, twist_one]
      right_inv := fun x ↦ by rw [← twist_mul hc, mul_inv_cancel, twist_one] }
  map_one' := Equiv.ext fun x ↦ twist_one x
  map_mul' g h := Equiv.ext fun x ↦ twist_mul hc g h x

theorem action_apply (hc : Λ.Collar D C K o) (g : G) (x : E → G) :
    action G hc g x = twist Λ D C o g x := rfl

end LGT.Annulus

end
