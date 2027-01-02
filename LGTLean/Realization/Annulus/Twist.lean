/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Holonomy

/-!
# An action of the gauge group at one vertex on the boundary links of a region

Let `Λ` be a lattice with vertices `V` and links `E`, `D ⊆ V` a region, `o` a vertex, and `G` a
group. Let `C` be a set of links with both ends in `D` joining `o` to every vertex of `D` that is
an end of a link leaving `D`; these data, with a set `K` containing `C` and all links between `D`
and its complement, form a `Λ.Collar D C K o`. For `g : G` and a configuration `x : E → G` let

    k(v) = T⁻¹ g T,  T = transport of x from o to v along C,    for v ∈ D,

and `k(v) = 1` outside `D`. The twist by `g` applies the gauge transformation `k` to the links
with an end outside `D` and leaves the links inside `D` unchanged. So it modifies the links
between `D` and its complement only.

As the transports are computed from unchanged links, the twists by `g` and by `h` compose to that
by `g h`. This gives an action of `G` by permutations of all configurations, without a condition
on their fluxes, for any group.

## Main definitions

* `LGT.Annulus.frame`: the field `k` of group elements.
* `LGT.Annulus.twist`: the twisted configuration.
* `LGT.Annulus.action`: the action of `G` by permutations.

## Main results

* `LGT.Annulus.twist_mul`: the twists compose.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

/-- The element `T⁻¹ g T` at a vertex `v` of `D`, where `T` is the transport of `x` from `o` to
`v` along the links of `C`, and `1` at the vertices outside `D`. -/
def frame (Λ : Lattice V E) (D : Finset V) (C : Finset E) (o : V) (g : G)
    (x : E → G) (v : V) : G :=
  if v ∈ D then (transport Λ C o v x)⁻¹ * g * transport Λ C o v x else 1

/-- The configuration equal to `x` on the links with both ends in `D`, and to the gauge transform
of `x` by `frame Λ D C o g x` on the other links. -/
def twist (Λ : Lattice V E) (D : Finset V) (C : Finset E) (o : V) (g : G)
    (x : E → G) (e : E) : G :=
  if Λ.src e ∈ D ∧ Λ.dst e ∈ D then x e
  else gaugeAct (Λ := Λ) (frame Λ D C o g x) x e

/-- The field `frame` depends only on the links of `C`. -/
theorem frame_congr (hg : ∀ e ∈ C, x e = y e) :
    frame Λ D C o g x = frame Λ D C o g y := by
  funext v
  simp only [frame, transport_congr hg]

/-- For a fixed configuration, `frame` is multiplicative in the group element. -/
theorem frame_mul (g h : G) (x : E → G) :
    frame Λ D C o (g * h) x = frame Λ D C o g x * frame Λ D C o h x := by
  funext v
  rw [Pi.mul_apply, frame, frame, frame]
  split <;> group

/-- The twist by the unit element is the identity. -/
theorem twist_one (x : E → G) : twist Λ D C o 1 x = x := by
  funext e
  simp [twist, gaugeAct, frame]

/-- The twist does not change the links of `C`. -/
theorem twist_control (hc : Λ.Collar D C K o) (g : G) (x : E → G) :
    ∀ e ∈ C, twist Λ D C o g x e = x e := by
  intro e he
  rw [twist, ite_eq_left (hc.inside e he)]

/-- The twist by `g h` is the twist by `h` followed by the twist by `g`. -/
theorem twist_mul (hc : Λ.Collar D C K o) (g h : G) (x : E → G) :
    twist Λ D C o (g * h) x = twist Λ D C o g (twist Λ D C o h x) := by
  funext e
  rw [twist, twist, frame_congr (g := g) (D := D) (Λ := Λ) (o := o) (twist_control hc h x),
    frame_mul, ← gaugeAct_gaugeAct]
  split <;> rename_i he <;> simp [gaugeAct, twist, he]

/-- The action of `G` on the configurations by twists, as a homomorphism to the permutations. -/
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
