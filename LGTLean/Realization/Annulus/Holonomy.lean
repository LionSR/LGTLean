/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.RegionalPaths
import LGTLean.Realization.HaarHolonomy
import LGTLean.Realization.GroupElementGauge
import LGTLean.Gauge.PathNodup

/-!
# Holonomy along a regional route

Choose the route once, independently of the field. If no such route
exists the value is the identity. This makes the operator defined on
the full Hilbert space.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

open scoped Classical in
/-- Parallel transport along a fixed choice of path in `S`. -/
def transport (Λ : Lattice V E) (S : Finset E) (a b : V) (x : E → G) : G :=
  if h : Λ.Linked S a b then h.choose.holonomy x else 1

theorem transport_congr (h : ∀ e ∈ S, x e = y e) :
    transport Λ S a b x = transport Λ S a b y := by
  unfold transport
  split
  · rename_i hS
    apply Lattice.Path.holonomy_congr
    intro e he
    apply h e
    apply hS.choose_spec
    rwa [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
  rfl

theorem transport_eq (hs : Λ.Linked S a b) (hx : Λ.PotentialOn S x k) :
    transport Λ S a b x = k a * (k b)⁻¹ := by
  have he : transport Λ S a b x =
      transport Λ S a b (gaugeAct (Λ := Λ) k (1 : E → G)) :=
    transport_congr fun e h ↦ by rw [hx e h, gaugeAct, Pi.one_apply, mul_one]
  rw [he, transport, dite_eq_left hs, holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one]

theorem transport_gauge (hs : Λ.Linked S a b) (x : E → G) (k : V → G) :
    transport Λ S a b (gaugeAct (Λ := Λ) k x) =
      k a * transport Λ S a b x * (k b)⁻¹ := by
  rw [transport, transport, dite_eq_left hs, dite_eq_left hs, holonomy_gaugeAct]

end LGT.Annulus

end
