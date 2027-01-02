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
# Parallel transport along a path chosen inside a set of links

Let `Λ` be a lattice, a graph with vertices `V` and oriented links `E`, and `x : E → G` a
configuration with values in a group `G`. The holonomy of a path is the ordered product of the
`x e` along it, with inverses for links traversed backwards. For a set of links `S` and vertices
`a`, `b` joined by a path in `S` (`Λ.Linked S a b`), fix one such path, the same for all
configurations, and let `transport Λ S a b x` be its holonomy. If there is no path, the value is
`1`.

The transport depends on the links of `S` only. Under a gauge transformation `k : V → G`, which
replaces `x e` by `k(src e) x e k(dst e)⁻¹`, it becomes `k a · transport · (k b)⁻¹`. If `x` is a
pure gauge on `S`, `x e = k(src e) k(dst e)⁻¹` for `e ∈ S` (`Λ.PotentialOn S x k`), the transport
is `k a (k b)⁻¹` and does not depend on the path.

## Main definitions

* `LGT.Annulus.transport`.

## Main results

* `LGT.Annulus.transport_congr`, `LGT.Annulus.transport_eq`, `LGT.Annulus.transport_gauge`.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

open scoped Classical in
/-- The holonomy of `x` along a fixed path from `a` to `b` with links in `S`, and `1` if there is
no such path. -/
def transport (Λ : Lattice V E) (S : Finset E) (a b : V) (x : E → G) : G :=
  if h : Λ.Linked S a b then h.choose.holonomy x else 1

/-- The transport depends only on the values of the configuration on the links of `S`. -/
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

/-- If `a` and `b` are joined in `S` and `x e = k(src e) k(dst e)⁻¹` for `e ∈ S`, the transport is
`k a (k b)⁻¹`. -/
theorem transport_eq (hs : Λ.Linked S a b) (hx : Λ.PotentialOn S x k) :
    transport Λ S a b x = k a * (k b)⁻¹ := by
  have he : transport Λ S a b x =
      transport Λ S a b (gaugeAct (Λ := Λ) k (1 : E → G)) :=
    transport_congr fun e h ↦ by rw [hx e h, gaugeAct, Pi.one_apply, mul_one]
  rw [he, transport, dite_eq_left hs, holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one]

/-- If `a` and `b` are joined in `S`, a gauge transformation `k` changes the transport into
`k a · transport · (k b)⁻¹`. -/
theorem transport_gauge (hs : Λ.Linked S a b) (x : E → G) (k : V → G) :
    transport Λ S a b (gaugeAct (Λ := Λ) k x) =
      k a * transport Λ S a b x * (k b)⁻¹ := by
  rw [transport, transport, dite_eq_left hs, dite_eq_left hs, holonomy_gaugeAct]

end LGT.Annulus

end
