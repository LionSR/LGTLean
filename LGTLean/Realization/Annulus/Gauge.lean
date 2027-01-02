/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Twist

/-!
# The boundary twist of a flat configuration is a gauge transformation

Let `D` be a region of vertices of a lattice, `o` a vertex, and `x ↦ twist Λ D C o g x` the twist
by the group element `g`. It multiplies the links between `D` and its complement by conjugates of
`g`, transported from `o` along the links of `C`, and leaves all links inside `D` unchanged. Let
`S` be a set of links that contains the links inside `D`, and let `x` be a pure gauge on `S`:
`x e = k(src e) k(dst e)⁻¹`. Then the twist is the gauge transformation by

    v ↦ k v (k o)⁻¹ g (k o) (k v)⁻¹  for v ∈ D,    v ↦ 1  for v ∉ D,

which fixes the links inside `D`. For a path in `S` from `a ∈ D` to `b ∉ D`, the transport of the
twisted configuration is

    k a (k o)⁻¹ · g · k o (k b)⁻¹,

so it runs through the group exactly once as `g` does. The structure `Λ.Detour D S M N C K o a b`
contains the hypotheses: `a ∈ D` and `b ∉ D` are joined by a path in `M ⊆ S` and by one in `N ⊆ S`,
`S` contains the links inside `D`, and the links of `C` lie inside `D` and join `o` to every vertex
of `D` at the end of a link leaving `D`. The set `K` contains `C` and the links between `D` and its
complement.

## Main definitions

* `LGT.Annulus.fill`: the gauge transformation above.

## Main results

* `LGT.Annulus.twist_eq`, `LGT.Annulus.twist_transport`.
-/

open Finset Matrix ManyBody LGT.GroupElement

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

/-- The gauge transformation `k v (k o)⁻¹ g (k o) (k v)⁻¹` for `v ∈ D`, and `1` outside `D`. -/
def fill (D : Finset V) (o : V) (g : G) (k : V → G) (v : V) : G :=
  if v ∈ D then k v * ((k o)⁻¹ * g * k o) * (k v)⁻¹ else 1

/-- If `x` is the pure gauge of `k` on `C` and `o` is joined to `a` in `C`, the element
`frame Λ D C o g x a` defining the twist is the value of `fill D o g k` at `a`. -/
theorem frame_eq (hr : Λ.Linked C o a) (hx : Λ.PotentialOn C x k) :
    frame Λ D C o g x a = fill D o g k a := by
  rw [frame, fill, transport_eq hr hx]
  split <;> group

/-- Let `Λ.Detour D S M N C K o a b` hold, so that `S` contains the links inside `D`. If `x` is
the pure gauge of `k` on `S`, the twist of `x` by `g` is its gauge transform by `fill D o g k`. -/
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

/-- Let `Λ.Detour D S M N C K o a b` hold, and let `x` be the pure gauge of `k` on `S`. The
transport of the twist of `x` by `g`, along a path in `M ⊆ S` from `a ∈ D` to `b ∉ D`, is
`k a (k o)⁻¹ g (k o) (k b)⁻¹`. As a function of `g` this is a bijection of the group. -/
theorem twist_transport (hp : Λ.Detour D S M N C K o a b) (hx : Λ.PotentialOn S x k) (g : G) :
    transport Λ M a b (twist Λ D C o g x) =
      k a * (k o)⁻¹ * g * (k o * (k b)⁻¹) := by
  rw [twist_eq hp hx, transport_gauge hp.route, transport_eq hp.route (hx.mono hp.first)]
  simp only [fill, ite_eq_left hp.inner, ite_eq_right hp.outer]
  group

end LGT.Annulus

end
