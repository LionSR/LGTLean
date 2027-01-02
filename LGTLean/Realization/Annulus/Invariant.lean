/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Gauge
import LGTLean.Realization.Annulus.Boundary

/-!
# Flat gauge-invariant states satisfy the path identities

Let `G` be a finite group and `u` a function on the configurations `E → G` on the links of a
lattice. Let `D` be a region of vertices and `S` a set of links. `LocalWave Λ D S u` says

* every configuration `x` with `u x ≠ 0` is a pure gauge on `S`, `x e = k(src e) k(dst e)⁻¹`;
* `u` is invariant under the gauge transformations that are trivial outside `D`.

Let two paths in `S`, with link sets `M` and `N`, lead from `a ∈ D` to `b ∉ D`, as specified with
the other link sets by `Λ.Detour D S M N C K o a b`. Write `Q` for the projection onto the states
invariant under the twists of the links between `D` and its complement (`detector`) and `U_M`,
`U_N` for the multiplication by `f` of the transport along the two paths (`stringOp`). Then

    Q u = u,    U_N u = U_M u,    Q U_M u = 0 if ∑ g, f g = 0.

On the support of `u` a twist is a gauge transformation trivial outside `D`, which gives the first
identity. The transport is `k a (k b)⁻¹` along both paths, which gives the second. The twist by
`g` makes the transport run through the group, so averaging over `g` gives the mean of `f`.

Nothing is assumed about the configurations off `S` or about the norm of `u`.

## Main definitions

* `LGT.Annulus.LocalWave`.

## Main results

* `LGT.Annulus.LocalWave.accepts`, `LGT.Annulus.LocalWave.routes`,
  `LGT.Annulus.LocalWave.rejects`: the three identities.
-/

open Finset Matrix ManyBody LGT.GroupElement ManyBody.ThreeRegions

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

variable [Fintype E] [Fintype G] [DecidableEq G] {f : G → ℂ}

local notation "𝕏" => (fun _ : E ↦ G)
local notation "𝕐" => (E → G)
local notation "ℋ" => EuclideanSpace ℂ (E → G)

variable {u : (E → G) → ℂ}

/-- The function `u` vanishes except at configurations that are pure gauge on `S`, and is
invariant under the gauge transformations that are trivial outside `D`. -/
structure LocalWave (Λ : Lattice V E) (D : Finset V) (S : Finset E) (u : (E → G) → ℂ) :
    Prop where
  /-- A configuration with nonzero amplitude is a pure gauge on `S`. -/
  potential : ∀ x, u x ≠ 0 → ∃ k, Λ.PotentialOn S x k
  /-- `u` is invariant under gauge transformations equal to `1` outside `D`. -/
  invariant : ∀ k : V → G, (∀ v ∉ D, k v = 1) →
    ∀ x, u (gaugeAct (Λ := Λ) k x) = u x

omit [Fintype E] [Fintype G] [DecidableEq G] in
/-- Under `LocalWave Λ D S u` and `Λ.Detour D S M N C K o a b`, the function `u` is invariant
under the twists of the links between `D` and its complement. -/
theorem LocalWave.invariant_twist (hu : LocalWave Λ D S u)
    (hp : Λ.Detour D S M N C K o a b) (g : G) (x : E → G) :
    u (twist Λ D C o g x) = u x := by
  have h (g : G) (x : E → G) (hx : u x ≠ 0) : u (twist Λ D C o g x) = u x := by
    obtain ⟨k, hk⟩ := hu.potential x hx
    rw [twist_eq hp hk]
    exact hu.invariant _ (fun v hv ↦ by simp [fill, hv]) x
  by_cases hx : u x = 0
  · by_cases hz : u (twist Λ D C o g x) = 0
    · exact hz.trans hx.symm
    have he := h g⁻¹ _ hz
    rw [← twist_mul hp.toCollar, inv_mul_cancel, twist_one] at he
    exact he.symm
  exact h g x hx

variable {z : EuclideanSpace ℂ (E → G)}

/-- Under `LocalWave Λ D S z` and `Λ.Detour D S M N C K o a b`, the projection onto the
twist-invariant states fixes `z`. -/
theorem LocalWave.accepts (hu : LocalWave Λ D S z.ofLp)
    (hp : Λ.Detour D S M N C K o a b) :
    toEuclideanLin (detector G hp.toCollar) z = z := by
  ext x
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [detector, orbitPin_apply]
  simp only [action_apply, hu.invariant_twist hp, Finset.sum_const,
    card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hg]

omit [DecidableEq V] in
/-- Under `LocalWave Λ D S z` and `Λ.Detour D S M N C K o a b`, the string operators along the two
paths, with the same function `f`, agree on `z`. -/
theorem LocalWave.routes (hu : LocalWave Λ D S z.ofLp)
    (hp : Λ.Detour D S M N C K o a b) (f : G → ℂ) :
    toEuclideanLin (stringOp Λ N a b f) z = toEuclideanLin (stringOp Λ M a b f) z := by
  ext x
  rw [stringOp_apply, stringOp_apply]
  by_cases hx : z x = 0
  · rw [hx, mul_zero, mul_zero]
  obtain ⟨k, hk⟩ := hu.potential x hx
  rw [transport_eq hp.route (hk.mono hp.first),
    transport_eq hp.alternative (hk.mono hp.second)]

/-- Under `LocalWave Λ D S z` and `Λ.Detour D S M N C K o a b`, if `∑ g, f g = 0`, the projection
onto the twist-invariant states annihilates the image of `z` under the string operator along the
first path. -/
theorem LocalWave.rejects (hu : LocalWave Λ D S z.ofLp)
    (hp : Λ.Detour D S M N C K o a b) (hf : ∑ g, f g = 0) :
    toEuclideanLin (detector G hp.toCollar) (toEuclideanLin (stringOp Λ M a b f) z) = 0 := by
  ext x
  rw [detector, orbitPin_apply]
  simp only [action_apply, stringOp_apply, hu.invariant_twist hp, ← Finset.sum_mul,
    PiLp.zero_apply]
  by_cases hx : z x = 0
  · rw [hx, mul_zero, mul_zero]
  obtain ⟨k, hk⟩ := hu.potential x hx
  let σ := (Equiv.mulLeft (k a * (k o)⁻¹)).trans (Equiv.mulRight (k o * (k b)⁻¹))
  simp only [twist_transport hp hk]
  have he : ∑ g, f (k a * (k o)⁻¹ * g * (k o * (k b)⁻¹)) = 0 :=
    (Equiv.sum_comp σ f).trans hf
  rw [he, zero_mul, mul_zero]

end LGT.Annulus

end
