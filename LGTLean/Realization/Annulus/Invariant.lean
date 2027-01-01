/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Gauge
import LGTLean.Realization.Annulus.Boundary

/-!
# Gauge constraints imply the boundary identities

Only the gauges inside the collar and flatness in the patch enter.
The wave need not be normalized or have any properties elsewhere.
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

/-- A local hypothesis on a wave function. The first condition is
used only at configurations of nonzero amplitude. -/
structure LocalWave (Λ : Lattice V E) (D : Finset V) (S : Finset E) (u : (E → G) → ℂ) :
    Prop where
  potential : ∀ x, u x ≠ 0 → ∃ k, Λ.PotentialOn S x k
  invariant : ∀ k : V → G, (∀ v ∉ D, k v = 1) →
    ∀ x, u (gaugeAct (Λ := Λ) k x) = u x

omit [Fintype E] [Fintype G] [DecidableEq G] in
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

theorem LocalWave.accepts (hu : LocalWave Λ D S z.ofLp)
    (hp : Λ.Detour D S M N C K o a b) :
    toEuclideanLin (detector G hp.toCollar) z = z := by
  ext x
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [detector, orbitPin_apply]
  simp only [action_apply, hu.invariant_twist hp, Finset.sum_const,
    card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hg]

omit [DecidableEq V] in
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
