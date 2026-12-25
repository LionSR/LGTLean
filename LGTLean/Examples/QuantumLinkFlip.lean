/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Net.PartialFlip

/-!
# The plaquette flips of the `U(1)` quantum link model

In the `U(1)` quantum link model with spin `1 / 2` the links have two states, and the operator of a
plaquette, `f = σ⁺σ⁺σ⁻σ⁻ + h.c.`, reverses the links of a plaquette around which the electric field
circulates and annihilates the other configurations (arXiv:1911.00003, lines 574–579). Here the
plaquette is any integer flow `c` with values in `{0, 1, -1}` on any finite lattice
(`LGT.QuantumLink.ringFlip`). The Hamiltonian is `H = Σ_p (-f_p + λ f_p²)`, equation
`eq:hamiltonian` of the source.

The operator is defined by its action on configurations; its expression by the matrices `σ^±` is not
proved here.

At `λ = 1` the source (line 581) calls the ground state an equal weight superposition of closed
loops. By `ManyBody.PartialFlip.finrank_ker_hamiltonian_one` there is one such state for every
class of configurations connected by flips. The flips preserve the static charges
(`LGT.QuantumLink.divergence_flux_flip`), so there are at least as many ground states as
distributions of static charges (`LGT.QuantumLink.card_charges_le_finrank`).
-/

namespace LGT

namespace QuantumLink

open ManyBody

variable {V E : Type*}

/-- The electric flux of a link in units above its lower value: `0` or `1`. -/
def flux (x : E → Bool) (e : E) : ℤ :=
  if x e then 1 else 0

/-- **The flip of a flow** `c`, such as the boundary of a plaquette: the links with `c e ≠ 0` are
reversed. This is possible if they all point along `c` or all against it. -/
def ringFlip [DecidableEq E] (c : E → ℤ) (hc : ∀ e, c e = 0 ∨ c e = 1 ∨ c e = -1) :
    PartialFlip (E → Bool) where
  flip x e := if c e = 0 then x e else !x e
  Flippable x := (∀ e, c e ≠ 0 → (x e ↔ c e = 1)) ∨ ∀ e, c e ≠ 0 → (x e ↔ c e = -1)
  flippable_flip := by
    rintro x (h | h) <;> [right; left] <;> intro e he <;>
      · have h1 := h e he
        clear h
        rcases hc e with h2 | h2 | h2 <;> simp_all
  flip_flip _ := funext fun e ↦ by dsimp only; split_ifs <;> simp

variable [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E)

/-- **A flip of a closed flow preserves the static charges.** -/
theorem divergence_flux_flip {c : E → ℤ} (hc : ∀ e, c e = 0 ∨ c e = 1 ∨ c e = -1)
    (hdiv : ∀ v, Λ.divergence c v = 0) {x : E → Bool} (hx : (ringFlip c hc).Flippable x) (v : V) :
    Λ.divergence (flux ((ringFlip c hc).flip x)) v = Λ.divergence (flux x) v := by
  rcases hx with h | h
  · have h1 : flux x = flux ((ringFlip c hc).flip x) + c := funext fun e ↦ by
      have h2 := h e
      clear h
      rcases hc e with h3 | h3 | h3 <;> simp_all [flux, ringFlip]
    rw [h1, Lattice.divergence_add, hdiv, add_zero]
  · have h1 : flux ((ringFlip c hc).flip x) = flux x + c := funext fun e ↦ by
      have h2 := h e
      clear h
      rcases hc e with h3 | h3 | h3 <;> simp_all [flux, ringFlip]
    rw [h1, Lattice.divergence_add, hdiv, add_zero]

/-- **At least one ground state for every distribution of static charges** at `λ = 1`, for any
family of closed flows on any finite lattice and any positive weights. -/
theorem card_charges_le_finrank {P : Type*} [Fintype P] {c : P → E → ℤ}
    (hc : ∀ p e, c p e = 0 ∨ c p e = 1 ∨ c p e = -1) (hdiv : ∀ p v, Λ.divergence (c p) v = 0)
    {w : P → ℝ} (hw : ∀ p, 0 < w p) :
    Nat.card (Set.range fun x : E → Bool ↦ Λ.divergence (flux x)) ≤ Module.finrank ℂ
      (LinearMap.ker (Matrix.mulVecLin
        (PartialFlip.hamiltonian (fun p ↦ ringFlip (c p) (hc p)) w 1))) :=
  PartialFlip.card_range_le_finrank _ hw _ fun _ _ ⟨p, hx, hy⟩ ↦
    funext fun v ↦ hy ▸ (divergence_flux_flip Λ (hc p) (hdiv p) hx v).symm

end QuantumLink

end LGT
