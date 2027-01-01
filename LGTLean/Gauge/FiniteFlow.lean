/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The flow of a path on an infinite lattice

A path on a lattice, finite or infinite, follows finitely many links. Its flow
(`LGT.Lattice.Path.flow`) is therefore a finitely supported function on the links
(`LGT.Lattice.Path.finsuppFlow`): an element of the group `E →₀ ℤ` of the fluxes on an infinite
lattice. Paired with the gradient of a function `α` of the vertices it gives the difference of `α`
at the two ends (`LGT.Lattice.Path.sum_finsuppFlow_mul_sub`): the shift of the fluxes along a closed
path is gauge invariant.

## Main definitions

* `LGT.Lattice.Path.finsuppFlow` — the flow of a path as a finitely supported function.

## Main results

* `LGT.Lattice.Path.card_support_finsuppFlow_le` — a path follows at most `length` links.
* `LGT.Lattice.Path.sum_finsuppFlow_mul_sub` — the pairing with a gradient.
-/

noncomputable section

namespace LGT

namespace Lattice

namespace Path

variable {V E : Type*} {Λ : Lattice V E}

/-- **The flow of a path as a finitely supported function** of the links; see
`LGT.Lattice.Path.coe_finsuppFlow`. -/
def finsuppFlow : ∀ {x y : V}, Λ.Path x y → E →₀ ℤ
  | _, _, nil _ => 0
  | _, _, forward e p => Finsupp.single e 1 + p.finsuppFlow
  | _, _, backward e p => -Finsupp.single e 1 + p.finsuppFlow

theorem coe_finsuppFlow [DecidableEq E] : ∀ {x y : V} (p : Λ.Path x y), ⇑p.finsuppFlow = p.flow
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [finsuppFlow, flow, Finsupp.coe_add, Finsupp.single_eq_pi_single, coe_finsuppFlow p]
  | _, _, .backward e p => by
    rw [finsuppFlow, flow, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.single_eq_pi_single,
      coe_finsuppFlow p]

/-- A path follows at most as many links as its length. -/
theorem card_support_finsuppFlow_le {x y : V} (p : Λ.Path x y) :
    p.finsuppFlow.support.card ≤ p.length := by
  classical
  refine (Finset.card_le_card fun e he ↦ ?_).trans (card_links_le_length p)
  by_contra h
  rw [Finsupp.mem_support_iff, coe_finsuppFlow] at he
  exact he (flow_eq_zero_of_notMem_links p h)

/-- **The flow of a path paired with a gradient**: `Σ_e flow_e (α(src e) - α(dst e)) = α(x) - α(y)`
for a path from `x` to `y`, and zero for a closed path. -/
theorem sum_finsuppFlow_mul_sub {R : Type*} [Ring R] (α : V → R) :
    ∀ {x y : V} (p : Λ.Path x y),
      (p.finsuppFlow.sum fun e z ↦ (z : R) * (α (Λ.src e) - α (Λ.dst e))) = α x - α y
  | _, _, .nil _ => by simp [finsuppFlow]
  | _, _, .forward e p => by
    rw [finsuppFlow, Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
      sum_finsuppFlow_mul_sub α p, Finsupp.sum_single_index (by simp)]
    simp
  | _, _, .backward e p => by
    rw [finsuppFlow, ← Finsupp.single_neg, Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
      sum_finsuppFlow_mul_sub α p, Finsupp.sum_single_index (by simp)]
    simp

end Path

end Lattice

end LGT
