/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Movement

/-!
# Comparing a terminal jump to the half steps

There is no need to store an ordering of the steps. At each step we
charge its first vertex to the active copy. That vertex cannot be used
again in that copy. The estimate below retains both the pre-move and
the post-move weights by taking their minimum before summing.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V}

/-- The available switches for a family of terminal weights. -/
def IsSwitchable (src dst : E → V) (P : Finset V) (w : Finset E → 𝕊 → ℝ) : Prop :=
  ∀ ⦃D a⦄, CanSwitch src dst D a → Supported P a → ∀ u, w D (u + a) = w D u

variable (P : Finset V) (w : Finset E → (V → ZMod 2) → ℝ) (h : (V → ZMod 2) → ℝ)
  (f : (V → ZMod 2) → X)

/-- At the current step the first two states are u and u+xp.
After updating just the first one they are u+xp and u+xy. -/
def charge (D F : Finset E) (x p y : V) : ℝ :=
  ∑ u, min (w D u) (w D (u + pairCharge x y)) * w F (u + pairCharge x p) *
    cost f (better h u (u + pairCharge x p)) (better h (u + pairCharge x p) (u + pairCharge x y))

def fromVertex (D F : Finset E) (x : V) : ℝ :=
  ∑ p ∈ P, ∑ y ∈ P, charge w h f D F x p y

/-- Cost from the current better state to the final terminal state,
summed over the first state u. The masks a,b are the remaining moves
in the two copies. -/
def remaining (D F : Finset E) (a b : 𝕊) : ℝ :=
  ∑ u, w D u * w F (u + (a + b)) * cost f (better h u (u + (a + b))) (u + a)

variable {P w h f} {D F : Finset E}

theorem charge_nonneg (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (x p y : V) :
    0 ≤ charge w h f D F x p y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (le_min (hw _ _) (hw _ _)) (hw _ _))
    (cost_nonneg _ _ _)

theorem fromVertex_nonneg (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (x : V) :
    0 ≤ fromVertex P w h f D F x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ charge_nonneg hw _ _ _ _ _

theorem remaining_self (D F : Finset E) (a : 𝕊) :
    remaining w h f D F a a = ∑ u, w D u * w F u * cost f u (u + a) := by
  simp [remaining]

theorem IsSwitchable.step (hw : ∀ D u, 0 ≤ w D u) (hs : IsSwitchable src dst P w)
    {a b : 𝕊} {x p y : V} (hab : a + b = pairCharge x p)
    (hd : CanSwitch src dst D (pairCharge x y)) (hx : x ∈ P) (hy : y ∈ P)
    {n : ℝ} (hn : 0 ≤ n) :
    n * remaining w h f D F a b ≤ (n + 1) *
      (n * charge w h f D F x p y + remaining w h f F D b (a + pairCharge x y)) := by
  have he := hs hd (supported_pair hx hy)
  unfold remaining charge
  rw [← Equiv.sum_comp (Equiv.addRight (a + b)) (fun u ↦
    w F u * w D (u + (b + (a + pairCharge x y))) *
      cost f (better h u (u + (b + (a + pairCharge x y)))) (u + b))]
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  have h₁ : u + (a + b) + (b + (a + pairCharge x y)) = u + pairCharge x y := by
    simp only [← add_assoc, cancel_pair]
  have h₂ : u + (a + b) + b = u + a := by rw [← add_assoc, cancel_pair]
  simp only [Equiv.coe_addRight, h₁, h₂, he, min_self]
  rw [hab]
  have ht := mul_le_mul_of_nonneg_left
    (cost_step f (better h u (u + pairCharge x p))
      (better h (u + pairCharge x p) (u + pairCharge x y)) (u + a) hn)
    (mul_nonneg (hw D u) (hw F (u + pairCharge x p)))
  linarith only [ht]

end LGT.Ising.Boundary
