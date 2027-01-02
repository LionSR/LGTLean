/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Pairing

/-!
# The weights at a fixed symmetric difference

For a fixed difference D of two edge sets, every edge of D has a label
specifying which member of the pair contains it. Toggling the labels in
a subset of D preserves the product weight. We sum that identity before
choosing the two simultaneous walks on the terminal sets.
-/

open Finset
open scoped symmDiff

noncomputable section

namespace LGT.Ising.Boundary

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {t : E → ℝ} {D : Finset E}

local notation "𝕊" => V → ZMod 2

def toggle (D : Finset E) : Equiv.Perm (Finset E) :=
  ⟨fun X ↦ X ∆ D, fun X ↦ X ∆ D, symmDiff_symmDiff_cancel_right D,
    symmDiff_symmDiff_cancel_right D⟩

omit [Fintype E] in
@[simp] theorem toggle_apply (D X : Finset E) : toggle D X = X ∆ D := rfl

/-- Weight of pairs of edge sets, the first with boundary a, and the two
having symmetric difference D. Edges in both sets need no labels. -/
def pairWeight (src dst : E → V) (t : E → ℝ) (D : Finset E) (a : 𝕊) : ℝ :=
  ∑ X : Finset E with bdry src dst X = a, (∏ e ∈ X, t e) * ∏ e ∈ X ∆ D, t e

theorem pairWeight_nonneg (ht : ∀ e, 0 ≤ t e) (D : Finset E) (a : 𝕊) :
    0 ≤ pairWeight src dst t D a :=
  sum_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ht e)
    (prod_nonneg fun e _ ↦ ht e)

/-- Switching a part of D only shifts the source of each member by the
boundary of that part. No paths or labels have to be chosen jointly
for the different steps. -/
theorem CanSwitch.invariant {b : 𝕊} (hb : CanSwitch src dst D b) (a : 𝕊) :
    pairWeight src dst t D (a + b) = pairWeight src dst t D a := by
  obtain ⟨Y, hY, rfl⟩ := hb
  symm
  simp only [pairWeight, sum_filter]
  refine Fintype.sum_equiv (toggle Y) _ _ fun X ↦ ?_
  have h : Y ⊆ X ∆ (X ∆ D) := by rwa [symmDiff_symmDiff_cancel_left]
  rw [toggle_apply, bdry_symmDiff, symmDiff_assoc X Y D, symmDiff_comm Y D,
    ← symmDiff_assoc, prod_symmDiff_mul h]
  simp only [add_left_inj]

/-- Disintegration of the product of the two source sums over the
symmetric difference of the edge sets. -/
theorem sum_pairWeight (a b : 𝕊) :
    (∑ D : Finset E with bdry src dst D = b, pairWeight src dst t D a) =
      loopSum src dst t a * loopSum src dst t (a + b) := by
  symm
  unfold loopSum pairWeight
  rw [sum_mul, sum_comm (s := {D : Finset E | bdry src dst D = b})]
  refine sum_congr rfl fun X hX ↦ ?_
  rw [mul_sum, sum_filter, sum_filter]
  symm
  refine Fintype.sum_equiv (toggle X) _ _ fun D ↦ ?_
  rw [toggle_apply, symmDiff_comm D X, bdry_symmDiff, (mem_filter.mp hX).2]
  simp only [add_right_inj]

end LGT.Ising.Boundary
