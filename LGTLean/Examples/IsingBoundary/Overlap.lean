/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Histories

/-!
# The cost of the unmatched pair

A product of two histories whose initial masks differ by a pair
has an exact sum involving the overlap of a column and its translate
by that pair. For a quantum eigenvector this is the equal-time pair
function times the squared norm.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The unnormalized pair overlap in the column h. -/
def overlap (h : 𝕊 → ℝ) (x y : V) := ∑ u, h u * h (u + pairCharge x y)

theorem overlap_comm (h : 𝕊 → ℝ) (x y : V) : overlap h x y = overlap h y x := by
  rw [overlap, pair_comm]
  rfl

theorem overlap_nonneg (hh : ∀ u, 0 ≤ h u) (x y : V) : 0 ≤ overlap h x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (hh _) (hh _)

theorem overlap_le (h : 𝕊 → ℝ) (x y : V) : overlap h x y ≤ mass h := by
  let p := pairCharge x y
  have he : (∑ u, h (u + p) ^ 2) = mass h := Equiv.sum_comp (Equiv.addRight p) (fun u ↦ h u ^ 2)
  have hc := sum_le_sum (s := univ) (fun u _ ↦
    show 2 * (h u * h (u + p)) ≤ h u ^ 2 + h (u + p) ^ 2 by
      linarith only [sq_nonneg (h u - h (u + p))])
  rw [← mul_sum, sum_add_distrib, he] at hc
  change 2 * overlap h x y ≤ mass h + mass h at hc
  linarith only [hc]

theorem Histories.mixed_pair (H : Histories src dst P w h) {u v : 𝕊} {x y : V}
    (hv : v = u + pairCharge x y) :
    collect src dst (fun D F ↦ w D u * w F v) = overlap h x y * (h u * h v) := by
  unfold collect overlap
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun z ↦ h z * h (z + pairCharge x y)), sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [H.joint, Equiv.coe_addLeft, hv, add_right_comm u a]
  ring

end LGT.Ising.Boundary
