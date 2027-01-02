/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Histories

/-!
# The overlap of a moment function with its translate by a pair

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
`Histories src dst P w h` expresses that `h ≥ 0` is a moment function with an expansion over edge
sets: `∑_{bdry D = a} w D u = h u * h (u + a)` with switchable weights `w ≥ 0`, and
`h u * h (u + a) ≠ 0` only if `a ⊆ P`. `collect g` is the sum of `g D F` over all pairs of edge sets
with `bdry D = bdry F`. With `mass h = ∑_u h(u)²`, the overlap of `h` with its translate by the pair
`{x, y}` is `overlap h x y = ∑_u h(u) h(u + δ_x + δ_y)`, and it satisfies
`0 ≤ overlap h x y ≤ mass h`. If `h` is the Fourier transform of a wave function, then
`overlap h x y / mass h` is the expectation of `Z_x Z_y` in that state.

The sum over all pairs of edge sets with equal boundaries of the product of the weights at two sets
that differ by a pair is exactly this overlap:
`collect (w D u * w F v) = overlap h x y * (h u * h v)` for `v = u + δ_x + δ_y`.

## Main definitions

* `LGT.Ising.Boundary.overlap`: the overlap of `h` with its translate by a pair.

## Main results

* `LGT.Ising.Boundary.Histories.mixed_pair`: the identity above.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The overlap `∑_u h(u) h(u + δ_x + δ_y)` of `h` with its translate by the pair `{x, y}`. -/
def overlap (h : 𝕊 → ℝ) (x y : V) := ∑ u, h u * h (u + pairCharge x y)

theorem overlap_comm (h : 𝕊 → ℝ) (x y : V) : overlap h x y = overlap h y x := by
  rw [overlap, pair_comm]
  rfl

theorem overlap_nonneg (hh : ∀ u, 0 ≤ h u) (x y : V) : 0 ≤ overlap h x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (hh _) (hh _)

/-- By Cauchy's inequality `overlap h x y ≤ ∑_u h(u)²`. -/
theorem overlap_le (h : 𝕊 → ℝ) (x y : V) : overlap h x y ≤ mass h := by
  let p := pairCharge x y
  have he : (∑ u, h (u + p) ^ 2) = mass h := Equiv.sum_comp (Equiv.addRight p) (fun u ↦ h u ^ 2)
  have hc := sum_le_sum (s := univ) (fun u _ ↦
    show 2 * (h u * h (u + p)) ≤ h u ^ 2 + h (u + p) ^ 2 by
      linarith only [sq_nonneg (h u - h (u + p))])
  rw [← mul_sum, sum_add_distrib, he] at hc
  change 2 * overlap h x y ≤ mass h + mass h at hc
  linarith only [hc]

/-- For `v = u + δ_x + δ_y` the sum of `w D u * w F v` over all pairs of edge sets with equal
boundaries is `overlap h x y * (h u * h v)`. -/
theorem Histories.mixed_pair (H : Histories src dst P w h) {u v : 𝕊} {x y : V}
    (hv : v = u + pairCharge x y) :
    collect src dst (fun D F ↦ w D u * w F v) = overlap h x y * (h u * h v) := by
  unfold collect overlap
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun z ↦ h z * h (z + pairCharge x y)), sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [H.joint, Equiv.coe_addLeft, hv, add_right_comm u a]
  ring

end LGT.Ising.Boundary
