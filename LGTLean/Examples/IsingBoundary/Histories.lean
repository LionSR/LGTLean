/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EndpointWalk

/-!
# Moment functions with an expansion over edge sets

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a graph with edges `e` from `src e` to `dst e`, the boundary `bdry D` of an edge set `D` is its
set of vertices of odd degree, and `CanSwitch src dst D a` means that some subset of `D` has
boundary `a`. Let `P ⊆ V` be a set of terminals. Nonnegative weights `w D u`, for edge sets `D` and
vertex sets `u`, are switchable (`IsSwitchable`) if `w D (u + a) = w D u` for all `a ⊆ P` with
`CanSwitch src dst D a`. In the application `w D u` is the total weight of the pairs of edge sets
with symmetric difference `D` whose first member has boundary `u`.

For a product of two correlations of an Ising model one has `h(u) h(u + a) = ∑_{bdry D = a} w D u`,
with nonnegative switchable weights. The structure `Histories` records this expansion and is all
that the comparison of variances in the following files uses. To compare two sets `u` and `u + a`
one takes two independent expansions, with edge sets `D` and `F` that both have boundary `a`;
`collect` is the sum over such pairs.

## Main definitions

* `LGT.Ising.Boundary.layer`: the edge sets with a given boundary.
* `LGT.Ising.Boundary.Histories`: a moment function with its expansion.
* `LGT.Ising.Boundary.mass`, `LGT.Ising.Boundary.spread`: the sum of `h²`, and the unnormalized
  variance of a function under the weights `h²`.
* `LGT.Ising.Boundary.collect`: the sum over pairs of edge sets with equal boundaries.

## Main results

* `LGT.Ising.Boundary.Histories.joint`: the sum of `w D u * w F v` over `D, F` with boundary `a` is
  `h(u) h(u + a) h(v) h(v + a)`.
* `LGT.Ising.Boundary.Histories.mixed`: the sum of `w D u * w F v` over all pairs of edge sets with
  equal boundaries is at most `mass h * (h u * h v)`.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E]
local notation "𝕊" => V → ZMod 2

/-- The edge sets with boundary `a`, i.e. whose set of vertices of odd degree is `a`. -/
def layer (src dst : E → V) (a : 𝕊) :=
  univ.filter fun D : Finset E ↦ bdry src dst D = a

/-- A nonnegative function `h` of vertex sets with an expansion of the products `h u * h (u + a)`
over the edge sets with boundary `a`. The weights are nonnegative and invariant under switching, and
two sets with nonzero values of `h` differ only in terminals. -/
structure Histories (src dst : E → V) (P : Finset V)
    (w : Finset E → 𝕊 → ℝ) (h : 𝕊 → ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ D u, 0 ≤ w D u
  /-- The function `h` is nonnegative. -/
  pos : ∀ u, 0 ≤ h u
  /-- Two sets with nonzero values of `h` differ by a set of terminals. -/
  support : ∀ a u, h u * h (u + a) ≠ 0 → Supported P a
  /-- The weights of the edge sets with boundary `a` add up to `h u * h (u + a)`. -/
  total : ∀ a u, ∑ D ∈ layer src dst a, w D u = h u * h (u + a)
  /-- The weights are invariant under the switches allowed by the edge set. -/
  switch : IsSwitchable src dst P w

/-- The sum of the weights, `∑_u h(u)²`. -/
def mass (h : 𝕊 → ℝ) : ℝ := ∑ u, h u ^ 2

/-- The unnormalized variance `∑_{u,v} h(u)² h(v)² dist(f u, f v)²` of `f` under the weights `h²`.
It is `2 (mass h)²` times the variance for the normalized weights. -/
def spread [PseudoMetricSpace X] (h : 𝕊 → ℝ) (f : 𝕊 → X) : ℝ :=
  ∑ u, ∑ v, h u ^ 2 * h v ^ 2 * cost f u v

/-- The sum of `g D F` over all pairs `D, F` of edge sets with the same boundary. -/
def collect (src dst : E → V) (g : Finset E → Finset E → ℝ) : ℝ :=
  ∑ a, ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, g D F

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

theorem collect_sum {I : Type*} (s : Finset I) (g : Finset E → Finset E → I → ℝ) :
    collect src dst (fun D F ↦ ∑ i ∈ s, g D F i) =
      ∑ i ∈ s, collect src dst (fun D F ↦ g D F i) := by
  unfold collect
  simp_rw [sum_comm (t := s)]

theorem collect_add (g G : Finset E → Finset E → ℝ) :
    collect src dst (fun D F ↦ g D F + G D F) = collect src dst g + collect src dst G := by
  simp only [collect, sum_add_distrib]

theorem collect_swap (g : Finset E → Finset E → ℝ) :
    collect src dst (fun D F ↦ g F D) = collect src dst g := by
  exact sum_congr rfl fun _ _ ↦ sum_comm

theorem collect_mul (g : Finset E → Finset E → ℝ) (c : ℝ) :
    collect src dst (fun D F ↦ g D F * c) = collect src dst g * c := by
  simp only [collect, sum_mul]

theorem collect_mono {g G : Finset E → Finset E → ℝ}
    (h : ∀ D F, g D F ≤ G D F) : collect src dst g ≤ collect src dst G :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ h _ _

/-- For two independent expansions over edge sets with the same boundary `a`,
`∑_{D,F} w D u * w F v = h u * h (u + a) * (h v * h (v + a))`. -/
theorem Histories.joint (H : Histories src dst P w h) (a u v : 𝕊) :
    (∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, w D u * w F v) =
      h u * h (u + a) * (h v * h (v + a)) := by
  simp only [← mul_sum, ← sum_mul, H.total]

/-- Summed over all pairs of edge sets with equal boundaries, the product of the weights at `u` and
at `v` is at most `mass h * (h u * h v)`. This is the previous identity and Cauchy's inequality for
`∑_a h(u + a) h(v + a)`. -/
theorem Histories.mixed (H : Histories src dst P w h) (u v : 𝕊) :
    collect src dst (fun D F ↦ w D u * w F v) ≤ mass h * (h u * h v) := by
  have ht (x : 𝕊) : ∑ a, h (x + a) ^ 2 = mass h :=
    Equiv.sum_comp (Equiv.addLeft x) (fun u ↦ h u ^ 2)
  have he : ∑ a, h (u + a) * h (v + a) ≤ mass h := by
    have hc := sum_le_sum (s := univ) (fun a _ ↦
      show 2 * (h (u + a) * h (v + a)) ≤ h (u + a) ^ 2 + h (v + a) ^ 2 by
        linarith only [sq_nonneg (h (u + a) - h (v + a))])
    rw [← mul_sum, sum_add_distrib, ht, ht] at hc
    linarith only [hc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (mul_nonneg (H.pos _) (H.pos _)))
  unfold collect
  rw [sum_mul]
  exact sum_congr rfl fun a _ ↦ by rw [H.joint]; ring

end LGT.Ising.Boundary
