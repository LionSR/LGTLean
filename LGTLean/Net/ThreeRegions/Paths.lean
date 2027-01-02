/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Exclusion

/-!
# Matching a configuration before and after a unitary supported elsewhere

Let `a` be a configuration of a finite system and `Π_S = pin a S` the projection onto the
configurations agreeing with `a` on the region `S`. Let `A` be a unitary at operator-norm distance
at most `ε` from an operator on a region `M`. If `M` is disjoint from `S`, then `A` nearly commutes
with `Π_S`, so `A` nearly preserves the norm of `Π_S z`. Hence, if `S ⊆ K`, `‖z‖ ≤ s`, `‖y‖ ≤ s` and
`‖A z - y‖ ≤ δ s` with `δ ≥ 0`,

    ‖Π_K z‖² ≤ ‖Π_S y‖² + 2 (2ε + δ) s².

In words: the weight of `z` on configurations agreeing with `a` on `K` is at most the weight of
`y` on those agreeing with `a` on the part of `K` that the unitary does not touch. In
`LGTLean/Net/ThreeRegions/Triangle.lean` the inequality is used twice for the same `z` and `y`,
with two unitaries of different supports and two different parts of `K`.

## Main results

* `ManyBody.ThreeRegions.avoid`: the approximate commutation `‖A Π_S z - Π_S A z‖ ≤ 2 ε s`.
* `ManyBody.ThreeRegions.route`: the displayed inequality.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {δ : ℝ}

/-- If `‖A - C‖ ≤ ε` and `‖z‖ ≤ s`, then `‖A z - C z‖ ≤ ε s`. -/
theorem changed (h : ‖A - C‖ ≤ ε) (hz : ‖z‖ ≤ s) :
    ‖toEuclideanLin A z - toEuclideanLin C z‖ ≤ ε * s := by
  rw [← LinearMap.sub_apply, ← map_sub]
  exact (apply_le h z).trans (mul_le_mul_of_nonneg_left hz ((norm_nonneg _).trans h))

/-- If `A` is within `ε` of an operator on `M`, the regions `M` and `S` are disjoint and
`‖z‖ ≤ s`, then `‖A Π_S z - Π_S A z‖ ≤ 2 ε s`. -/
theorem avoid (a : 𝓧) (hc : C ∈ supportedOperators X M)
    (hd : Disjoint M S) (hε : ‖A - C‖ ≤ ε) (hz : ‖z‖ ≤ s) :
    ‖toEuclideanLin A (toEuclideanLin (pin a S) z) -
      toEuclideanLin (pin a S) (toEuclideanLin A z)‖ ≤ 2 * ε * s := by
  have h := commute_of_mem_supportedOperators_of_disjoint hc (pin_mem a S) hd
  rw [two_mul, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin C (toEuclideanLin (pin a S) z))
    _).trans (add_le_add (changed hε ((pin_contraction ..).trans hz)) ?_)
  rw [← toEuclideanLin_mul_apply, h.eq, toEuclideanLin_mul_apply, norm_sub_rev, ← map_sub]
  exact (pin_contraction ..).trans (changed hε hz)

/-- Let `A` be a unitary within `ε` of an operator on `M`, let `S ⊆ K` be disjoint from `M`, and
let `‖z‖, ‖y‖ ≤ s` with `‖A z - y‖ ≤ δ s`, `0 ≤ δ`. Then `‖Π_K z‖² ≤ ‖Π_S y‖² + 2 (2ε + δ) s²`. -/
theorem route (a : 𝓧) (hA : A ∈ unitary (Matrix 𝓧 𝓧 ℂ))
    (hc : C ∈ supportedOperators X M) (hd : Disjoint M S) (hs : S ⊆ K)
    (hε : ‖A - C‖ ≤ ε) (hδ : 0 ≤ δ)
    (hz : ‖z‖ ≤ s) (hy : ‖y‖ ≤ s) (he : ‖toEuclideanLin A z - y‖ ≤ δ * s) :
    ‖toEuclideanLin (pin a K) z‖ ^ 2 ≤
      ‖toEuclideanLin (pin a S) y‖ ^ 2 + 2 * (2 * ε + δ) * s ^ 2 := by
  have h0 := (norm_nonneg _).trans hε
  refine square_gap (norm_nonneg _) (norm_nonneg _) ((pin_contraction ..).trans hz)
    ((pin_contraction ..).trans hy) (by positivity) ?_
  refine (pin_mono hs a z).trans ?_
  rw [← norm_toEuclideanLin_of_unitary hA, add_mul]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right ?_ _)
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin (pin a S)
    (toEuclideanLin A z)) _).trans (add_le_add (avoid _ hc hd hε hz) ?_)
  rw [← map_sub]
  exact (pin_contraction ..).trans he

end ManyBody.ThreeRegions

end
