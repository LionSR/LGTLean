/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Poincare
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Poincaré inequality in a limit of moment functions

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h ≥ 0` of the subsets of `V` and a map `f` from subsets to a metric space, put
`mass h = ∑_u h(u)²`, `cost f u v = dist (f u) (f v) ^ 2` and
`spread h f = ∑_{u,v} h(u)² h(v)² cost f u v`, which is `2 (mass h)²` times the variance of `f`
under the probability proportional to `h²`. The energy of the moves by a pair is `edgeEnergy h f x y
= ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`. `HasComparison h f` is the
inequality `spread h f ≤ 4 ∑_{x,y} pairLoad x y * edgeEnergy h f x y`, where
`pairLoad x y = ∑_p (c_{xp} + c_{yp} + max (c_{xp}, c_{yp}))` and
`c_{xy} = ∑_u h(u) h(u + δ_x + δ_y)` (`overlap`). This is the form of the Poincaré inequality that
holds for the spin correlations of finite Ising graphs with terminals `V`. All terms are continuous
in `h` for fixed `V` and `f`, so the inequality passes to pointwise limits, in which the graphs
around `V` and their couplings may vary and the limit may have zeros.

## Main definitions

* `LGT.Ising.Boundary.HasComparison`: the comparison inequality for `h` and `f`.

## Main results

* `LGT.Ising.Boundary.HasComparison.of_tendsto`: the inequality passes to pointwise limits.
* `LGT.Ising.Boundary.HasComparison.size`, `LGT.Ising.Boundary.HasComparison.susceptibility`: the
  bounds `spread h f ≤ 12 |V| mass h * pairEnergy` and `spread h f ≤ 16 k mass h * pairEnergy`.
* `LGT.Ising.Boundary.HasComparison.normalized`: the Poincaré inequality for the probability
  proportional to `h²`.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

/-- The unnormalized variance of `f` under the weights `h²` is at most four times the sum, over all
ordered pairs in `V`, of the energy of the pair moves times the load of the pair. -/
def HasComparison (h : 𝕊 → ℝ) (f : 𝕊 → X) : Prop :=
  spread h f ≤ 4 * weightedPairs univ h f

variable {h : (V → ZMod 2) → ℝ} {f : (V → ZMod 2) → X}

/-- If `g i` converges pointwise to `h` and the comparison holds eventually for `g i` and `f`, then
it holds for `h` and `f`. -/
theorem HasComparison.of_tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {g : I → (V → ZMod 2) → ℝ} (ht : ∀ u, Tendsto (fun i ↦ g i u) l (nhds (h u)))
    (hc : ∀ᶠ i in l, HasComparison (g i) f) : HasComparison h f := by
  refine le_of_tendsto_of_tendsto ?_ ?_ hc
  · exact tendsto_finsetSum _ fun u _ ↦ tendsto_finsetSum _ fun v _ ↦
      (((ht u).pow 2).mul ((ht v).pow 2)).mul tendsto_const_nhds
  · have ho (x y : V) :
        Tendsto (fun i ↦ overlap (g i) x y) l (nhds (overlap h x y)) :=
      tendsto_finsetSum _ fun u _ ↦ (ht u).mul (ht (u + pairCharge x y))
    have hp (x y : V) :
        Tendsto (fun i ↦ pairLoad univ (g i) x y) l (nhds (pairLoad univ h x y)) :=
      tendsto_finsetSum _ fun p _ ↦
        ((ho x p).add (ho y p)).add ((ho x p).max (ho y p))
    have he (x y : V) :
        Tendsto (fun i ↦ edgeEnergy (g i) f x y) l (nhds (edgeEnergy h f x y)) :=
      tendsto_finsetSum _ fun u _ ↦
        (((ht u).pow 2).min ((ht (u + pairCharge x y)).pow 2)).mul tendsto_const_nhds
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ ↦
      tendsto_finsetSum _ fun y _ ↦ (hp x y).mul (he x y))

/-- The comparison implies `spread h f ≤ 12 |V| * mass h * pairEnergy univ h f`. -/
theorem HasComparison.size (hc : HasComparison h f) :
    spread h f ≤ 12 * (Fintype.card V : ℝ) * mass h * pairEnergy univ h f := by
  simpa only [card_univ] using weightedPairs_size (P := univ) (h := h) (f := f) hc

/-- For `h ≥ 0` with `∑_p overlap h x p ≤ k * mass h` for all `x`, the comparison implies
`spread h f ≤ 16 k * mass h * pairEnergy univ h f`. -/
theorem HasComparison.susceptibility (hc : HasComparison h f) (hp : ∀ u, 0 ≤ h u)
    {k : ℝ} (hk : ∀ x, (∑ p, overlap h x p) ≤ k * mass h) :
    spread h f ≤ 16 * k * mass h * pairEnergy univ h f :=
  weightedPairs_susceptibility hc hp (fun x _ ↦ hk x)

/-- For `mass h > 0` and the probability `π = law h` proportional to `h²`, the comparison implies
that `(1/2) ∑_{u,v} π(u) π(v) dist(f u, f v)²` is at most `6 |V| ∑_{x,y} ∑_u min (π(u), π(u + δ_x +
δ_y)) dist(f u, f(u + δ_x + δ_y))²`. -/
theorem HasComparison.normalized (hc : HasComparison h f) (hm : 0 < mass h) :
    (∑ u, ∑ v, law h u * law h v * dist (f u) (f v) ^ 2) / 2 ≤
      6 * (Fintype.card V : ℝ) *
      ∑ x, ∑ y, ∑ u, min (law h u) (law h (u + pairCharge x y)) *
        dist (f u) (f (u + pairCharge x y)) ^ 2 := by
  have hs := weightedPairs_size (P := univ) (h := h) (f := f) hc
  simpa only [card_univ] using poincare_normalized hs hm

end LGT.Ising.Boundary
