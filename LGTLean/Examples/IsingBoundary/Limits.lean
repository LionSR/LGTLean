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
# Passing a terminal comparison to a limit

The number of measured sites stays fixed. The approximating graphs,
couplings and sets of hidden sites may all vary. Keeping the inequality
unnormalized permits vanishing entries at the limit.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

def HasComparison (h : 𝕊 → ℝ) (f : 𝕊 → X) : Prop :=
  spread h f ≤ 4 * weightedPairs univ h f

variable {h : (V → ZMod 2) → ℝ} {f : (V → ZMod 2) → X}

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

theorem HasComparison.size (hc : HasComparison h f) :
    spread h f ≤ 12 * (Fintype.card V : ℝ) * mass h * pairEnergy univ h f := by
  simpa only [card_univ] using weightedPairs_size (P := univ) (h := h) (f := f) hc

theorem HasComparison.susceptibility (hc : HasComparison h f) (hp : ∀ u, 0 ≤ h u)
    {k : ℝ} (hk : ∀ x, (∑ p, overlap h x p) ≤ k * mass h) :
    spread h f ≤ 16 * k * mass h * pairEnergy univ h f :=
  weightedPairs_susceptibility hc hp (fun x _ ↦ hk x)

theorem HasComparison.normalized (hc : HasComparison h f) (hm : 0 < mass h) :
    (∑ u, ∑ v, law h u * law h v * dist (f u) (f v) ^ 2) / 2 ≤
      6 * (Fintype.card V : ℝ) *
      ∑ x, ∑ y, ∑ u, min (law h u) (law h (u + pairCharge x y)) *
        dist (f u) (f (u + pairCharge x y)) ^ 2 := by
  have hs := weightedPairs_size (P := univ) (h := h) (f := f) hc
  simpa only [card_univ] using poincare_normalized hs hm

end LGT.Ising.Boundary
