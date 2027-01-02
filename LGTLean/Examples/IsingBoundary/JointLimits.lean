/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointOperations

/-!
# Limits of pairs of Ising columns

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero.

`IsJoint h g` says that `(h, g)` is a pointwise limit of such pairs. Since `g` is normalized by its
sum, a limiting odd column is nonzero, also if the unnormalized correlations with the auxiliary spin
tend to zero. The set of these pairs is compact, and the limits inherit the properties of the
columns.

## Main definitions

* `LGT.Ising.Boundary.IsJoint`: limits of pairs of columns.

## Main results

* `LGT.Ising.Boundary.IsJoint.bounds`: the properties of a limiting pair.
* `LGT.Ising.Boundary.isCompact_joint`: compactness.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ}

local notation "𝕁" => J → ZMod 2

/-- The pair `(h, g)` is a limit of pairs of an even and a normalized odd column of finite
ferromagnetic Ising graphs. -/
def IsJoint (h g : 𝕁 → ℝ) : Prop :=
  (h, g) ∈ closure {z : (𝕁 → ℝ) × (𝕁 → ℝ) | Joint z.1 z.2}

/-- For a limiting pair, `h` is a limit of correlation functions of finite ferromagnets, `g`
vanishes at the empty set and has sum one, `g(u) h(v) ≤ g(u + v)` with `g ≥ 0`, and `g` satisfies
the comparison inequality `HasComparison g f` for every real function `f`. -/
theorem IsJoint.bounds (hj : IsJoint h g) :
    IsMoment h ∧ g 0 = 0 ∧ (∑ u, g u) = 1 ∧ HasRatios g h ∧
    ∀ f : 𝕁 → ℝ, HasComparison g f := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hj
  have he (n) : Joint (z n).1 (z n).2 := hz n
  have hg := tendsto_pi_nhds.mp ht.snd_nhds
  have hh := tendsto_pi_nhds.mp ht.fst_nhds
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨_, fun n ↦ (he n).realized, ht.fst_nhds⟩, ?_, ?_,
    HasRatios.of_tendsto hg hh (Eventually.of_forall fun i ↦ (he i).ratios),
    fun f ↦ HasComparison.of_tendsto hg (Eventually.of_forall fun i ↦ (he i).comparison f)⟩
  · have hs := hg 0
    simp only [(he _).zero] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  · have hs := tendsto_finsetSum univ fun u _ ↦ hg u
    simp only [(he _).1] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds

theorem IsJoint.moment (hj : IsJoint h g) : IsMoment h := hj.bounds.1

theorem IsJoint.zero (hj : IsJoint h g) : g 0 = 0 := hj.bounds.2.1

theorem IsJoint.sum (hj : IsJoint h g) : ∑ u, g u = 1 := hj.bounds.2.2.1

theorem IsJoint.ratios (hj : IsJoint h g) : HasRatios g h := hj.bounds.2.2.2.1

theorem IsJoint.comparison (hj : IsJoint h g) (f : 𝕁 → ℝ) : HasComparison g f :=
  hj.bounds.2.2.2.2 f

/-- Both functions of a limiting pair are nonzero. -/
theorem IsJoint.ne (hj : IsJoint h g) : h ≠ 0 ∧ g ≠ 0 := by
  constructor
  · intro hn
    have hc := hj.moment.zero
    simp [hn] at hc
  intro hn
  have hc := hj.sum
  simp [hn] at hc

/-- The sum of the squares of the odd function of a limiting pair is positive. -/
theorem IsJoint.mass_pos (hj : IsJoint h g) : 0 < mass g := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hj.ne.2
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u, mem_univ _, sq_pos_of_ne_zero hu⟩

/-- The set of the limiting pairs is compact. -/
theorem isCompact_joint (J : Type) [Fintype J] [DecidableEq J] :
    IsCompact {z : ((J → ZMod 2) → ℝ) × ((J → ZMod 2) → ℝ) | IsJoint z.1 z.2} := by
  refine ((isCompact_moment J).prod (isCompact_Icc (a := 0) (b := 1))).of_isClosed_subset
    isClosed_closure ?_
  rintro ⟨h, g⟩ hj
  change IsJoint h g at hj
  refine ⟨hj.moment, hj.ratios.1, fun u ↦ ?_⟩
  exact (single_le_sum (f := g) (fun _ _ ↦ hj.ratios.1 _) (mem_univ u)).trans_eq hj.sum

end LGT.Ising.Boundary
