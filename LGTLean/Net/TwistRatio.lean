/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseExploration
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Monotonicity of the twist ratio of the quantum Potts model

Let `K` be a finite commutative group and let `H a b` be the matrix
`a ∑_{⟨xy⟩} δ(s_x, s_y) + b ∑_x E_x` of the quantum Potts model on the torus `(ℤ/M)²` with spins in
`K`, where `E_x` is the mean over the spin at `x` (`LGT.SpaceTime.pottsMatrix`). For a twist `γ` of
the spatial boundary conditions and a twist `k` in time, let `Z_{γ,k}(a, b)` be the trace of
`e^{M H}` with these twists (`LGT.SpaceTime.twistedTrace`). This file studies the ratio
`Z_{γ,k} / Z_{1,1}` (`LGT.SpaceTime.twistRatio`) as a function of `b > 0`, for fixed `a > 0`.

In the cluster representation the ratio is the limit of the probabilities that the set of open bonds
admits the twist. This event is decreasing, and the odds of the bonds in time decrease with `b`; so
the ratio is nondecreasing in `b`. It is real analytic in `b`, so that it is strictly increasing as
soon as it takes two different values.

## Main results

* `LGT.SpaceTime.twistRatio_mono`: monotonicity in `b`.
* `LGT.SpaceTime.analytic_twistRatio`: analyticity in `b ∈ ℝ`.
* `LGT.SpaceTime.twistRatio_strictMono`: strict monotonicity on `(0, ∞)`, if the ratio is not
  constant there.
-/

open Filter Topology Finset LGT.HomogeneousClusters LGT.Clusters LGT.DecisionTree
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open PottsTrace RandomCluster

variable {M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    {a b c : ℝ} {γ : Fin 2 → K} {k : K}

/-- The trace of `e^{M H}` with the twist `γ` in space and `k` in time, divided by the trace without
twists, at the couplings `a` and `b`. -/
def twistRatio (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (a b : ℝ) :=
  twistedTrace M γ k a b /
    (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace

omit [DecidableEq K] in
private theorem compat_mono (r : ℕ) [NeZero r] (t : ℝ) (ht : 0 < t)
    (P : Finset (Bond 2 M (M * r)) → Prop) (hP : Antitone P)
    (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    prob (M := M) (T := M * r) K (Fintype.card K) a b t P ≤
      prob (M := M) (T := M * r) K (Fintype.card K) a c t P := by
  classical
  let f := fun O : Finset (Bond 2 M (M * r)) ↦
    if P O then (1 : ℝ) else 0
  have hf : Monotone (fun O ↦ -f O) := by
    intro O O' h
    dsimp [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact (h1 (hP h h2)).elim
    · exact le_rfl
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  have h : mean (clusterWeight K ends (odds (Fintype.card K) a c t) ∅)
      (fun O ↦ -f O) ≤ mean (clusterWeight K ends (odds (Fintype.card K) a b
        t) ∅) (fun O ↦ -f O) := by
    refine mean_mono_odds (odds_pos hq ha (hb.trans_le hbc) ht) (fun e ↦ ?_) hf
    unfold odds
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) hb hbc
    · exact le_rfl
  simp only [mean, neg_mul, sum_neg_distrib, neg_div, neg_le_neg_iff] at h
  exact h

/-- For `a > 0` the twist ratio is nondecreasing in `b > 0`. -/
theorem twistRatio_mono (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    twistRatio M γ k a b ≤ twistRatio M γ k a c := by
  classical
  refine le_of_tendsto_of_tendsto (tendsto_prob_twist (M := M) γ k hb a)
    (tendsto_prob_twist (M := M) γ k (hb.trans_le hbc) a) ?_
  filter_upwards with m
  exact compat_mono (M := M) (K := K) (m + 1) _ (by positivity) _
    (slitSpins_antitone γ k) ha hb hbc

/-- For real square matrices `X`, `Y`, `Z` and `t ∈ ℝ`, the function `b ↦ tr (X e^{t (Y + b Z)})` is
real analytic. -/
theorem analytic_trace_exp_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℝ) (t b : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ (X * NormedSpace.exp (t • (Y + b • Z))).trace) b := by
  have h : AnalyticAt ℝ (fun b : ℝ ↦ t • (Y + b • Z)) b :=
    (analyticAt_const (v := t)).smul ((analyticAt_const (v := Y)).add
      (analyticAt_id.smul (analyticAt_const (v := Z))))
  have hg := (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h
  let T := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  exact (T.analyticAt _).comp ((analyticAt_const (v := X)).mul hg)

/-- The twist ratio is a real analytic function of `b ∈ ℝ`. -/
theorem analytic_twistRatio (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (a : ℝ) :
    AnalyticOnNhd ℝ (twistRatio M γ k a) Set.univ := by
  intro b _
  have hD : AnalyticAt ℝ (twistedTrace M γ k a) b := analytic_trace_exp_affine _ _ _ _ _
  have hU : AnalyticAt ℝ (fun b ↦ (NormedSpace.exp ((M : ℝ) •
      pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace) b := by
    simpa only [one_mul, pottsMatrix] using analytic_trace_exp_affine 1
      (a • bondMatrix (M := M) (1 : Fin 2 → K)) (siteSum (Fin 2 → ZMod M) K) M b
  exact hD.div hU (trace_exp_pottsMatrix_pos _ _ _ _).ne'

/-- If the twist ratio at `b` is less than at `c`, for some `b, c`, and `a > 0`, then it is strictly
increasing in the second coupling on `(0, ∞)`. -/
theorem twistRatio_strictMono (ha : 0 < a)
    (h : twistRatio M γ k a b < twistRatio M γ k a c) :
    StrictMonoOn (twistRatio M γ k a) (Set.Ioi 0) := by
  intro x hx y _ hxy
  refine lt_of_le_of_ne (twistRatio_mono ha hx hxy.le) fun he ↦ ?_
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  let f := twistRatio M γ k a
  have heq : f =ᶠ[𝓝 z] fun _ ↦ f x := by
    filter_upwards [Ioo_mem_nhds hxz hzy] with w hw
    exact le_antisymm ((twistRatio_mono ha (lt_trans hx hw.1) hw.2.le).trans_eq he.symm)
      (twistRatio_mono ha hx hw.1.le)
  have hc : f = fun _ ↦ f x :=
    (analytic_twistRatio _ _ _ _).eq_of_eventuallyEq analyticOnNhd_const heq
  change f b < f c at h
  rw [hc] at h
  exact (lt_irrefl _ h)

end LGT.SpaceTime

end
