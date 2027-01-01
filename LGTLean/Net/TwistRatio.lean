/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseExploration
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Monotonicity and uniqueness of a twist crossing

The time odds are inverse to the magnetic coupling. Compatibility decreases under
edge insertion, so the trace ratio increases with the coupling. Real analyticity
rules out a plateau as soon as two values differ.
-/

open Filter Topology Finset LGT.HomogeneousClusters LGT.Clusters LGT.DecisionTree
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open PottsTrace RandomCluster

variable {M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    {a b c : ℝ} {γ : Fin 2 → K} {k : K}

/-- Trace with spacetime twist divided by the unrestricted trace. -/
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

theorem twistRatio_mono (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    twistRatio M γ k a b ≤ twistRatio M γ k a c := by
  classical
  refine le_of_tendsto_of_tendsto (tendsto_prob_twist (M := M) γ k hb a)
    (tendsto_prob_twist (M := M) γ k (hb.trans_le hbc) a) ?_
  filter_upwards with m
  exact compat_mono (M := M) (K := K) (m + 1) _ (by positivity) _
    (slitSpins_antitone γ k) ha hb hbc

theorem analytic_trace_exp_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℝ) (t b : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ (X * NormedSpace.exp (t • (Y + b • Z))).trace) b := by
  have h : AnalyticAt ℝ (fun b : ℝ ↦ t • (Y + b • Z)) b :=
    (analyticAt_const (v := t)).smul ((analyticAt_const (v := Y)).add
      (analyticAt_id.smul (analyticAt_const (v := Z))))
  have hg := (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h
  let T := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  exact (T.analyticAt _).comp ((analyticAt_const (v := X)).mul hg)

theorem analytic_twistRatio (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (a : ℝ) :
    AnalyticOnNhd ℝ (twistRatio M γ k a) Set.univ := by
  intro b _
  have hD : AnalyticAt ℝ (twistedTrace M γ k a) b := analytic_trace_exp_affine _ _ _ _ _
  have hU : AnalyticAt ℝ (fun b ↦ (NormedSpace.exp ((M : ℝ) •
      pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace) b := by
    simpa only [one_mul, pottsMatrix] using analytic_trace_exp_affine 1
      (a • bondMatrix (M := M) (1 : Fin 2 → K)) (siteSum (Fin 2 → ZMod M) K) M b
  exact hD.div hU (trace_exp_pottsMatrix_pos _ _ _ _).ne'

/-- A nonconstant ratio is strictly increasing on the whole positive half-line. -/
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
