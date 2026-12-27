/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseLimit

/-!
# Magnetic variation counts the closed time bonds

The factor in the Trotter formula depends on the magnetic coefficient.
After cancellation with the time odds, exactly the absent time bonds
remain. This also applies to every fixed restriction of the sum.
-/

open Filter Topology Finset LGT.Clusters LGT.HomogeneousClusters LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster PottsTrace

variable {K : Type*} [CommGroup K] [Fintype K] {M m : ℕ} [NeZero M] [NeZero m]
    {a b q : ℝ}

local notation "E" => Bond 2 M (M * m)

/-- The set of all bonds pointing in the time direction. -/
def temporalBonds (M m : ℕ) [NeZero M] [NeZero m] : Finset (Bond 2 M (M * m)) :=
  univ.filter fun e ↦ e.2 = none

theorem card_temporalBonds :
    #(temporalBonds M m) = Fintype.card (Fin 2 → ZMod M) * (M * m) := by
  have he : temporalBonds M m =
      (univ : Finset (Vertex 2 M (M * m))).image (fun x ↦ (x, none)) := by
    ext ⟨x, i⟩
    simp [temporalBonds]
    tauto
  rw [he, card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h), card_univ]
  simp [Vertex, ZMod.card]

theorem meshFactor_exp (M m : ℕ) [NeZero M] [NeZero m] (q b t : ℝ) :
    meshFactor M m q (b * Real.exp t) =
      Real.exp (t * #(temporalBonds M m)) * meshFactor M m q b := by
  rw [card_temporalBonds, mul_comm t, Real.exp_natCast_mul, pow_mul]
  simp only [meshFactor, mul_div_assoc, mul_pow]
  ring

/-- Exact tilt for any cluster configuration including the scalar. -/
theorem meshWeight_exp_time (K : Type*) [CommGroup K] [Finite K] (q a b t : ℝ) (O : Finset E) :
    meshFactor M m q (b * Real.exp t) * clusterWeight K ends (odds q a (b * Real.exp t) m) ∅ O =
    Real.exp (t * openCount (temporalBonds M m) Oᶜ) *
      (meshFactor M m q b * clusterWeight K ends (odds q a b m) ∅ O) := by
  let J := temporalBonds M m
  have he : clusterWeight K ends (odds q a (b * Real.exp t) m) ∅ O =
      Real.exp (-t * openCount J O) * clusterWeight K ends (odds q a b m) ∅ O := by
    have hc : openCount J O = ∑ e ∈ O, if e.2 = none then (1 : ℝ) else 0 := by
      rw [openCount, sum_boole, show O ∩ J = O.filter (fun e ↦ e.2 = none) by
        ext e; simp [J, temporalBonds]]
    rw [hc, mul_sum, Real.exp_sum, clusterWeight, clusterWeight, weight, weight,
      ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    unfold odds
    split_ifs <;> simp only [mul_zero, mul_one, Real.exp_zero, Real.exp_neg, one_mul]
    ring
  have hc : (J.card : ℝ) = openCount J O + openCount J Oᶜ := by
    rw [openCount_eq_sum, openCount_eq_sum, ← sum_add_distrib]
    simp only [mem_compl]
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun e _ ↦ by by_cases h : e ∈ O <;> simp [h],
      sum_const, nsmul_eq_mul, mul_one]
  rw [meshFactor_exp, he, mul_mul_mul_comm, ← Real.exp_add, hc,
    show t * (openCount J O + openCount J Oᶜ) + -t * openCount J O =
      t * openCount J Oᶜ by ring]

open scoped Classical in
/-- Restricted derivative with respect to the logarithm of the magnetic
coefficient, including the Trotter scalar. -/
def timeMoment (K : Type*) [CommGroup K] [Finite K] (q a b : ℝ) (P : Finset E → Prop) : ℝ :=
  ∑ O : Finset E, if P O then openCount (temporalBonds M m) Oᶜ *
    (meshFactor M m q b * clusterWeight K ends (odds q a b m) ∅ O) else 0

theorem timeMoment_support (K : Type*) [CommGroup K] [Fintype K] (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (P : Finset E → Prop) (t : ℝ) :
    meshFactor M m q b * phaseSum K q a b P 0 + timeMoment K q a b P * t ≤
      meshFactor M m q (b * Real.exp t) * phaseSum K q a (b * Real.exp t) P 0 := by
  classical
  simp only [phaseSum, timeMoment, Real.exp_zero, mul_one, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  by_cases h : P O
  · simp only [h, ite_true, meshWeight_exp_time]
    have hpos : 0 < clusterWeight K ends (odds q a b m) ∅ O :=
      clusterWeight_pos (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))) _ _
    linarith only [mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (t * openCount (temporalBonds M m) Oᶜ))
      (mul_pos (meshFactor_pos M m hq hb) hpos).le]
  simp [h]

/-- Convergence of the unnormalized closed time counts to the magnetic
derivative for either phase. -/
theorem tendsto_timeMoment [DecidableEq K] (M : ℕ) [NeZero M] (γ : Fin 2 → K)
    (k : K) (u : Bool) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ timeMoment K (Fintype.card K) a b
      (phaseEvent (M := M) (r := m + 1) γ k u)) atTop
      (𝓝 (deriv (fun t ↦ phaseTrace M γ k u a (b * Real.exp t) 0) 0)) := by
  refine tendsto_of_supporting_lines (f := fun m t ↦
    meshFactor M (m + 1) (Fintype.card K) (b * Real.exp t) *
      phaseSum K (Fintype.card K) a (b * Real.exp t) (phaseEvent (M := M)
        (r := m + 1) γ k u) 0) (fun t ↦ tendsto_meshPhase M γ k u a (by positivity) 0) ?_ ?_
  · intro m t
    rw [Real.exp_zero, mul_one]
    exact timeMoment_support K (by positivity) ha hb _ t
  have hd (γ : Fin 2 → K) (k : K) :
      DifferentiableAt ℝ (fun t ↦ twistedTrace M γ k a (b * Real.exp t)) 0 := by
    have H : AnalyticAt ℝ (twistedTrace M γ k a) (b * Real.exp 0) :=
      analytic_trace_exp_affine _ _ _ _ _
    change DifferentiableAt ℝ (twistedTrace M γ k a ∘ (fun t ↦ b * Real.exp t)) 0
    exact H.differentiableAt.comp 0 (Real.differentiableAt_exp.const_mul b)
  cases u <;>
    simp only [phaseTrace, Bool.false_eq_true, ite_false, ite_true, Real.exp_zero, mul_one]
  · exact (hd 1 1).sub (hd γ k)
  · exact hd γ k

end LGT.SpaceTime

end
