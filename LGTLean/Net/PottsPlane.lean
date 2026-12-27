/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsLocal
import LGTLean.Net.SlitLocal

/-!
# Local operators of the quantum Potts model in large tori

The quantum Potts model of a finite abelian group on the torus `(ℤ/M)^d`, `X = α Σ_e 1{s_x = s_y} +
β Σ_y E_y` (`LGT.SpaceTime.pottsMatrix`), where the random clusters decay exponentially
(`LGT.SpaceTime.HasDecay`), and the operators "multiply with `F(s)`, then `s ↦ s t`" near a vertex
`x₀`, given by a function `0 ≤ F₀ ≤ 1` of the spins in a finite set `Y ⊆ ℤ^d` and a configuration
`t₀` that is trivial outside of `Y`.

* `LGT.SpaceTime.gibbsMean`: the mean of such an operator in the state `e^{M X}` on the torus
  `(ℤ/M)^d`.
* `LGT.SpaceTime.HasDecay.abs_gibbsMean_sub_le`: **the means on two large tori, near any two
  vertices, differ by at most `4 |Y| e^{-c n'} + 4 (d + 1) (2n + 1)^{d + 1} (α + β) e^{-c n}`**, if
  `n = n' + r + 1`, `6 n + 3` is at most the length of both tori, and the coordinates of the points
  of `Y` are at most `r`.

* `LGT.SpaceTime.HasLocalLimits`: the means converge as the torus grows, uniformly in the place
  `x₀`.
* `LGT.SpaceTime.HasDecay.hasLocalLimits`: this is so where the random clusters decay.

With `LGT.SpaceTime.HasDecay.exists_local` the same holds for the lowest states.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.RandomCluster LGT.HomogeneousClusters LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
  {α β c : ℝ}

/-- The function of the spins on the torus near `x₀`. -/
def placeFun (F₀ : ((Fin d → ℤ) → K) → ℝ) (x₀ : Fin d → ZMod M) (s : (Fin d → ZMod M) → K) : ℝ :=
  F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i

/-- The configuration on the torus near `x₀`. -/
def placeShift (t₀ : (Fin d → ℤ) → K) (x₀ : Fin d → ZMod M) (v : Fin d → ZMod M) : K :=
  t₀ fun i ↦ (v i - x₀ i).valMinAbs

/-- **The mean in the state `e^{M X}`.** -/
def gibbsMean (α β : ℝ) (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K) : ℝ :=
  (shiftOperator F t * NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α β)).trace /
    (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace

/-- The sums over the spins in space and time as a mean over the clusters. -/
theorem slitSum_div_pathSum {T : ℕ} [NeZero T] (hβ : 0 < β) {τ : ℝ} (hτ : 0 < τ)
    (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K) :
    slitSum T 1 F t α β τ / pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
      (spaceTwist (1 : Fin d → K)) T (fun _ ↦ 1) (α / τ) (β / τ) =
      DecisionTree.mean (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅)
        (slitRatio (T := T) F t) := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  rw [slitSum_eq 1 F t hβ hτ, pathSum_twist 1 hβ hτ, mul_div_mul_left _ _ (by positivity),
    DecisionTree.mean]
  simp only [isCompatible_one, ite_true, one_mul]
  congr 1
  refine sum_congr rfl fun O _ ↦ ?_
  have h1 : (0 : ℝ) < Nat.card (comp (fun e : Bond d M T ↦ constOn K (ends e)) (constOn K ∅) O) :=
    Nat.cast_pos.2 Nat.card_pos
  rw [slitRatio, clusterWeight, weight]
  field_simp

/-- **The mean as a limit of means over the clusters.** -/
theorem tendsto_gibbsMean (α : ℝ) (hβ : 0 < β) (F : ((Fin d → ZMod M) → K) → ℝ)
    (t : (Fin d → ZMod M) → K) : Tendsto (fun m : ℕ ↦ DecisionTree.mean
      (clusterWeight K ends (odds (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        (slitRatio (T := M * (m + 1)) F t)) atTop (𝓝 (gibbsMean α β F t)) := by
  have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix
    (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist (1 : Fin d → K)) (t * α) (t * β))
      (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix _ _ _ α β) M
  have h2 : Continuous fun A : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ ↦
      (shiftOperator F t * A).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have h3 : Tendsto (fun m : ℕ ↦ slitSum (M * (m + 1)) 1 F t α β ((m : ℝ) + 1)) atTop
      (𝓝 (shiftOperator F t * NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α β)).trace) := by
    refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
    simp only [Function.comp_apply, slitSum, div_eq_inv_mul]
  refine (h3.div (tendsto_trace_one 1 α β M) (trace_exp_pottsMatrix_pos 1 α β M).ne').congr
    fun m ↦ ?_
  exact slitSum_div_pathSum hβ (by positivity) F t

/-- **Local operators in two tori.** -/
theorem HasDecay.abs_gibbsMean_sub_le (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β)
    {M' : ℕ} [NeZero M'] {r n' n : ℕ} (hn : n = n' + r + 1) (hM : 6 * n + 3 ≤ M)
    (hM' : 6 * n + 3 ≤ M') {Y : Finset (Fin d → ℤ)} (hY : ∀ y ∈ Y, ∀ i, (y i).natAbs ≤ r)
    {F₀ : ((Fin d → ℤ) → K) → ℝ} {t₀ : (Fin d → ℤ) → K} (h0 : ∀ s, 0 ≤ F₀ s) (h1 : ∀ s, F₀ s ≤ 1)
    (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') (ht₀ : ∀ y ∉ Y, t₀ y = 1)
    (x₀ : Fin d → ZMod M) (x₀' : Fin d → ZMod M') :
    |gibbsMean α β (placeFun F₀ x₀) (placeShift t₀ x₀) -
      gibbsMean α β (placeFun F₀ x₀') (placeShift t₀ x₀')| ≤
        4 * Y.card * Real.exp (-(c * n')) +
          4 * ((d + 1) * (2 * n + 1) ^ (d + 1)) * (α + β) * Real.exp (-(c * n)) := by
  have hlim := ((tendsto_gibbsMean α hβ (placeFun F₀ x₀) (placeShift t₀ x₀)).sub
    (tendsto_gibbsMean α hβ (placeFun F₀ x₀') (placeShift t₀ x₀'))).abs
  refine le_of_tendsto_of_frequently hlim (Frequently.mono H fun m hm ↦ ?_)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlarge : ∀ (N : ℕ), 6 * n + 3 ≤ N → ∀ k ≤ 3 * n,
      IsLarge N (N * (m + 1)) ((m : ℝ) + 1) (k : ℕ) := fun N hN k hk ↦ by
    have h := isLarge_of_le (R := (k : ℝ)) (n := 3 * n) (Nat.cast_le.2 hk) (m + 1) (M := N)
      (T := N * (m + 1)) (by omega) (by nlinarith)
    push_cast at h
    exact h
  have hpt : ∀ z, slitPoints Y z → pointLen ((m : ℝ) + 1) z + n' ≤ n := fun z hz ↦ by
    have h2 : pointLen ((m : ℝ) + 1) z ≤ r + 1 := by
      refine max_le ?_ ?_
      · have h3 : (univ.sup fun i ↦ (z.1 i).natAbs) ≤ r := Finset.sup_le fun i _ ↦ hY _ hz.1 i
        have h4 : ((univ.sup fun i ↦ (z.1 i).natAbs : ℕ) : ℝ) ≤ r := Nat.cast_le.2 h3
        linarith
      · have h3 : z.2.natAbs ≤ 1 := by rcases hz.2 with h | h <;> rw [h] <;> decide
        have h4 : (z.2.natAbs : ℝ) ≤ 1 := by exact_mod_cast h3
        rw [div_le_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    rw [hn]
    push_cast
    linarith
  exact abs_mean_slitRatio_two_tori_le hα hβ (hlarge M hM _ le_rfl) (hlarge M' hM' _ le_rfl) x₀ x₀'
    hpt (by omega) h0 h1 hF₀ ht₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hm n M _ (hlarge M hM _ (by omega))) (hm n M' _ (hlarge M' hM' _ (by omega)))
    (hm n' M _ (hlarge M hM _ (by omega))) (hm n' M' _ (hlarge M' hM' _ (by omega)))

/-! ### The limit of large tori -/

variable (K d) in
/-- **The means of local operators converge as the torus grows**, uniformly in the place. -/
def HasLocalLimits (α β : ℝ) : Prop :=
  ∀ ⦃Y : Finset (Fin d → ℤ)⦄ ⦃F₀ : ((Fin d → ℤ) → K) → ℝ⦄ ⦃t₀ : (Fin d → ℤ) → K⦄,
    (∀ s, 0 ≤ F₀ s) → (∀ s, F₀ s ≤ 1) → (∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') →
      (∀ y ∉ Y, t₀ y = 1) →
        ∃ z : ℝ, ∀ ε > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ x₀ : Fin d → ZMod M,
          |gibbsMean α β (placeFun F₀ x₀) (placeShift t₀ x₀) - z| ≤ ε

/-- It is sufficient that the means on two large tori are nearly equal. -/
theorem hasLocalLimits_of_two_tori (key : ∀ ⦃Y : Finset (Fin d → ℤ)⦄ ⦃F₀ : ((Fin d → ℤ) → K) → ℝ⦄
    ⦃t₀ : (Fin d → ℤ) → K⦄, (∀ s, 0 ≤ F₀ s) → (∀ s, F₀ s ≤ 1) →
      (∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') → (∀ y ∉ Y, t₀ y = 1) →
        ∀ ε > 0, ∃ M₀ : ℕ, ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
          ∀ (x₀ : Fin d → ZMod M) (x₀' : Fin d → ZMod M'),
            |gibbsMean α β (placeFun F₀ x₀) (placeShift t₀ x₀) -
              gibbsMean α β (placeFun F₀ x₀') (placeShift t₀ x₀')| ≤ ε) :
    HasLocalLimits d K α β := fun Y F₀ t₀ h0 h1 hF₀ ht₀ ↦ by
  have key := key h0 h1 hF₀ ht₀
  -- one sequence of tori
  set u : ℕ → ℝ := fun n ↦ gibbsMean α β (placeFun F₀ (0 : Fin d → ZMod (n + 1)))
    (placeShift t₀ 0) with hu
  have hcau : CauchySeq u := Metric.cauchySeq_iff'.2 fun ε hε ↦ by
    obtain ⟨M₀, h⟩ := key (ε / 2) (half_pos hε)
    refine ⟨M₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (h (n + 1) (M₀ + 1) (by omega) (by omega) 0 0).trans_lt (half_lt_self hε)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, fun ε hε ↦ ?_⟩
  obtain ⟨M₀, h⟩ := key ε hε
  refine ⟨M₀, fun M _ hM x₀ ↦ ?_⟩
  refine le_of_tendsto ((hz.const_sub _).abs) ?_
  filter_upwards [eventually_ge_atTop M₀] with n hn
  exact h M (n + 1) hM (by omega) x₀ 0

/-- **The means converge where the random clusters decay.** -/
theorem HasDecay.hasLocalLimits (H : HasDecay K d α β c) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) :
    HasLocalLimits d K α β := hasLocalLimits_of_two_tori fun Y F₀ t₀ h0 h1 hF₀ ht₀ ε hε ↦ by
  set r : ℕ := Y.sup fun y ↦ univ.sup fun i ↦ (y i).natAbs with hr
  have hY : ∀ y ∈ Y, ∀ i, (y i).natAbs ≤ r := fun y hy i ↦
    (Finset.le_sup (f := fun i ↦ (y i).natAbs) (mem_univ i)).trans
      (Finset.le_sup (f := fun y : Fin d → ℤ ↦ univ.sup fun i ↦ (y i).natAbs) hy)
  have hc2 : c / 2 < c := half_lt_self hc
  have e1 := eventually_mul_pow_le hc2 (4 * Y.card) 0
  have e2 := eventually_mul_pow_le hc2 (4 * ((d + 1) * 3 ^ (d + 1)) * (α + β)) (d + 1)
  have e3 : Tendsto (fun n : ℕ ↦ Real.exp (-(c / 2 * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have e4 := e3.eventually (ge_mem_nhds (half_pos hε))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (e1.and (e2.and e4))
  set n' := n₀ + 1 with hn'
  refine ⟨6 * (n' + r + 1) + 3, fun M M' _ _ hM hM' x₀ x₀' ↦ ?_⟩
  refine (H.abs_gibbsMean_sub_le hα hβ (n := n' + r + 1) rfl hM hM' hY h0 h1 hF₀ ht₀ x₀
    x₀').trans ?_
  obtain ⟨a1, -, a3⟩ := hn₀ n' (by omega)
  obtain ⟨-, b2, b3⟩ := hn₀ (n' + r + 1) (by omega)
  rw [pow_zero, mul_one] at a1
  have h2 : (2 * ((n' + r + 1 : ℕ) : ℝ) + 1) ^ (d + 1) ≤
      3 ^ (d + 1) * ((n' + r + 1 : ℕ) : ℝ) ^ (d + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h3 : (1 : ℝ) ≤ ((n' + r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    linarith
  have h4 : 4 * ((d + 1) * (2 * ((n' + r + 1 : ℕ) : ℝ) + 1) ^ (d + 1)) * (α + β) *
      Real.exp (-(c * (n' + r + 1 : ℕ))) ≤ 4 * ((d + 1) * 3 ^ (d + 1)) * (α + β) *
        ((n' + r + 1 : ℕ) : ℝ) ^ (d + 1) * Real.exp (-(c * (n' + r + 1 : ℕ))) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc 4 * ((d + 1) * (2 * ((n' + r + 1 : ℕ) : ℝ) + 1) ^ (d + 1)) * (α + β)
        ≤ 4 * ((d + 1) * (3 ^ (d + 1) * ((n' + r + 1 : ℕ) : ℝ) ^ (d + 1))) * (α + β) := by
          gcongr
      _ = _ := by ring
  linarith

end LGT.SpaceTime

end
