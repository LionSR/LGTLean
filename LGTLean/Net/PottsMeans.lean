/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeSharpness
import LGTLean.Net.TraceLevels
import LGTLean.Net.WindingClusters

/-!
# Traces of the quantum Potts model where the clusters decay

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`, with
the twists `γ`,

`X_γ = α Σ_e 1{s_{src e} c_e = s_{dst e}} + β Σ_y E_y`, `α, β > 0`,

`E_y` the mean over one spin (`LGT.SpaceTime.pottsMatrix`), and the assumption
`LGT.SpaceTime.HasDecay K d α β c`: the probability of a connection to the distance `n` is at most
`e^{-c n}`, uniformly in infinitely many numbers of time steps.

* `LGT.SpaceTime.HasDecay.mono`: this holds for all smaller `α`, with the same `c`.
* `LGT.SpaceTime.HasDecay.trace_ratio`: `1 - k M^d e^β e^{-c n} ≤ tr e^{k X_γ} / tr e^{k X_1} ≤ 1`
  for all twists, if `4 n + 3 ≤ M, k`.
* `LGT.SpaceTime.HasDecay.mean_sub_le`: the means of `Σ_e 1{s_{src e} = s_{dst e}}` in the states
  `e^{k X_1}` and `e^{k' X_1}` differ by at most `2 d M^d e^{-c n}`, if `4 n + 3 ≤ M, k, k'`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}

/-- **Means of increasing functions increase with the odds.** -/
theorem mean_mono_odds {a a' : E → ℝ} (ha : ∀ e, 0 < a e) (h : ∀ e, a e ≤ a' e)
    {f : Finset E → ℝ} (hf : Monotone f) : mean (weight K a D) f ≤ mean (weight K a' D) f := by
  set l : E → ℝ := fun e ↦ Real.log (a' e / a e) with hl
  have hl0 : ∀ e, 0 ≤ l e := fun e ↦ Real.log_nonneg ((one_le_div (ha e)).2 (h e))
  set b : E → ℝ → ℝ := fun e t ↦ a e * Real.exp (t * l e) with hb
  have hb0 : ∀ t e, 0 < b e t := fun t e ↦ mul_pos (ha e) (Real.exp_pos _)
  have hd : ∀ t e, HasDerivAt (b e) (b e t * l e) t := fun t e ↦ by
    have h1 := (((hasDerivAt_id t).mul_const (l e)).exp).const_mul (a e)
    simpa [hb, mul_assoc] using h1
  have hmono : Monotone fun t ↦ mean (weight K (fun e ↦ b e t) D) f := by
    refine monotone_of_deriv_nonneg
      (fun t ↦ (hasDerivAt_mean K D (hb0 t) (hd t) f).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_mean K D (hb0 t) (hd t) f).deriv]
    refine sum_nonneg fun e _ ↦ mul_nonneg ?_
      (cov_nonneg (isMonotoneWeight_weight _ _ (hb0 t)) hf (monotone_mem e))
    exact div_nonneg (mul_nonneg (hb0 t e).le (hl0 e)) (hb0 t e).le
  have h0 : (fun e ↦ b e 0) = a := funext fun e ↦ by simp [hb]
  have h1 : (fun e ↦ b e 1) = a' := funext fun e ↦ by
    simp only [hb, hl, one_mul]
    rw [Real.exp_log (div_pos ((ha e).trans_le (h e)) (ha e)), mul_div_cancel₀ _ (ha e).ne']
  have h2 := hmono zero_le_one
  beta_reduce at h2
  rwa [h0, h1] at h2

end LGT.RandomCluster

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d M : ℕ} [NeZero M]
  {α β c : ℝ}

/-! ### Decay for given couplings -/

variable (K d) in
/-- **Exponential decay, uniformly in infinitely many numbers of time steps**, for given couplings.
Compare `LGT.SpaceTime.Decays`. -/
def HasDecay (α β c : ℝ) : Prop := ∃ᶠ m : ℕ in atTop, ∀ (n M T : ℕ) [NeZero M] [NeZero T],
  IsLarge M T ((m : ℝ) + 1) (2 * n : ℕ) → ∀ x : Vertex d M T,
    radiusProb K ends (dist ((m : ℝ) + 1)) (odds (Fintype.card K) α β ((m : ℝ) + 1)) n x ≤
      Real.exp (-(c * n))

theorem Decays.exists_hasDecay {t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : Decays K d (Fintype.card K) α β t) :
    ∃ c, 0 < c ∧ HasDecay K d (α * Real.exp t) (β * Real.exp (-t)) c := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, h.mono fun m hm n M T _ _ hL x ↦ ?_⟩
  rw [radiusProb_eq_of_isLarge hq (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _))
    (by positivity) hL hL x 0]
  exact hm n M T hL

/-- **Decay holds for all smaller couplings in space.** -/
theorem HasDecay.mono (hβ : 0 < β) {α' : ℝ} (hα' : 0 < α') (h : α' ≤ α) (H : HasDecay K d α β c) :
    HasDecay K d α' β c := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  refine Frequently.mono H fun m hm n M T _ _ hL x ↦ le_trans ?_ (hm n M T hL x)
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine mean_mono_odds (odds_pos hq hα' hβ hτ) (fun e ↦ ?_) (monotone_reach _ _)
  unfold odds
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right h hτ.le

/-! ### The matrices -/

/-- The bonds with the twists `γ`. -/
def bondMatrix (γ : Fin d → K) : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ :=
  bondSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ)

/-- **The Potts model** with the twists `γ`. -/
def pottsMatrix (γ : Fin d → K) (α β : ℝ) :
    Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ :=
  α • bondMatrix γ + β • siteSum (Fin d → ZMod M) K

theorem isHermitian_bondMatrix (γ : Fin d → K) : (bondMatrix (M := M) γ).IsHermitian :=
  isHermitian_diagonal _

theorem isHermitian_siteSum : (siteSum (Fin d → ZMod M) K).IsHermitian := by
  ext s s'
  simp only [siteSum, conjTranspose_apply, of_apply, star_trivial]
  exact sum_congr rfl fun v _ ↦ by simp only [eq_comm]

theorem isHermitian_pottsMatrix (γ : Fin d → K) (α β : ℝ) :
    (pottsMatrix (M := M) γ α β).IsHermitian :=
  ((isHermitian_bondMatrix γ).smul (IsSelfAdjoint.all α)).add
    (isHermitian_siteSum.smul (IsSelfAdjoint.all β))

theorem trace_exp_pottsMatrix_pos (γ : Fin d → K) (α β k : ℝ) :
    0 < (NormedSpace.exp (k • pottsMatrix (M := M) γ α β)).trace :=
  Matrix.IsHermitian.trace_exp_pos ((isHermitian_pottsMatrix γ α β).smul (IsSelfAdjoint.all k))

/-! ### The limits -/

/-- The sum over the spins in space and time, without an observable. -/
theorem tendsto_trace_one (γ : Fin d → K) (α β : ℝ) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ)
      (k * (m + 1)) (fun _ ↦ 1) (α / ((m : ℝ) + 1)) (β / ((m : ℝ) + 1))) atTop
        (𝓝 (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace) := by
  have h := tendsto_trace (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ)
    (fun _ ↦ 1) α β k
  rwa [diagonal_one, one_mul] at h

theorem sum_clusterWeight_pos (hα : 0 < α) (hβ : 0 < β) {τ : ℝ} (hτ : 0 < τ) (T : ℕ) [NeZero T] :
    0 < ∑ O : Finset (Bond d M T), clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O :=
  sum_pos (fun O _ ↦ clusterWeight_pos
    (odds_pos (Nat.cast_pos.2 Fintype.card_pos) hα hβ hτ) ∅ O) univ_nonempty

theorem isCompatible_one {T : ℕ} [NeZero T] (O : Finset (Bond d M T)) :
    IsCompatible (1 : Fin d → K) O := ⟨1, isTwisted_one.2 (Subgroup.one_mem _)⟩

open scoped Classical in
/-- **The ratio of the traces** is the limit of a probability. -/
theorem tendsto_ratio (γ : Fin d → K) (α : ℝ) (hβ : 0 < β) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ mean (clusterWeight K ends
      (odds (d := d) (M := M) (T := k * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        fun O ↦ if IsCompatible γ O then 1 else 0) atTop
      (𝓝 ((NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace /
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace)) := by
  refine ((tendsto_trace_one γ α β k).div (tendsto_trace_one 1 α β k)
    (trace_exp_pottsMatrix_pos 1 α β k).ne').congr fun m ↦ ?_
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  rw [Pi.div_apply, pathSum_twist γ hβ hτ, pathSum_twist 1 hβ hτ, mul_div_mul_left _ _
    (by positivity), mean]
  simp only [isCompatible_one, ite_true, one_mul]

/-- The mean of the bonds is the limit of a sum of probabilities. -/
theorem tendsto_mean (hα : 0 < α) (hβ : 0 < β) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ ∑ e : (Fin d → ZMod M) × Fin d, ((Fintype.card K : ℝ)⁻¹ +
      (1 - (Fintype.card K : ℝ)⁻¹) * joinedProb K d M (k * (m + 1)) (Fintype.card K) α β
        ((m : ℝ) + 1) (some e.2) (e.1, 0))) atTop
      (𝓝 ((bondMatrix (M := M) (1 : Fin d → K) *
        NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace)) := by
  have h1 : (bondMatrix (M := M) (1 : Fin d → K) *
      NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace =
        ∑ e, (diagonal (bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
          (spaceTwist (1 : Fin d → K)) e) *
            NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace := by
    rw [← trace_sum, ← sum_mul]
    congr 2
    ext s s'
    simp only [bondMatrix, bondSum, Matrix.sum_apply, diagonal_apply]
    split_ifs <;> simp
  rw [h1, sum_div]
  refine tendsto_finsetSum _ fun e _ ↦ ?_
  refine ((tendsto_trace (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
    (spaceTwist (1 : Fin d → K)) (bondInd _ _ _ e) α β k).div (tendsto_trace_one 1 α β k)
      (trace_exp_pottsMatrix_pos 1 α β k).ne').congr fun m ↦ ?_
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have h2 : 0 < pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
      (spaceTwist (1 : Fin d → K)) (k * (m + 1)) (fun _ ↦ 1) (α / ((m : ℝ) + 1))
        (β / ((m : ℝ) + 1)) := by
    classical
    rw [pathSum_twist 1 hβ hτ]
    simp only [isCompatible_one, ite_true, one_mul]
    exact mul_pos (by positivity) (sum_clusterWeight_pos hα hβ hτ _)
  obtain ⟨y, i⟩ := e
  rw [Pi.div_apply, pathSum_bond hα hβ hτ, mul_div_cancel_right₀ _ h2.ne']

/-! ### The estimates -/

theorem isLarge_time {n k m : ℕ} (hM : 4 * n + 3 ≤ M) (hk : 4 * n + 3 ≤ k) :
    IsLarge M (k * (m + 1)) ((m : ℝ) + 1) (2 * n : ℕ) := by
  have h := isLarge_of_le (R := (2 * n : ℕ)) (n := 2 * n) le_rfl (m + 1) (M := M)
    (T := k * (m + 1)) (by omega) (by nlinarith)
  push_cast at h ⊢
  exact h

/-- **All twists have nearly the same trace.** -/
theorem HasDecay.trace_ratio (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β) (γ : Fin d → K)
    {n k : ℕ} (hM : 4 * n + 3 ≤ M) (hk : 4 * n + 3 ≤ k) :
    1 - M ^ d * k * (Real.exp β * Real.exp (-(c * n))) ≤
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace /
          (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace ∧
      (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace /
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace ≤ 1 := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hlim := tendsto_ratio (M := M) γ α hβ k
  constructor
  · refine ge_of_tendsto_of_frequently hlim (Frequently.mono H fun m hm ↦ ?_)
    have h1 := not_isCompatible_le (M := M) (k := k) (r := m + 1) γ hα hβ (Nat.succ_pos m) (n := n)
      (by omega) (θ := Real.exp (-(c * n))) (by
        have := fun x ↦ hm n M (k * (m + 1)) (isLarge_time hM hk) x
        push_cast at this ⊢
        exact this)
    have hpos := clusterWeight_pos (G := K) (S := ends) (odds_pos (d := d) (M := M)
      (T := k * (m + 1)) hq hα hβ (show (0 : ℝ) < (m : ℝ) + 1 by positivity)) ∅
    have hZ := sum_clusterWeight_pos (K := K) (d := d) (M := M) hα hβ
      (show (0 : ℝ) < (m : ℝ) + 1 by positivity) (k * (m + 1))
    push_cast at h1
    have h2 : mean (clusterWeight K ends (odds (d := d) (M := M) (T := k * (m + 1))
        (Fintype.card K) α β ((m : ℝ) + 1)) ∅) (fun O ↦ if IsCompatible γ O then 1 else 0) =
          1 - mean (clusterWeight K ends (odds (d := d) (M := M) (T := k * (m + 1))
            (Fintype.card K) α β ((m : ℝ) + 1)) ∅) fun O ↦ if IsCompatible γ O then 0 else 1 := by
      rw [eq_sub_iff_add_eq, mean, mean, ← add_div, ← sum_add_distrib, div_eq_one_iff_eq hZ.ne']
      refine sum_congr rfl fun O _ ↦ ?_
      split_ifs <;> ring
    rw [h2]
    linarith
  · refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    exact (mean_mem_Icc (clusterWeight_pos (odds_pos hq hα hβ (by positivity)) ∅)
      (fun O ↦ by split_ifs <;> norm_num) fun O ↦ by split_ifs <;> norm_num).2

/-- **The mean of the bonds** depends little on the time. -/
theorem HasDecay.mean_sub_le (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β) {n k k' : ℕ}
    (hn : 1 ≤ n) (hM : 4 * n + 3 ≤ M) (hk : 4 * n + 3 ≤ k) (hk' : 4 * n + 3 ≤ k') :
    (bondMatrix (M := M) (1 : Fin d → K) *
        NormedSpace.exp ((k' : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k' : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace ≤
      (bondMatrix (M := M) (1 : Fin d → K) *
        NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace +
        M ^ d * d * (2 * Real.exp (-(c * n))) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero k' := ⟨by omega⟩
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hq1 : (Fintype.card K : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.2 Fintype.card_pos)
  have hq0 : 0 < (Fintype.card K : ℝ)⁻¹ := inv_pos.2 hq
  have hlim := (tendsto_mean (K := K) (d := d) (M := M) hα hβ k').sub
    (tendsto_mean (K := K) (d := d) (M := M) hα hβ k)
  rw [← sub_le_iff_le_add']
  refine le_of_tendsto_of_frequently hlim (Frequently.mono H fun m hm ↦ ?_)
  rw [← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (2 * Real.exp (-(c * n))) fun e _ ↦ ?_).trans (le_of_eq ?_)
  · have h1 := joinedProb_le (G := K) (d := d) hq hα hβ (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      hn (isLarge_time (M := M) (m := m) hM hk) (isLarge_time (M := M) (m := m) hM hk') (some e.2)
        (e.1, 0) (e.1, 0)
    have h2 := hm n M (k * (m + 1)) (isLarge_time hM hk) (e.1, 0)
    have h3 : joinedProb K d M (k' * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1) (some e.2)
        (e.1, 0) - joinedProb K d M (k * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1) (some e.2)
        (e.1, 0) ≤
          2 * Real.exp (-(c * n)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hq1)
    have h5 : 0 ≤ (Fintype.card K : ℝ)⁻¹ * (2 * Real.exp (-(c * n))) := by positivity
    linarith
  · rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

end LGT.SpaceTime

end
