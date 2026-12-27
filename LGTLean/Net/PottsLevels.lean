/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsMeans

/-!
# One level and a gap for every twist where the clusters decay

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d` with
the twists `γ`, `X_γ = α Σ_e 1{s_{src e} c_e = s_{dst e}} + β Σ_y E_y`, `α, β > 0`
(`LGT.SpaceTime.pottsMatrix`), if the random clusters decay exponentially
(`LGT.SpaceTime.HasDecay`).

* `LGT.PottsTrace.trace_exp_siteSum`: `tr e^{k β Σ_y E_y} = (q - 1 + e^{k β})^{M^d}`.
* `LGT.SpaceTime.HasDecay.exists_levels`: **there are `Δ > 0`, `c' > 0` and `M₀` such that for every
  `M ≥ M₀` and every twist `X_γ` has one eigenvalue `λ_0` within `e^{-c' M}` of a number `E` that
  does not depend on the twist, all others are at most `E - Δ`, and the sum of `e^{M (λ_i - λ_0)}`
  over the others is at most `e^{-c' M}`.** The numbers `Δ`, `c'` and `M₀` can be
  chosen for all smaller `α` at the same time.

*Proof.* The traces at the times `M`, `2M` and `3M` of the model without the first term are nearly
those of one level. The mean of the first term depends little on the time, for all smaller `α` too,
so this remains true (`LGT.TraceSpectrum.exists_levels_of_mean`). The traces with a twist are nearly
the same.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.PottsTrace

/-! ### The model without the bonds -/

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- The product of `1{s_y = s'_y} + x/q` over the vertices. -/
def siteKernel (X K : Type*) [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] (x : ℝ) :
    Matrix (X → K) (X → K) ℝ :=
  .of fun s s' ↦ ∏ v, ((if s v = s' v then 1 else 0) + x / Fintype.card K)

variable [Nonempty K]

theorem siteKernel_mul (x y : ℝ) :
    siteKernel X K x * siteKernel X K y = siteKernel X K (x + y + x * y) := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext s s'
  simp only [Matrix.mul_apply, siteKernel, of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun v (b : K) ↦ ((if s v = b then (1 : ℝ) else 0) + x / Fintype.card K) *
    ((if b = s' v then 1 else 0) + y / Fintype.card K)]
  refine prod_congr rfl fun v _ ↦ ?_
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem siteKernel_zero : siteKernel X K 0 = 1 := by
  ext s s'
  simp only [siteKernel, of_apply, zero_div, add_zero]
  by_cases h : s = s'
  · subst h
    simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h, prod_eq_zero (mem_univ v) (ite_eq_right hv)]

theorem siteKernel_pow (x : ℝ) (n : ℕ) :
    siteKernel X K x ^ n = siteKernel X K ((1 + x) ^ n - 1) := by
  induction n with
  | zero => simp [siteKernel_zero]
  | succ n ih =>
    rw [pow_succ, ih, siteKernel_mul]
    congr 1
    ring

theorem trace_siteKernel (x : ℝ) :
    (siteKernel X K x).trace = (Fintype.card K + x) ^ Fintype.card X := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [trace, diag_apply, siteKernel, of_apply, ite_true, prod_const, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_fun]
  push_cast
  rw [← mul_pow]
  congr 1
  field_simp

/-- **The trace without the bonds.** -/
theorem trace_exp_siteSum {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] (β : ℝ) (k : ℕ) :
    (NormedSpace.exp ((k : ℝ) • (β • siteSum X K))).trace =
      (Fintype.card K - 1 + Real.exp (k * β)) ^ Fintype.card X := by
  have h1 : HasDerivAt (fun t ↦ siteKernel X K (t * β)) (β • siteSum X K) 0 := by
    have h := hasDerivAt_stepMatrix (X := X) (K := K) (F := Empty) Empty.elim Empty.elim Empty.elim
      0 β
    have h2 : (fun t : ℝ ↦ stepMatrix (X := X) (K := K) (F := Empty) Empty.elim Empty.elim
        Empty.elim (t * 0) (t * β)) = fun t ↦ siteKernel X K (t * β) := by
      funext t
      ext s s'
      simp [stepMatrix, siteKernel]
    rw [h2, zero_smul, zero_add] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t * β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add 1
  have h3 := tendsto_pow_exp (by simp [siteKernel_zero]) h1 k
  have h4 := tendsto_pow_exp (𝔸 := ℝ) (F := fun t ↦ 1 + t * β) (by simp) h2 k
  have h5 : Continuous fun M : Matrix (X → K) (X → K) ℝ ↦ M.trace := continuous_id.matrix_trace
  refine tendsto_nhds_unique ((h5.tendsto _).comp h3) ?_
  have h6 := ((h4.const_add ((Fintype.card K : ℝ) - 1)).pow (Fintype.card X))
  rw [← Real.exp_eq_exp_ℝ, smul_eq_mul] at h6
  refine h6.congr fun m ↦ ?_
  simp only [Function.comp_apply, siteKernel_pow, trace_siteKernel]
  congr 1
  ring

end LGT.PottsTrace

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d M : ℕ} [NeZero M]
  {α β c : ℝ}

/-- The number of the vertices of space. -/
theorem card_space : Fintype.card (Fin d → ZMod M) = M ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem pottsMatrix_one_eq (α β : ℝ) : pottsMatrix (M := M) (1 : Fin d → K) α β =
    β • siteSum (Fin d → ZMod M) K + α • bondMatrix 1 := add_comm _ _

/-- The traces without the bonds are nearly those of one level. -/
theorem abs_sum_exp_siteSum_sub_one_le (hβ : 0 < β)
    (hA : (β • siteSum (Fin d → ZMod M) K).IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    |∑ i, Real.exp (k * (M : ℝ) * (hA.eigenvalues i - β * M ^ d)) - ((1 : ℕ) : ℝ)| ≤
      Real.exp (M ^ d * (Fintype.card K * Real.exp (-(M * β)))) - 1 := by
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : ∑ i, Real.exp (k * (M : ℝ) * (hA.eigenvalues i - β * M ^ d)) =
      (1 + (Fintype.card K - 1) * Real.exp (-(k * M * β))) ^ (M ^ d) := by
    have h2 := trace_exp_siteSum (X := Fin d → ZMod M) (K := K) β (k * M)
    rw [hA.trace_exp_smul, card_space] at h2
    push_cast at h2
    have h3 : ∑ i, Real.exp (k * (M : ℝ) * (hA.eigenvalues i - β * M ^ d)) =
        Real.exp (-(k * M * β)) ^ (M ^ d) * ∑ i, Real.exp (k * (M : ℝ) * hA.eigenvalues i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h3, h2, ← mul_pow]
    congr 1
    rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  have h2 : Real.exp (-(k * M * β)) ≤ Real.exp (-(M * β)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    have h4 : (0 : ℝ) ≤ M * β := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_left h4 h3
  have h3 : 0 ≤ (Fintype.card K - 1) * Real.exp (-(k * M * β)) :=
    mul_nonneg (sub_nonneg.2 hq) (Real.exp_pos _).le
  rw [h1, Nat.cast_one, abs_of_nonneg (sub_nonneg.2 (one_le_pow₀ (by linarith)))]
  refine sub_le_sub_right ?_ 1
  have h4 : 1 + (Fintype.card K - 1) * Real.exp (-(k * M * β)) ≤
      Real.exp (Fintype.card K * Real.exp (-(M * β))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h5 := mul_le_mul (sub_le_self (Fintype.card K : ℝ) zero_le_one) h2 (Real.exp_pos _).le
      (Nat.cast_nonneg _)
    linarith
  refine (pow_le_pow_left₀ (by linarith) h4 _).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]
  push_cast
  rfl

/-- **The mean of the bonds depends little on the time**, for all smaller couplings. -/
theorem HasDecay.abs_perturbedMean_sub_le (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β)
    {n k : ℕ} (hn : 1 ≤ n) (hM : 4 * n + 3 ≤ M) (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ Set.Icc 0 α) :
    |TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K) (bondMatrix 1) (k * (M : ℝ)) s -
      TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K) (bondMatrix 1) M s| ≤
        M ^ d * d * (2 * Real.exp (-(c * n))) := by
  have hkM : 4 * n + 3 ≤ k * M := hM.trans (Nat.le_mul_of_pos_left M hk)
  -- positive couplings
  have key : ∀ s ∈ Set.Ioc 0 α,
      |TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K) (bondMatrix 1) (k * (M : ℝ)) s -
        TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K) (bondMatrix 1) M s| ≤
          M ^ d * d * (2 * Real.exp (-(c * n))) := fun s hs ↦ by
    have H' := H.mono hβ hs.1 hs.2
    have h1 := H'.mean_sub_le hs.1 hβ hn hM hkM hM
    have h2 := H'.mean_sub_le hs.1 hβ hn hM hM hkM
    push_cast at h1 h2
    rw [TraceSpectrum.perturbedMean, TraceSpectrum.perturbedMean, ← pottsMatrix_one_eq, abs_le]
    constructor <;> linarith
  rcases hs.1.eq_or_lt with rfl | hs0
  · -- the limit of small couplings
    have hcont : ∀ u : ℝ, Continuous fun s : ℝ ↦ TraceSpectrum.perturbedMean
        (β • siteSum (Fin d → ZMod M) K) (bondMatrix (M := M) (1 : Fin d → K)) u s := fun u ↦ by
      have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp
          (u • (β • siteSum (Fin d → ZMod M) K + s • bondMatrix (M := M) (1 : Fin d → K))) := by
        let _ : NormedAlgebra ℚ (Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ) :=
          NormedAlgebra.restrictScalars ℚ ℝ _
        exact NormedSpace.exp_continuous.comp (by fun_prop)
      refine Continuous.div (continuous_const.matrix_mul h1).matrix_trace h1.matrix_trace
        fun s ↦ ?_
      rw [← pottsMatrix_one_eq]
      exact (trace_exp_pottsMatrix_pos 1 s β u).ne'
    have hlim : Tendsto (fun s : ℝ ↦
        |TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K) (bondMatrix (1 : Fin d → K))
          (k * (M : ℝ)) s - TraceSpectrum.perturbedMean (β • siteSum (Fin d → ZMod M) K)
            (bondMatrix 1) M s|) (𝓝[>] 0) (𝓝 _) :=
      (((hcont _).sub (hcont _)).abs.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hα] with s hs
    exact key s hs
  · exact key s ⟨hs0, hs.2⟩

/-- One level for every twist, for given `M`. -/
theorem HasDecay.exists_level_aux (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) (hM : 4 * n + 3 ≤ M) {δ δ₁ D : ℝ} (hD : D ≤ 1 / 100)
    (h0 : Real.exp (M ^ d * (Fintype.card K * Real.exp (-(M * β)))) - 1 ≤ δ)
    (h1 : δ + (1 + δ) * (Real.exp (3 * M * α * (M ^ d * d * (2 * Real.exp (-(c * n))))) - 1) ≤ δ₁)
    (h2 : δ₁ + (1 + δ₁) * (M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n)))) ≤ D) :
    ∃ Λ : ℝ, ∀ γ : Fin d → K, ∃ i₀,
      (1 - Real.exp (M * (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i₀ - Λ)) ^ 2 ≤ 8 * D ∧
        (∀ i ≠ i₀, Real.exp (M * (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i - Λ) ≤
          16 * D) ∧
        ∑ i ∈ univ.erase i₀, Real.exp (M * (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i -
          Λ) ≤ D +
            (1 - Real.exp (M * (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i₀ - Λ)) := by
  classical
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hA : (β • siteSum (Fin d → ZMod M) K).IsHermitian :=
    isHermitian_siteSum.smul (IsSelfAdjoint.all β)
  have hB := isHermitian_bondMatrix (M := M) (1 : Fin d → K)
  have hρ : 0 ≤ M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n))) := by positivity
  have hδ : 0 ≤ δ := le_trans (sub_nonneg.2 (Real.one_le_exp (by positivity))) h0
  have hδ₁ : 0 ≤ δ₁ := by
    refine le_trans (add_nonneg hδ (mul_nonneg (by linarith)
      (sub_nonneg.2 (Real.one_le_exp ?_)))) h1
    positivity
  have h3 : δ₁ ≤ D := le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hρ)) h2
  obtain ⟨Λ, -, -, -, -, hpow⟩ := TraceSpectrum.exists_levels_of_mean hA hB (T := M) (x := α)
    (ε := M ^ d * d * (2 * Real.exp (-(c * n)))) (Λ := β * M ^ d) (δ := δ) (δ' := δ₁) (m := 1)
    hM0.le hα.le (by positivity)
    (fun k hk _ ↦ (abs_sum_exp_siteSum_sub_one_le hβ hA hk).trans h0)
    (fun k hk _ s hs ↦ H.abs_perturbedMean_sub_le hα hβ hn hM hk hs)
    (by rw [Nat.cast_one]; exact h1) (h3.trans hD)
  refine ⟨Λ, fun γ ↦ ?_⟩
  set y : ((Fin d → ZMod M) → K) → ℝ := fun i ↦
    Real.exp (M * (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i - Λ) with hy
  -- power sums as traces
  have htr : ∀ {X : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ} (hX : X.IsHermitian)
      (k : ℕ), ∑ i, Real.exp (M * hX.eigenvalues i - Λ) ^ k =
        Real.exp (-(k * Λ)) * (NormedSpace.exp ((k * (M : ℝ)) • X)).trace := fun hX k ↦ by
    rw [hX.trace_exp_smul, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have hsum : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |∑ i, y i ^ k - ((1 : ℕ) : ℝ)| ≤ D := fun k hk hk3 ↦ by
    have h4 := hpow k hk hk3
    rw [htr, ← pottsMatrix_one_eq, Nat.cast_one] at h4
    have hkM : 4 * n + 3 ≤ k * M := hM.trans (Nat.le_mul_of_pos_left M hk)
    obtain ⟨h5, h6⟩ := H.trace_ratio hα hβ γ hM hkM
    push_cast at h5 h6
    have hpos := trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α β (k * M)
    set Z := (NormedSpace.exp ((k * (M : ℝ)) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace
    set Zγ := (NormedSpace.exp ((k * (M : ℝ)) • pottsMatrix (M := M) γ α β)).trace with hZγ
    set P := Real.exp (-(k * Λ)) * Z with hP
    have hP0 : 0 ≤ P := mul_nonneg (Real.exp_pos _).le hpos.le
    have h7 : ∑ i, y i ^ k = P * (Zγ / Z) := by
      rw [hy, htr, ← hZγ, hP]
      field_simp
    have h8 : (M : ℝ) ^ d * (k * M) * (Real.exp β * Real.exp (-(c * n))) ≤
        M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n))) := by
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      gcongr
    rw [abs_le] at h4
    have h9 : 1 - Zγ / Z ≤ M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n))) := by linarith
    have h10 : P * (1 - Zγ / Z) ≤
        (1 + δ₁) * (M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n)))) :=
      (mul_le_mul_of_nonneg_left h9 hP0).trans (mul_le_mul_of_nonneg_right (by linarith) hρ)
    have h11 : 0 ≤ P * (1 - Zγ / Z) := mul_nonneg hP0 (sub_nonneg.2 h6)
    rw [h7, Nat.cast_one, abs_le]
    constructor <;> linarith
  obtain ⟨S, hS, h4, h5⟩ := TraceSpectrum.exists_card_eq_of_powerSums
    (fun i ↦ (Real.exp_pos _).le : ∀ i, 0 ≤ y i) hD hsum
  obtain ⟨i₀, rfl⟩ := card_eq_one.1 hS
  refine ⟨i₀, h4 i₀ (mem_singleton_self i₀), fun i hi ↦ h5 i (notMem_singleton.2 hi), ?_⟩
  have h6 := (abs_le.1 (hsum 1 le_rfl (by norm_num))).2
  simp only [pow_one, Nat.cast_one] at h6
  rw [← add_sum_erase univ y (mem_univ i₀)] at h6
  linarith

/-- Powers against exponentials. -/
theorem eventually_mul_pow_le {b b' : ℝ} (hb : b < b') (C : ℝ) (p : ℕ) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ p * Real.exp (-(b' * M)) ≤ Real.exp (-(b * M)) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ p * Real.exp (-(b' - b) * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (b' - b) (sub_pos.2 hb)
  have h2 := (h1.const_mul C).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds zero_lt_one)] with M hM
  simp only [Function.comp_apply] at hM
  have h3 : Real.exp (-(b' * M)) = Real.exp (-(b' - b) * M) * Real.exp (-(b * M)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, ← mul_assoc, mul_assoc C]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hM

/-- **One level and a gap for every twist.** See the module docstring. -/
theorem HasDecay.exists_levels (H : HasDecay K d α β c) (hc : 0 < c) (hβ : 0 < β) :
    ∃ Δ c' : ℝ, 0 < Δ ∧ 0 < c' ∧ ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ a ∈ Set.Ioc 0 α,
      ∃ E : ℝ, ∀ γ : Fin d → K, ∃ i₀,
        |(isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i₀ - E| ≤ Real.exp (-(c' * M)) ∧
          (∀ i ≠ i₀, (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i ≤ E - Δ) ∧
          ∑ i ∈ univ.erase i₀, Real.exp (M *
            ((isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i -
              (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i₀)) ≤ Real.exp (-(c' * M)) := by
  set b := min (c / 8) β / 2 with hb
  have hm : 0 < min (c / 8) β := lt_min (by positivity) hβ
  have hb0 : 0 < b := by positivity
  have hb1 : b < c / 8 := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hb2 : b < β := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  refine ⟨b / 2, b / 4, by positivity, by positivity, ?_⟩
  -- the errors are small
  have e1 := eventually_mul_pow_le hb2 (Fintype.card K : ℝ) d
  have e2 := eventually_mul_pow_le hb1 (3 * |α| * d * 2 * Real.exp c) (d + 1)
  have e3 := eventually_mul_pow_le hb1 (3 * Real.exp β * Real.exp c) (d + 1)
  have e4 := eventually_mul_pow_le hb0 1700 0
  have e5 := eventually_mul_pow_le (show b / 4 < b / 2 by linarith) 60 0
  have e6 := eventually_mul_pow_le (show b / 2 < b by linarith) 272 0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  refine ⟨max M₀ 8, fun M _ hM a ha ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM₀ M ((le_max_left _ _).trans hM)
  have hM8 : 8 ≤ M := (le_max_right _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at h4 h5 h6
  set y := Real.exp (-(b * M)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 / 1700 := by linarith
  set n := M / 8 with hn
  have hcn : Real.exp (-(c * n)) ≤ Real.exp c * Real.exp (-(c / 8 * M)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h7 : (M : ℝ) ≤ 8 * n + 8 := by exact_mod_cast (by omega : M ≤ 8 * n + 8)
    nlinarith
  have hexp : ∀ x, 0 ≤ x → x ≤ y → Real.exp x - 1 ≤ 2 * y := fun x hx hxy ↦ by
    have h7 := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx]; linarith)
    rw [abs_of_nonneg hx] at h7
    linarith [le_abs_self (Real.exp x - 1)]
  have ha1 : a ≤ |α| := ha.2.trans (le_abs_self α)
  obtain ⟨Λ, hΛ⟩ := (H.mono hβ ha.1 ha.2).exists_level_aux (M := M) ha.1 hβ (n := n) (by omega)
    (by omega) (δ := 2 * y) (δ₁ := 8 * y) (D := 17 * y) (by linarith) (by
      refine hexp _ (by positivity) (le_trans (le_of_eq ?_) h1)
      rw [mul_comm (M : ℝ) β]
      ring) (by
      have h7 : Real.exp (3 * M * a * (M ^ d * d * (2 * Real.exp (-(c * n))))) - 1 ≤ 2 * y := by
        refine hexp _ (by have := ha.1.le; positivity) (le_trans ?_ h2)
        calc 3 * M * a * (M ^ d * d * (2 * Real.exp (-(c * n))))
            ≤ 3 * M * |α| * (M ^ d * d * (2 * (Real.exp c * Real.exp (-(c / 8 * M))))) := by
              gcongr
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 1 + 2 * y by linarith)]) (by
      have h7 : M ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n))) ≤ y := by
        refine le_trans ?_ h3
        calc (M : ℝ) ^ d * (3 * M) * (Real.exp β * Real.exp (-(c * n)))
            ≤ M ^ d * (3 * M) * (Real.exp β * (Real.exp c * Real.exp (-(c / 8 * M)))) := by gcongr
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 1 + 8 * y by linarith)])
  have hM0 : (0 : ℝ) < M := by linarith
  refine ⟨Λ / M, fun γ ↦ ?_⟩
  obtain ⟨i₀, h7, h8, h8'⟩ := hΛ γ
  refine ⟨i₀, ?_⟩
  rw [← and_assoc, and_right_comm]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · -- the lowest level
    set x := M * (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i₀ - Λ with hx
    set w := Real.exp (-(b / 2 * M)) with hw
    have hw2 : w ^ 2 = y := by
      rw [hw, hy, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hw0 : 0 < w := Real.exp_pos _
    have h9 : |1 - Real.exp x| ≤ 12 * w := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hw2]
      linarith
    have hw1 : 12 * w ≤ 1 / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [mul_pow, hw2]
      linarith
    have h10 : |x| ≤ 2 * (12 * w) := by
      rw [abs_le] at h9 ⊢
      constructor
      · have h11 := Real.one_sub_inv_le_log_of_pos (Real.exp_pos x)
        rw [Real.log_exp] at h11
        have h12 : (Real.exp x)⁻¹ ≤ 1 + 2 * (12 * w) := by
          rw [inv_le_comm₀ (Real.exp_pos x) (by positivity)]
          refine le_trans ?_ (show 1 - 12 * w ≤ Real.exp x by linarith)
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith
        linarith
      · linarith [Real.add_one_le_exp x]
    have h11 : (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i₀ - Λ / M = x / M := by
      rw [hx]
      field_simp
    constructor
    · rw [h11, abs_div, abs_of_pos hM0]
      refine (div_le_self (abs_nonneg x) hM1).trans (h10.trans ?_)
      linarith
    · -- the sum of the others
      rw [abs_le] at h9
      have h12 : ∀ i, Real.exp (M * ((isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i -
          (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i₀)) = (Real.exp x)⁻¹ *
            Real.exp (M * (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i - Λ) := fun i ↦ by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        rw [hx]
        ring
      simp only [h12, ← mul_sum]
      rw [inv_mul_le_iff₀ (Real.exp_pos x)]
      have hyw : y ≤ w := by
        rw [← hw2, sq]
        exact mul_le_of_le_one_left hw0.le (by linarith)
      have h13 : 1 / 2 ≤ Real.exp x := by linarith
      refine h8'.trans ?_
      have h14 := mul_le_mul_of_nonneg_right h13 (Real.exp_pos (-(b / 4 * M))).le
      linarith
  · -- the others
    have h9 := (h8 i hi).trans (show 16 * (17 * y) ≤ Real.exp (-(b / 2 * M)) by linarith)
    rw [Real.exp_le_exp] at h9
    have h10 : (isHermitian_pottsMatrix (M := M) γ a β).eigenvalues i * M ≤
        (Λ / M - b / 2) * M := by
      rw [sub_mul, div_mul_cancel₀ _ hM0.ne']
      linarith
    exact le_of_mul_le_mul_right h10 hM0

end LGT.SpaceTime

end
