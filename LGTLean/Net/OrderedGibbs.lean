/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.OrderedInvariantLevel
import LGTLean.Net.OrderedLocalLimits

/-!
# Local operators in the invariant ground state on the ordered side

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
`d ≥ 1`, on the side where chains of bad cells decay with a free boundary
(`LGT.SpaceTime.BadDecays`). There are `q` nearly equal largest eigenvalues of `X`, and one of them
belongs to an invariant function `φ` (`LGTLean/Net/OrderedInvariantLevel.lean`).

* `LGT.PottsTrace.abs_trace_shiftOperator_sub_le`: for a normalized invariant eigenvector `φ` with
  the eigenvalue `x`, the mean of a local operator in `φ` and in the invariant part of the state
  `e^{k X}` differ by at most `tr (P e^{k X}) / (q e^{k x}) - 1`, `P` the sum of the global
  translations.
* `LGT.SpaceTime.BadDecays.exists_gibbsMean_mul_le`: the mean of a local operator times a global
  translation by `k ≠ 1` in the state `e^{M X}` tends to zero.
* `LGT.SpaceTime.BadDecays.exists_abs_gibbsMean_sub_le`: **the mean of a local operator in `φ` and
  in the state `e^{M X}` differ by a number that tends to zero as `M → ∞`**, uniformly in the
  operator, if it belongs to a box of a fixed size.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains
  LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.PottsTrace

variable {X K : Type*} [Fintype X] [DecidableEq X] [CommGroup K] [Fintype K] [DecidableEq K]

/-- The mean of an operator with `0 ≤ F ≤ 1` for a matrix `B Bᵀ`. -/
theorem abs_trace_shiftOperator_mul_le {F : (X → K) → ℝ} (h0 : ∀ s, 0 ≤ F s) (h1 : ∀ s, F s ≤ 1)
    (t : X → K) (B : Matrix (X → K) (X → K) ℝ) :
    |(shiftOperator F t * (B * Bᵀ)).trace| ≤ (B * Bᵀ).trace := by
  have h2 : ∀ x y, |(B * Bᵀ) x y| ≤ ((B * Bᵀ) x x + (B * Bᵀ) y y) / 2 := fun x y ↦ by
    simp only [Matrix.mul_apply, transpose_apply]
    rw [← sum_add_distrib, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B x j - B y j), sq_nonneg (B x j + B y j)]
  have h3 : ∑ x, (B * Bᵀ) (x * t) (x * t) = (B * Bᵀ).trace :=
    Equiv.sum_comp (Equiv.mulRight t) fun x ↦ (B * Bᵀ) x x
  rw [trace_shiftOperator_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ ?_).trans (le_of_eq
    (show ∑ x, ((B * Bᵀ) x x + (B * Bᵀ) (x * t) (x * t)) / 2 = _ by
      rw [← sum_div, sum_add_distrib, h3]
      change ((B * Bᵀ).trace + _) / 2 = _
      ring)))
  rw [abs_mul, abs_of_nonneg (h0 x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h1 x)).trans (h2 x (x * t))

variable {H P : Matrix (X → K) (X → K) ℝ} {q x : ℝ} {φ : (X → K) → ℝ}

/-- **A normalized eigenvector and the invariant part of `e^{k H}`.** See the module docstring. -/
theorem abs_trace_shiftOperator_sub_le (hH : H.IsHermitian) (hP : P.IsHermitian)
    (hP2 : P * P = q • P) (hq : 0 < q) (hHP : H * P = P * H) (hφ : φ ⬝ᵥ φ = 1)
    (hPφ : P *ᵥ φ = q • φ) (hHφ : H *ᵥ φ = x • φ) (k : ℝ) {F : (X → K) → ℝ}
    (h0 : ∀ s, 0 ≤ F s) (h1 : ∀ s, F s ≤ 1) (t : X → K) :
    |(shiftOperator F t * (P * NormedSpace.exp (k • H))).trace / (q * Real.exp (k * x)) -
      ∑ s, F s * (φ (s * t) * φ s)| ≤
        (P * NormedSpace.exp (k • H)).trace / (q * Real.exp (k * x)) - 1 := by
  set H' := H - x • (1 : Matrix (X → K) (X → K) ℝ) with hH'
  set N := NormedSpace.exp ((k / 2) • H') with hN
  set W := vecMulVec φ φ with hW
  set Q := q⁻¹ • P - W with hQ
  have hPt : Pᵀ = P := by simpa using hP.eq
  have hHt : H'ᵀ = H' := by
    rw [hH', transpose_sub, transpose_smul, transpose_one, show Hᵀ = H by simpa using hH.eq]
  have hWt : Wᵀ = W := by rw [hW, transpose_vecMulVec]
  have hNt : Nᵀ = N := by rw [hN, ← exp_transpose, transpose_smul, hHt]
  have hH'φ : H' *ᵥ φ = 0 := by rw [hH', sub_mulVec, hHφ, smul_mulVec, one_mulVec, sub_self]
  have hNφ : N *ᵥ φ = φ :=
    ClassHeat.exp_mulVec_of_mulVec_eq_zero _ (by rw [smul_mulVec, hH'φ, smul_zero])
  have hNW : N * W = W := by rw [hW, mul_vecMulVec, hNφ]
  have hWN : W * N = W := by
    have h2 := congrArg transpose hNW
    rwa [transpose_mul, hWt, hNt] at h2
  have hPW : P * W = q • W := by rw [hW, mul_vecMulVec, hPφ, smul_vecMulVec]
  have hWP : W * P = q • W := by
    have h2 := congrArg transpose hPW
    rwa [transpose_mul, transpose_smul, hWt, hPt] at h2
  have hWW : W * W = W := by rw [hW, vecMulVec_mul_vecMulVec, hφ, one_smul]
  have hH'P : Commute P H' := by
    change P * H' = H' * P
    rw [hH', mul_sub, sub_mul, hHP, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hPN : P * N = N * P := (hH'P.smul_right (k / 2)).exp_right
  have hQt : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_smul, hPt, hWt]
  have hQQ : Q * Q = Q := by
    rw [hQ, sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hP2, hPW,
      mul_smul_comm, hWP, hWW]
    simp only [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    abel
  have hQN : Q * N = N * Q := by
    rw [hQ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPN, hWN, hNW]
  have hNN : N * N = NormedSpace.exp (k • H') := by
    rw [hN, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have hexp : NormedSpace.exp (k • H) = Real.exp (k * x) • NormedSpace.exp (k • H') := by
    have h2 : k • H = k • H' + (k * x) • (1 : Matrix (X → K) (X → K) ℝ) := by
      rw [hH', smul_sub, smul_smul, sub_add_cancel]
    have h3 : NormedSpace.exp ((k * x) • (1 : Matrix (X → K) (X → K) ℝ)) =
        Real.exp (k * x) • (1 : Matrix (X → K) (X → K) ℝ) := by
      rw [← Matrix.diagonal_one, ← diagonal_smul, exp_diagonal, ← diagonal_smul]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
      simp
    rw [h2, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h3,
      mul_smul_comm, mul_one]
  have hR : (Q * N) * (Q * N)ᵀ = q⁻¹ • (P * NormedSpace.exp (k • H')) - W := by
    calc (Q * N) * (Q * N)ᵀ = Q * (N * (N * Q)) := by
          rw [transpose_mul, hQt, hNt, Matrix.mul_assoc]
      _ = (Q * Q) * (N * N) := by
          rw [← hQN, ← Matrix.mul_assoc N, ← hQN]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hQQ, hQ, sub_mul, smul_mul_assoc, ← Matrix.mul_assoc W, hWN, hWN, hNN]
  have htW : W.trace = 1 := by rw [hW, trace_vecMulVec, hφ]
  have hAW : (shiftOperator F t * W).trace = ∑ s, F s * (φ (s * t) * φ s) := by
    rw [trace_shiftOperator_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hW, vecMulVec_apply, mul_comm (φ s)]
  have he := (Real.exp_pos (k * x)).ne'
  have key := abs_trace_shiftOperator_mul_le h0 h1 t (Q * N)
  rw [hR, mul_sub, trace_sub, trace_sub, htW, hAW, mul_smul_comm, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul] at key
  rw [hexp, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  have h2 : ∀ y : ℝ, Real.exp (k * x) * y / (q * Real.exp (k * x)) = q⁻¹ * y := fun y ↦ by
    field_simp
  rwa [h2, h2]

end LGT.PottsTrace

namespace LGT.SpaceTime

variable {d : ℕ} {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### Global translations -/

open scoped Classical in
/-- The mean given the clusters is not zero only if the spins fit. -/
theorem abs_mean_slitRatio_le {M T : ℕ} [NeZero M] [NeZero T] {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) {F : ((Fin d → ZMod M) → K) → ℝ} (h0 : ∀ s, 0 ≤ F s) (h1 : ∀ s, F s ≤ 1)
    (u : (Fin d → ZMod M) → K) :
    |mean (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅) (slitRatio (T := T) F u)| ≤
      prob (M := M) (T := T) K (Fintype.card K) α β τ fun O ↦
        (slitSpins (1 : Fin d → K) u O).Nonempty := by
  have ha := odds_pos (d := d) (M := M) (T := T)
    (Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card K) hα hβ hτ
  have h3 : ∀ O : Finset (Bond d M T), 0 ≤ slitRatio F u O ∧
      slitRatio F u O ≤ if (slitSpins (1 : Fin d → K) u O).Nonempty then 1 else 0 := fun O ↦ by
    refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ h0 _) (Nat.cast_nonneg _), ?_⟩
    split_ifs with h
    · refine div_le_one_of_le₀ ((sum_le_card_nsmul _ _ 1 fun g _ ↦ h1 _).trans ?_)
        (Nat.cast_nonneg _)
      rw [nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 (card_slitSpins_le _ _ O)
    · rw [slitRatio, not_nonempty_iff_eq_empty.1 h, sum_empty, zero_div]
  have h4 : 0 ≤ mean (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅)
      (slitRatio (T := T) F u) := div_nonneg (sum_nonneg fun O _ ↦
    mul_nonneg (h3 O).1 (clusterWeight_pos ha ∅ O).le)
      (sum_nonneg fun O _ ↦ (clusterWeight_pos ha ∅ O).le)
  rw [abs_of_nonneg h4]
  refine (mean_mono (clusterWeight_pos ha ∅) fun O ↦ (h3 O).2).trans (le_of_eq ?_)
  rw [prob]
  congr!

/-- **A local operator times a global translation**: its mean in the state `e^{M X}` is small. -/
theorem BadDecays.exists_gibbsMean_mul_le {α β t : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays K d (Fintype.card K) α β t) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℕ,
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (F : ((Fin d → ZMod M) → K) → ℝ) (u : (Fin d → ZMod M) → K)
        (x₀ : Fin d → ZMod M) (k : K), (∀ s, 0 ≤ F s) → (∀ s, F s ≤ 1) →
          (∀ v, u v ≠ 1 → ∀ i, (v i - x₀ i).valMinAbs.natAbs ≤ ℓ) → k ≠ 1 →
            |gibbsMean (α * Real.exp t) (β * Real.exp (-t)) F fun v ↦ u v * k| ≤ ε := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨C, c, hc, R, H⟩ := H
  have hα' : 0 < α * Real.exp t := by positivity
  have hβ' : 0 < β * Real.exp (-t) := by positivity
  have hc4 : c / 4 < c / 2 := by linarith
  have e1 := eventually_mul_pow_le hc4 (max C 0 * Real.exp (c * (ℓ + 3))) (d + 1)
  have e2 : Tendsto (fun M : ℕ ↦ Real.exp (-(c / 4 * M))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (e1.and (e2.eventually (ge_mem_nhds hε)))
  refine ⟨max (max M₀ R) (2 * ℓ + 2), fun M _ hM F u x₀ k h0 h1 hu hk ↦ ?_⟩
  have hR : R ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨hM1, hM2⟩ := hM₀ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hℓ : ℓ < M / 2 := by
    have := (le_max_right _ _).trans hM
    omega
  refine le_of_tendsto (tendsto_gibbsMean (α * Real.exp t) hβ' F _).abs (H.mono fun m hm ↦ ?_)
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set v := max C 0 * Real.exp (-(c * (M / 2 - (ℓ + 2) : ℕ))) with hv
  have hv0 : 0 ≤ v := by positivity
  have h2 := prob_le_of_chain (M := M) (r := m + 1) hα' hβ' hτ (n := M / 2 - (ℓ + 2)) hv0
    (fun y ↦ (hm M M hR hR (M / 2 - (ℓ + 2)) y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (P := fun O ↦ (slitSpins (1 : Fin d → K) (fun v ↦ u v * k) O).Nonempty)
    fun O hO ↦ exists_time_chain_of_local hd hk hℓ hu hO
  refine (abs_mean_slitRatio_le hα' hβ' hτ h0 h1 _).trans (h2.trans (le_trans ?_ (hM1.trans hM2)))
  have h6 : Real.exp (-(c * (M / 2 - (ℓ + 2) : ℕ))) ≤
      Real.exp (c * (ℓ + 3)) * Real.exp (-(c / 2 * M)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h7 : (M : ℝ) ≤ 2 * (M / 2 - (ℓ + 2) : ℕ) + 2 * (ℓ + 3) := by
      exact_mod_cast (by omega : M ≤ 2 * (M / 2 - (ℓ + 2)) + 2 * (ℓ + 3))
    nlinarith
  calc (M : ℝ) ^ (d + 1) * v
      ≤ M ^ (d + 1) * (max C 0 * (Real.exp (c * (ℓ + 3)) * Real.exp (-(c / 2 * M)))) := by
        rw [hv]
        gcongr
    _ = _ := by ring

/-- The operators times all global translations. -/
theorem sum_gibbsMean_mul {M : ℕ} [NeZero M] (α β : ℝ) (F : ((Fin d → ZMod M) → K) → ℝ)
    (u : (Fin d → ZMod M) → K) : ∑ k : K, gibbsMean α β F (fun v ↦ u v * k) =
      (shiftOperator F u * (globalSum d M K *
        NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α β))).trace /
          (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace := by
  have h1 : globalSum d M K * shiftOperator F u = ∑ k : K, shiftOperator F fun v ↦ u v * k := by
    rw [globalSum, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    ext s s'
    simp only [Matrix.mul_apply, shiftOperator, of_apply]
    rw [sum_eq_single (s' * u) (fun y _ hy ↦ by rw [ite_eq_right hy, mul_zero])
      fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    refine if_congr (Eq.congr_right ?_) rfl rfl
    funext v
    simp only [Pi.mul_apply, mul_assoc]
  have h2 : globalSum d M K * NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α β) =
      NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α β) * globalSum d M K :=
    ((show Commute (globalSum d M K) (pottsMatrix 1 α β) from
      (pottsMatrix_mul_globalSum 1 α β).symm).smul_right _).exp_right
  rw [h2, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, h1, sum_mul, trace_sum, sum_div]
  rfl

/-! ### The invariant ground state -/

/-- **Local operators in the invariant ground state.** See the module docstring. -/
theorem BadDecays.exists_abs_gibbsMean_sub_le [Nontrivial K] {α β t : ℝ} (hd : 1 ≤ d) (hα : 0 < α)
    (hβ : 0 < β) (H : BadDecays K d (Fintype.card K) α β t) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (F : ((Fin d → ZMod M) → K) → ℝ)
      (u : (Fin d → ZMod M) → K) (x₀ : Fin d → ZMod M) (φ : ((Fin d → ZMod M) → K) → ℝ) (x : ℝ),
        (∀ s, 0 ≤ F s) → (∀ s, F s ≤ 1) →
        (∀ v, u v ≠ 1 → ∀ i, (v i - x₀ i).valMinAbs.natAbs ≤ ℓ) →
        (∀ (k : K) s, φ (fun v ↦ k * s v) = φ s) → φ ⬝ᵥ φ = 1 →
        pottsMatrix 1 (α * Real.exp t) (β * Real.exp (-t)) *ᵥ φ = x • φ →
        (∀ i, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) (α * Real.exp t)
          (β * Real.exp (-t))).eigenvalues i ≤ x) →
          |gibbsMean (α * Real.exp t) (β * Real.exp (-t)) F u -
            ∑ s, F s * (φ (s * u) * φ s)| ≤ ε := by
  have hα' : 0 < α * Real.exp t := by positivity
  have hβ' : 0 < β * Real.exp (-t) := by positivity
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  obtain ⟨M₁, H₁⟩ := H.exists_gibbsMean_mul_le hd hα hβ ℓ
    (ε := ε / (2 * Fintype.card K)) (by positivity)
  obtain ⟨c₂, hc₂, M₂, H₂⟩ := H.exists_trace_globalSum_le hd hα hβ
  obtain ⟨Δ, c₁, hΔ, hc₁, M₃, H₃⟩ := (H.rejoinedAgree hd hα hβ).exists_levels hα'
  set α' := α * Real.exp t
  set β' := β * Real.exp (-t)
  -- the errors
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun M : ℕ ↦ Real.exp (-(c * M))) atTop (𝓝 0) :=
    fun c hc ↦ Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hMexp : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.exp (-(c₁ * M))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun M ↦ by positivity)
      ((eventually_mul_pow_le (half_lt_self hc₁) 1 1).mono fun M h ↦ ?_)
        (hexp (c₁ / 2) (by positivity))
    simpa using h
  set w : ℕ → ℝ := fun M ↦ Real.exp (M * Real.exp (-(c₁ * M))) * (1 + Real.exp (-(c₁ * M)))
    with hw
  have hw1 : Tendsto w atTop (𝓝 1) := by
    have h1 := ((Real.continuous_exp.tendsto 0).comp hMexp).mul ((hexp c₁ hc₁).const_add 1)
    simpa using h1
  set η : ℕ → ℝ := fun M ↦ (1 + Real.exp (-(c₂ * M))) * w M * (Real.exp (-(c₂ * M)) + (w M - 1)) +
    ((1 + Real.exp (-(c₂ * M))) * w M - 1) with hη
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have h1 := (((hexp c₂ hc₂).const_add 1).mul hw1)
    have h2 := (h1.mul ((hexp c₂ hc₂).add (hw1.sub_const 1))).add (h1.sub_const 1)
    simpa using h2
  obtain ⟨M₄, h₄⟩ := eventually_atTop.1 (hη0.eventually (ge_mem_nhds (half_pos hε)))
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun M _ hM F u x₀ φ x h0 h1 hu hφ hφ1 hx htop ↦ ?_⟩
  have H₁ := H₁ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) F u x₀
  have H₂ := H₂ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM))
  obtain ⟨E, S, hS, hnear, -, hsum⟩ := H₃ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    β' ⟨hβ', le_rfl⟩
  have h₄ := h₄ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  set hX := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α' β' with hXdef
  set Z := (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α' β')).trace with hZ
  have hZ0 : 0 < Z := trace_exp_pottsMatrix_pos _ _ _ _
  set κ := Real.exp (-(c₁ * M)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  set ε₂ := Real.exp (-(c₂ * M)) with hε₂
  have hε₂0 : 0 < ε₂ := Real.exp_pos _
  -- the largest eigenvalue
  obtain ⟨i₁, hi₁⟩ : S.Nonempty := card_pos.1 (hS ▸ Fintype.card_pos)
  have hxE : E - κ ≤ x := by linarith [(abs_le.1 (hnear i₁ hi₁)).1, htop i₁]
  have hZle : Z ≤ Fintype.card K * Real.exp (M * x) * w M := by
    have h2 : Z ≤ Real.exp (M * E) * (Fintype.card K + κ) := by
      rw [hZ, hX.trace_exp_smul]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (Real.exp_pos (M * E)).le)
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (M * E) ≤ Real.exp (M * x) * Real.exp (M * κ) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
    have h4 : (Fintype.card K : ℝ) + κ ≤ Fintype.card K * (1 + κ) := by nlinarith
    calc Z ≤ Real.exp (M * E) * (Fintype.card K + κ) := h2
      _ ≤ Real.exp (M * x) * Real.exp (M * κ) * (Fintype.card K * (1 + κ)) := by gcongr
      _ = _ := by rw [hw]; ring
  -- the mean in the invariant part
  have key := abs_trace_shiftOperator_sub_le hX isHermitian_globalSum globalSum_mul_self hq0
    (pottsMatrix_mul_globalSum 1 α' β') hφ1 (globalSum_mulVec_of_invariant hφ) hx M h0 h1 u
  set D₀ := (globalSum d M K * NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α' β')).trace
  set A₀ := (shiftOperator F u * (globalSum d M K *
    NormedSpace.exp ((M : ℝ) • pottsMatrix 1 α' β'))).trace with hA₀
  set m := ∑ s, F s * (φ (s * u) * φ s) with hm
  set y₀ := Fintype.card K * Real.exp (M * x) with hy₀
  have hy₀0 : 0 < y₀ := by positivity
  have hsumG : ∑ k : K, gibbsMean α' β' F (fun v ↦ u v * k) = A₀ / Z := sum_gibbsMean_mul α' β' F u
  have hm1 : |m| ≤ 1 := by
    have h2 := abs_trace_shiftOperator_mul_le h0 h1 u (vecMulVec φ φ)
    have h3 : vecMulVec φ φ * (vecMulVec φ φ)ᵀ = vecMulVec φ φ := by
      rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, hφ1, one_smul]
    rw [h3, trace_vecMulVec, hφ1, trace_shiftOperator_mul] at h2
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun s _ ↦ ?_))) h2
    rw [vecMulVec_apply, mul_comm (φ s)]
  -- the numbers
  have hG : |A₀ / Z - m| ≤ ε / 2 := by
    refine le_trans ?_ h₄
    set D := D₀ / y₀
    set y := y₀ / Z with hy
    have hy0 : 0 < y := div_pos hy₀0 hZ0
    have h2 : A₀ / Z = A₀ / y₀ * y := (div_mul_div_cancel₀ hy₀0.ne').symm
    have hD1 : 1 ≤ D := by linarith [(abs_nonneg _).trans key]
    have hDy : D * y ≤ 1 + ε₂ := by
      have h3 : D * y = D₀ / Z := div_mul_div_cancel₀ hy₀0.ne'
      rw [h3, div_le_iff₀ hZ0]
      exact H₂
    have hyw : 1 ≤ y * w M := by
      rw [hy, div_mul_eq_mul_div, one_le_div hZ0]
      exact hZle
    have hwM1 : 1 ≤ w M := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (le_add_of_nonneg_right hκ0.le)
    have hw0 : 0 < w M := by linarith
    have hDw : D ≤ (1 + ε₂) * w M := by
      calc D ≤ D * (y * w M) := le_mul_of_one_le_right (by linarith) hyw
        _ = D * y * w M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDy hw0.le
    have hy1 : y - 1 ≤ ε₂ := by nlinarith
    have hy2 : 1 - y ≤ w M - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hwM1) (sub_nonneg.2 hwM1)]
    have hyabs : |y - 1| ≤ ε₂ + (w M - 1) := by
      rw [abs_le]
      constructor <;> linarith
    have ha : |A₀ / y₀| ≤ D := by
      have h3 := abs_sub_abs_le_abs_sub (A₀ / y₀) m
      linarith
    have h5 : A₀ / Z - m = A₀ / y₀ * (y - 1) + (A₀ / y₀ - m) := by rw [h2]; ring
    rw [h5]
    refine (abs_add_le _ _).trans (add_le_add ?_ (key.trans (by linarith)))
    rw [abs_mul]
    exact mul_le_mul (ha.trans hDw) hyabs (abs_nonneg _) (by positivity)
  have hrest : |∑ k ∈ univ.erase (1 : K), gibbsMean α' β' F fun v ↦ u v * k| ≤ ε / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (ε / (2 * Fintype.card K))
      fun k hk ↦ H₁ k h0 h1 hu (ne_of_mem_erase hk)).trans ?_)
    have h3 : ((univ.erase (1 : K)).card : ℝ) ≤ Fintype.card K :=
      Nat.cast_le.2 (card_le_card (erase_subset _ _) |>.trans_eq card_univ)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h6 := add_sum_erase univ (fun k : K ↦ gibbsMean α' β' F fun v ↦ u v * k) (mem_univ 1)
  simp only [mul_one] at h6
  have h7 : gibbsMean α' β' F u - m = (A₀ / Z - m) -
      ∑ k ∈ univ.erase (1 : K), gibbsMean α' β' F fun v ↦ u v * k := by
    rw [← hsumG, ← h6]
    ring
  rw [h7]
  exact (abs_sub _ _).trans (by linarith)

end LGT.SpaceTime

end
