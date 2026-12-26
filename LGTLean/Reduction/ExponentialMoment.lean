/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ConjugationBound

/-!
# Exponential moments of a number of defects in an eigenvector

Let `H = u₀ + ∑_X V_X`, `u₀ = ∑_b h_b ≥ 0`, with self-adjoint local operators `V_X` that are small
relative to the energy in their region, `∑_{X ∋ e} e^{c |X|} v_X ≤ a < 1`, and let `N` be a number
of local defects (`LGT.PatternGap.IsLocalCount`) of which each costs an energy of at least `j`. Then
for every normalized eigenvector `χ` with the eigenvalue `λ` and `0 ≤ s`, `(s + 2) z ≤ c`,

`⟨χ, e^{2 s N} χ⟩ ≤ exp (2 s (λ + a J |𝔼|) / ((1 - a) j))`

(`LGT.PatternGap.norm_expCount_sq_le`): an eigenvector of a small energy density has an
exponentially small probability of a large density of defects. This is an estimate of the type of
Agmon and of Combes and Thomas.

*Proof.* The vector `φ_s = e^{s N} χ` is an eigenvector of `e^{s N} H e^{-s N}`, whose diagonal part
is `u₀`. The conjugated local terms are still small relative to the energy, with a smaller
exponential rate. So `(1 - a) j ⟨φ_s, N φ_s⟩ ≤ (λ + a J |𝔼|) ‖φ_s‖²`, and the left-hand side is a
multiple of the derivative of `‖φ_s‖²`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ}

/-- **Local operators with bounds relative to the energy.** If `A_X` are self-adjoint with the
bounds `v_X` relative to the energy in `X`, `A_∅ = 0`, and `∑_{X ∋ e} v_X ≤ a` for every site `e`,
then `|⟨φ, ∑_X A_X φ⟩| ≤ a (∑_x u₀(x) |φ(x)|² + J |𝔼| ‖φ‖²)`. -/
theorem abs_inner_sum_le {A : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ}
    {a : ℝ} (hJ : 0 ≤ J) (hh : ∀ b x, 0 ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hA : ∀ X, IsSelfAdjoint (A X)) (hA0 : A ∅ = 0) (hv : ∀ X, 0 ≤ v X)
    (hAv : ∀ X, HasEnergyColumn h I J X (A X) (v X)) (hw : ∀ e, ∑ X with e ∈ X, v X ≤ a)
    {φ : ConfigL2 𝔼 κ} (hφ : Summable fun x ↦ (∑ b, h b x) * ‖φ x‖ ^ 2) :
    |(⟪φ, (∑ X, A X) φ⟫_ℂ).re| ≤
      a * (∑' x, (∑ b, h b x) * ‖φ x‖ ^ 2 + J * Fintype.card 𝔼 * ‖φ‖ ^ 2) := by
  classical
  have hE : ∀ X x, labelEnergy (energyLabel h I X x) = ∑ b, if I b ⊆ X then h b x else 0 :=
    fun X x ↦ by
      rw [labelEnergy]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [energyLabel]
      split_ifs
      exacts [abs_of_nonneg (hh b x), abs_zero]
  have hEle : ∀ X x, labelEnergy (energyLabel h I X x) ≤ ∑ b, h b x := fun X x ↦ by
    rw [hE]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    split_ifs
    exacts [le_rfl, hh b x]
  have hn := FluxTail.summable_norm_sq φ
  -- one operator
  have h1 : ∀ X, Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 := fun X ↦
    hφ.of_nonneg_of_le (fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
      fun x ↦ mul_le_mul_of_nonneg_right (hEle X x) (sq_nonneg _)
  have h2 : ∀ X, Summable fun x ↦ v X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) +
      v X * J * ‖φ x‖ ^ 2 := fun X ↦ ((h1 X).mul_left _).add (hn.mul_left _)
  have h3 : ∀ X, ‖⟪φ, A X φ⟫_ℂ‖ ≤ ∑' x, (v X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) +
      v X * J * ‖φ x‖ ^ 2) := fun X ↦ by
    have hmax : ∀ x, v X * max (labelEnergy (energyLabel h I X x)) J * ‖φ x‖ ^ 2 ≤
        v X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) + v X * J * ‖φ x‖ ^ 2 := fun x ↦ by
      have h4 : max (labelEnergy (energyLabel h I X x)) J ≤
          labelEnergy (energyLabel h I X x) + J :=
        max_le (by linarith) (by linarith [labelEnergy_nonneg (energyLabel h I X x)])
      calc _ ≤ v X * (labelEnergy (energyLabel h I X x) + J) * ‖φ x‖ ^ 2 := by
            have := hv X; gcongr
        _ = _ := by ring
    have h4 : Summable fun x ↦ v X * max (labelEnergy (energyLabel h I X x)) J * ‖φ x‖ ^ 2 :=
      (h2 X).of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg (hv X) (hJ.trans (le_max_right _ _)))
        (sq_nonneg _)) hmax
    have h5 := HasColumn.norm_inner_le (hA X) (hAv X) h4 h4
    rw [add_self_div_two] at h5
    exact h5.trans (h4.tsum_le_tsum hmax (h2 X))
  -- the sum over the sets
  have hX0 : ∀ X, ‖⟪φ, A X φ⟫_ℂ‖ ≤ if X = ∅ then 0 else
      ∑' x, (v X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) + v X * J * ‖φ x‖ ^ 2) :=
    fun X ↦ by
      split_ifs with h0
      · rw [h0, hA0, zero_apply, inner_zero_right, norm_zero]
      · exact h3 X
  let v' : Finset 𝔼 → ℝ := fun X ↦ if X = ∅ then 0 else v X
  have hv'0 : ∀ X, 0 ≤ v' X := fun X ↦ by simp only [v']; split_ifs; exacts [le_rfl, hv X]
  have hv'le : ∀ X, v' X ≤ v X := fun X ↦ by simp only [v']; split_ifs; exacts [hv X, le_rfl]
  have h4 : ∀ X, ‖⟪φ, A X φ⟫_ℂ‖ ≤ ∑' x, (v' X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) +
      v' X * J * ‖φ x‖ ^ 2) := fun X ↦ by
    refine (hX0 X).trans (le_of_eq ?_)
    simp only [v']
    split_ifs with h0
    · simp
    · rfl
  have h5 : ∀ X, Summable fun x ↦ v' X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) +
      v' X * J * ‖φ x‖ ^ 2 := fun X ↦ ((h1 X).mul_left _).add (hn.mul_left _)
  -- the weights
  have hwb : ∀ b, ∑ X, (if I b ⊆ X then v' X else 0) ≤ a := fun b ↦ by
    obtain ⟨e, he⟩ := hI b
    refine le_trans ?_ (hw e)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun X _ ↦ ?_
    by_cases h0 : I b ⊆ X
    · rw [ite_eq_left h0, ite_eq_left (h0 he)]
      exact hv'le X
    · rw [ite_eq_right h0]
      split_ifs
      exacts [hv X, le_rfl]
  have hwe : ∑ X, v' X ≤ a * Fintype.card 𝔼 := by
    have h6 : ∀ X, v' X ≤ ∑ e, if e ∈ X then v X else 0 := fun X ↦ by
      have h0 : ∀ e ∈ (Finset.univ : Finset 𝔼), 0 ≤ if e ∈ X then v X else 0 := fun e _ ↦ by
        split_ifs; exacts [hv X, le_rfl]
      rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simp only [v', ite_true]
        exact Finset.sum_nonneg h0
      · refine (hv'le X).trans (le_trans (le_of_eq ?_)
          (Finset.single_le_sum h0 (Finset.mem_univ e)))
        rw [ite_eq_left he]
    refine (Finset.sum_le_sum fun X _ ↦ h6 X).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ a fun e _ ↦ ?_).trans (le_of_eq ?_)
    · rw [← Finset.sum_filter]; exact hw e
    · rw [Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h6 : ∀ x, ∑ X, (v' X * (labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2) +
      v' X * J * ‖φ x‖ ^ 2) ≤ a * ((∑ b, h b x) * ‖φ x‖ ^ 2) +
        a * (J * Fintype.card 𝔼 * ‖φ x‖ ^ 2) := fun x ↦ by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h7 : ∑ X, v' X * labelEnergy (energyLabel h I X x) ≤ a * ∑ b, h b x := by
        simp only [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        calc _ = (∑ X, (if I b ⊆ X then v' X else 0)) * h b x := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              split_ifs <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hwb b) (hh b x)
      calc _ = (∑ X, v' X * labelEnergy (energyLabel h I X x)) * ‖φ x‖ ^ 2 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun X _ ↦ by ring
        _ ≤ (a * ∑ b, h b x) * ‖φ x‖ ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
        _ = _ := by ring
    · calc _ = (∑ X, v' X) * (J * ‖φ x‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun X _ ↦ by ring
        _ ≤ a * Fintype.card 𝔼 * (J * ‖φ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hwe (by positivity)
        _ = _ := by ring
  have h7 : HasSum (fun x ↦ a * ((∑ b, h b x) * ‖φ x‖ ^ 2) +
      a * (J * Fintype.card 𝔼 * ‖φ x‖ ^ 2)) (a * ∑' x, (∑ b, h b x) * ‖φ x‖ ^ 2 +
        a * (J * Fintype.card 𝔼 * ‖φ‖ ^ 2)) :=
    (hφ.hasSum.mul_left a).add (((FluxTail.hasSum_norm_sq φ).mul_left _).mul_left a)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [_root_.sum_apply, inner_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h4 X).trans ?_)
  rw [← Summable.tsum_finsetSum fun X _ ↦ h5 X]
  exact (hasSum_le h6 (summable_sum fun X _ ↦ h5 X).hasSum h7).trans (le_of_eq (by ring))

/-- **The number of defects in a conjugated eigenvector.** Let `(u₀ + ∑_X V_X) χ = λ χ` and
`φ = e^{t N} χ`. Then `(1 - a) j ⟨φ, N φ⟩ ≤ (λ + a J |𝔼|) ‖φ‖²`. -/
theorem mul_tsum_count_le {N : (𝔼 → κ) → ℕ} {M z : ℕ} (hM : ∀ x, N x ≤ M) (hN : IsLocalCount N z)
    {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a c j t E : ℝ}
    (hJ : 0 ≤ J) (hh : ∀ b x, 0 ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hV : ∀ X, IsSelfAdjoint (V X)) (hV0 : V ∅ = 0)
    (hVX : ∀ X, ∀ x y : 𝔼 → κ, (∃ e ∉ X, x e ≠ y e) → V X (ketL2 y) x = 0) (hv : ∀ X, 0 ≤ v X)
    (hVv : ∀ X, HasEnergyColumn h I J X (V X) (v X)) (hw : HasWeight c v a) (ha : a ≤ 1)
    (hj : ∀ x, j * N x ≤ ∑ b, h b x) (ht : 0 ≤ t) (htc : (t + 2) * z ≤ c) {χ : ConfigL2 𝔼 κ}
    (hχ : ∀ x, (∑ b, h b x : ℝ) * χ x + (∑ X, V X) χ x = E * χ x) :
    (1 - a) * (j * ∑' x, N x * ‖expCount N hM t χ x‖ ^ 2) ≤
      (E + a * (J * Fintype.card 𝔼)) * ‖expCount N hM t χ‖ ^ 2 := by
  classical
  set Φ := expCount N hM t with hΦ
  set Φ' := expCount N hM (-t) with hΦ'
  have h1 : Φ' * Φ = 1 := expCount_neg_mul t
  have hΦs : star Φ = Φ := (isSelfAdjoint_expCount t).star_eq
  have hΦ's : star Φ' = Φ' := (isSelfAdjoint_expCount (-t)).star_eq
  set φ := Φ χ with hφ
  set W := Φ * (∑ X, V X) * Φ' with hW
  -- the conjugated terms, made self-adjoint
  let A : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    (2⁻¹ : ℂ) • (Φ * V X * Φ' + Φ' * V X * Φ)
  have hstar : ∀ X, star (Φ * V X * Φ') = Φ' * V X * Φ := fun X ↦ by
    rw [star_mul, star_mul, hΦs, hΦ's, (hV X).star_eq, mul_assoc]
  have hAs : ∀ X, IsSelfAdjoint (A X) := fun X ↦ by
    have h2 : IsSelfAdjoint (Φ * V X * Φ' + Φ' * V X * Φ) := by
      rw [← hstar]
      exact IsSelfAdjoint.add_star_self _
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) h2
  have hA0 : A ∅ = 0 := by simp only [A, hV0, mul_zero, zero_mul, add_zero, smul_zero]
  let v' : Finset 𝔼 → ℝ := fun X ↦ Real.exp ((t + 2) * z * X.card) * v X
  have hcol : ∀ (X : Finset 𝔼) (s : ℝ), |s| = t →
      HasEnergyColumn h I J X (expCount N hM s * V X * expCount N hM (-s)) (v' X) :=
    fun X s hs l F ↦ by
      have h2 := mul_le_mul_of_nonneg_left (hVv X l F)
        (Real.exp_pos ((t + 2) * z * X.card)).le
      refine le_trans ?_ (h2.trans (le_of_eq (by simp only [v']; ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l' _ ↦ ?_
      simp only [Pi.one_apply, one_mul]
      have h3 := hN.norm_block_conj_le (hM := hM) (hVX X) s {x | energyLabel h I X x = l'}
        {x | energyLabel h I X x = l}
      rw [hs] at h3
      exact h3
  have hAv : ∀ X, HasEnergyColumn h I J X (A X) (v' X) := fun X ↦ by
    have h2 := hcol X t (abs_of_nonneg ht)
    have h3 := hcol X (-t) (by rw [abs_neg, abs_of_nonneg ht])
    rw [neg_neg] at h3
    refine ((HasColumn.add h2 h3 fun _ ↦ zero_le_one).smul (2⁻¹ : ℂ)).mono fun l ↦ le_of_eq ?_
    rw [norm_inv, Complex.norm_ofNat]
    ring
  have hw' : ∀ e, ∑ X with e ∈ X, v' X ≤ a := fun e ↦ by
    refine (Finset.sum_le_sum fun X _ ↦ ?_).trans (hw e)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right htc (Nat.cast_nonneg _))) (hv X)
  -- the equation of the conjugated eigenvector
  have hWφ : W φ = Φ ((∑ X, V X) χ) := by
    change Φ ((∑ X, V X) (Φ' (Φ χ))) = _
    rw [show Φ' (Φ χ) = χ from DFunLike.congr_fun h1 χ]
  set ξ : ConfigL2 𝔼 κ := (E : ℂ) • φ - W φ with hξ
  have hξx : ∀ x, ξ x = (∑ b, h b x : ℝ) * φ x := fun x ↦ by
    change (E : ℂ) * φ x - W φ x = _
    rw [hWφ, hφ, hΦ, expCount_apply, expCount_apply]
    linear_combination -(Real.exp (t * N x) : ℂ) * hχ x
  have hsum : HasSum (fun x ↦ (∑ b, h b x) * ‖φ x‖ ^ 2) (⟪φ, ξ⟫_ℂ).re := by
    refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) φ ξ)).congr_fun fun x ↦ ?_
    rw [hξx, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre : (⟪φ, (∑ X, A X) φ⟫_ℂ).re = (⟪φ, W φ⟫_ℂ).re := by
    have h2 : ∑ X, A X = (2⁻¹ : ℂ) • (W + star W) := by
      have h3 : W = ∑ X, Φ * V X * Φ' := by rw [hW, Finset.mul_sum, Finset.sum_mul]
      rw [h3, star_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by rw [hstar]
    have h3 : ⟪φ, star W φ⟫_ℂ = (starRingEnd ℂ) ⟪φ, W φ⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_conj_symm]
    have h4 : ⟪φ, (∑ X, A X) φ⟫_ℂ = 2⁻¹ * (⟪φ, W φ⟫_ℂ + (starRingEnd ℂ) ⟪φ, W φ⟫_ℂ) := by
      rw [h2, ← h3, ← inner_add_right, ← inner_smul_right]
      rfl
    rw [h4, Complex.add_conj]
    norm_num
    ring
  have h2 := abs_inner_sum_le hJ hh hI hAs hA0 (fun X ↦ mul_nonneg (Real.exp_pos _).le (hv X)) hAv
    hw' hsum.summable
  rw [hre, hsum.tsum_eq] at h2
  have h3 : (⟪φ, ξ⟫_ℂ).re = E * ‖φ‖ ^ 2 - (⟪φ, W φ⟫_ℂ).re := by
    rw [hξ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    congr 1
    change ((E : ℂ) * ((‖φ‖ : ℝ) : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- the number of defects
  have h4 : j * ∑' x, N x * ‖φ x‖ ^ 2 ≤ (⟪φ, ξ⟫_ℂ).re := by
    have h5 : Summable fun x ↦ (N x : ℝ) * ‖φ x‖ ^ 2 :=
      ((FluxTail.summable_norm_sq φ).mul_left (M : ℝ)).of_nonneg_of_le
        (fun x ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        fun x ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hM x) (sq_nonneg _)
    rw [← tsum_mul_left]
    refine (hasSum_le (fun x ↦ ?_) (h5.mul_left j).hasSum hsum)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hj x) (sq_nonneg _)
  have h5 := (abs_le.1 h2).1
  have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - a)
  refine h6.trans ?_
  nlinarith

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- A sum over the configurations as a sum over the values of a bounded function. -/
theorem hasSum_count {N : (𝔼 → κ) → ℕ} {M : ℕ} (hM : ∀ x, N x ≤ M) (F : ℕ → ℝ)
    (χ : ConfigL2 𝔼 κ) : HasSum (fun x ↦ F (N x) * ‖χ x‖ ^ 2)
      (∑ m ∈ Finset.range (M + 1), F m * ‖cut {x | N x = m} χ‖ ^ 2) := by
  classical
  have h1 : ∀ m ∈ Finset.range (M + 1), HasSum
      (fun x ↦ F m * {x | N x = m}.indicator (fun x ↦ ‖χ x‖ ^ 2) x)
        (F m * ‖cut {x | N x = m} χ‖ ^ 2) := fun m _ ↦ by
    rw [norm_cut_sq]
    exact ((FluxTail.summable_norm_sq χ).indicator _).hasSum.mul_left _
  refine (hasSum_sum h1).congr_fun fun x ↦ ?_
  rw [Finset.sum_eq_single_of_mem (N x) (Finset.mem_range.2 (Nat.lt_succ_of_le (hM x)))
    fun m _ hm ↦ ?_]
  · rw [Set.indicator_of_mem (show x ∈ {y | N y = N x} from rfl)]
  · rw [Set.indicator_of_notMem (show x ∉ {y | N y = m} from fun h0 ↦ hm h0.symm), mul_zero]

/-- **The exponential moment of the number of defects in an eigenvector.** The setting is that of
`LGT.PatternGap.mul_tsum_count_le` with `a < 1` and an energy `j > 0` of every defect. For `0 ≤ s`,
`(s + 2) z ≤ c`,

`‖e^{s N} χ‖² ≤ exp (2 s (λ + a J |𝔼|) / ((1 - a) j)) ‖χ‖²`. -/
theorem norm_expCount_sq_le {N : (𝔼 → κ) → ℕ} {M z : ℕ} (hM : ∀ x, N x ≤ M)
    (hN : IsLocalCount N z) {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ}
    {a c j s E : ℝ} (hJ : 0 ≤ J) (hh : ∀ b x, 0 ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hV : ∀ X, IsSelfAdjoint (V X)) (hV0 : V ∅ = 0)
    (hVX : ∀ X, ∀ x y : 𝔼 → κ, (∃ e ∉ X, x e ≠ y e) → V X (ketL2 y) x = 0) (hv : ∀ X, 0 ≤ v X)
    (hVv : ∀ X, HasEnergyColumn h I J X (V X) (v X)) (hw : HasWeight c v a) (ha : a < 1)
    (hj0 : 0 < j) (hj : ∀ x, j * N x ≤ ∑ b, h b x) (hs : 0 ≤ s) (hsc : (s + 2) * z ≤ c)
    {χ : ConfigL2 𝔼 κ} (hχ : ∀ x, (∑ b, h b x : ℝ) * χ x + (∑ X, V X) χ x = E * χ x) :
    ‖expCount N hM s χ‖ ^ 2 ≤
      Real.exp (2 * s * ((E + a * (J * Fintype.card 𝔼)) / ((1 - a) * j))) * ‖χ‖ ^ 2 := by
  classical
  set K := (E + a * (J * Fintype.card 𝔼)) / ((1 - a) * j) with hK
  have hd : 0 < (1 - a) * j := mul_pos (by linarith) hj0
  let w : ℕ → ℝ := fun m ↦ ‖cut {x | N x = m} χ‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.range (M + 1), Real.exp (2 * t * m) * w m
  let g' : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.range (M + 1), (m * Real.exp (2 * t * m)) * w m
  have hsq : ∀ t x, ‖expCount N hM t χ x‖ ^ 2 = Real.exp (2 * t * N x) * ‖χ x‖ ^ 2 := fun t x ↦ by
    rw [expCount_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hg : ∀ t, ‖expCount N hM t χ‖ ^ 2 = g t := fun t ↦ by
    refine (FluxTail.hasSum_norm_sq _).unique ?_
    exact (hasSum_count hM (fun m ↦ Real.exp (2 * t * m)) χ).congr_fun fun x ↦ hsq t x
  have hg' : ∀ t, ∑' x, N x * ‖expCount N hM t χ x‖ ^ 2 = g' t := fun t ↦ by
    refine HasSum.tsum_eq ?_
    refine (hasSum_count hM (fun m ↦ m * Real.exp (2 * t * m)) χ).congr_fun fun x ↦ ?_
    rw [hsq, ← mul_assoc]
  have hder : ∀ t, HasDerivAt g (2 * g' t) t := fun t ↦ by
    have h1 : ∀ m ∈ Finset.range (M + 1), HasDerivAt (fun t ↦ Real.exp (2 * t * m) * w m)
        (Real.exp (2 * t * m) * (2 * m) * w m) t := fun m _ ↦ by
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * (m : ℝ)) (2 * m) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const (m : ℝ)
      exact h2.exp.mul_const _
    refine (HasDerivAt.fun_sum h1).congr_deriv ?_
    simp only [g', Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hle : ∀ t ∈ Set.Icc 0 s, g' t ≤ K * g t := fun t ht ↦ by
    have h1 := mul_tsum_count_le hM hN hJ hh hI hV hV0 hVX hv hVv hw ha.le hj ht.1
      ((mul_le_mul_of_nonneg_right (by linarith [ht.2]) (Nat.cast_nonneg z)).trans hsc) hχ
    rw [hg, hg', ← mul_assoc] at h1
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  -- the function `e^{-2 K t} g t` decreases
  have hanti : AntitoneOn (fun t ↦ Real.exp (-(2 * K * t)) * g t) (Set.Icc 0 s) := by
    have hder2 : ∀ t, HasDerivAt (fun t ↦ Real.exp (-(2 * K * t)) * g t)
        (Real.exp (-(2 * K * t)) * -(2 * K) * g t + Real.exp (-(2 * K * t)) * (2 * g' t)) t :=
      fun t ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ -(2 * K * t)) (-(2 * K)) t := by
          refine HasDerivAt.congr_deriv (f' := -(2 * K * 1)) ?_ (by ring)
          exact HasDerivAt.fun_neg ((hasDerivAt_id' t).const_mul (2 * K))
        exact h2.exp.mul (hder t)
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      (fun t _ ↦ (hder2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hder2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hder2 t).deriv]
    have h3 := hle t (interior_subset ht)
    have h4 := Real.exp_pos (-(2 * K * t))
    nlinarith
  have h1 := hanti (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h1
  have h2 : g 0 = ‖χ‖ ^ 2 := by
    rw [← hg, expCount_zero]
    rfl
  rw [hg, ← h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * K * s)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
  refine h3.trans (le_of_eq ?_)
  congr 2
  ring

end PatternGap

end LGT

end
