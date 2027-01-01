/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DominatedFunctions
import LGTLean.Reduction.PositiveTrace

/-!
# Domination of semigroups and of their traces

Let `H = u + T` and `H' = u' + T` be two Hamiltonians on the square-summable functions on a set `Z`,
with diagonal `u, u' ≥ 0` and one bounded self-adjoint `T`, `‖T‖ ≤ M`, and let the Hilbert space be
identified with the `L²` space of a finite measure. Suppose that `|f| ≤ g` implies

* `|(1 + r (u' + M))⁻¹ f| ≤ (1 + r (u + M))⁻¹ g` for all small `r > 0`, and
* `|(M - T) f| ≤ (M - T) g`.

Then `|e^{-t H'} f| ≤ e^{-t H} g` (`LGT.dominated_expOp`), and for a bounded operator `Γ` that
preserves the functions that are not negative

`|Tr (e^{-β H'} Γ)| ≤ Tr (e^{-β H} Γ)`
  (`LGT.IsThermalFamily.norm_twistedPartition_le_of_dominated`).

*Proof.* `w = (1 + r H)⁻¹ f` is the fixed point of the contraction
`x ↦ (1 + r (u + M))⁻¹ (f + r (M - T) x)`, for `r M < 1`, so the domination passes to the
resolvents, and to `e^{-t H} = lim (1 + (t/n) H)^{-n}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

variable {Z η η' : Type*} {u u' : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β z z' : ℝ}
  {ψ : η → ℓ²(Z, ℂ)} {ψ' : η' → ℓ²(Z, ℂ)} {lam p : η → ℝ} {lam' p' : η' → ℝ}
  {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {J : ℓ²(Z, ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- The iteration for the resolvent of `u + T`, from the resolvent of `u + M`. -/
theorem tendsto_iterate_resOp {v : HilbertBasis η ℂ ℓ²(Z, ℂ)}
    (hv : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x) (hlam : ∀ k, 0 ≤ lam k)
    (hu : ∀ x, 0 ≤ u x) {M r : ℝ} (hTM : ‖T‖ ≤ M) (hr : 0 < r) (hrM : r * M < 1)
    {R : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hR : ∀ f x, R f x = ((1 + r * (u x + M))⁻¹ : ℝ) * f x) (f : ℓ²(Z, ℂ)) :
    Tendsto (fun j : ℕ ↦ (fun x ↦ R (f + (r : ℂ) • ((M : ℂ) • x - T x)))^[j] 0) atTop
      (𝓝 (resOp v hlam hr.le f)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hTM
  set w := resOp v hlam hr.le f with hw
  have hpos : ∀ x, 0 < 1 + r * (u x + M) := fun x ↦ by
    have := mul_nonneg hr.le (add_nonneg (hu x) hM)
    linarith
  -- the fixed point
  have hfix : R (f + (r : ℂ) • ((M : ℂ) • w - T w)) = w := by
    refine lp.ext (funext fun x ↦ ?_)
    have h1 := resOp_eq hv hlam hr.le f x
    rw [← hw] at h1
    have h2 : (f + (r : ℂ) • ((M : ℂ) • w - T w)) x = ((1 + r * (u x + M) : ℝ) : ℂ) * w x := by
      change f x + r * (M * w x - T w x) = _
      rw [← h1]
      push_cast
      ring
    rw [hR, h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hpos x).ne',
      Complex.ofReal_one, one_mul]
  have hRn : ∀ f, ‖R f‖ ≤ (1 + r * M)⁻¹ * ‖f‖ := fun f ↦ by
    have h1 : ‖R f‖ ^ 2 ≤ ((1 + r * M)⁻¹ * ‖f‖) ^ 2 := by
      rw [← tsum_norm_sq, mul_pow, ← tsum_norm_sq f, ← tsum_mul_left]
      refine (summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_)
        ((summable_norm_sq _).mul_left _)
      rw [hR, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hpos x)).le]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.2 (hpos x)).le ?_ 2)
        (sq_nonneg _)
      refine inv_anti₀ (by positivity) ?_
      nlinarith [mul_nonneg hr.le (hu x)]
    exact le_of_sq_le_sq h1 (by positivity)
  set c : ℝ := (1 + r * M)⁻¹ * (r * (2 * M)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    rw [hc, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hstep : ∀ x, ‖R (f + (r : ℂ) • ((M : ℂ) • x - T x)) - w‖ ≤ c * ‖x - w‖ := fun x ↦ by
    nth_rewrite 1 [← hfix]
    rw [← map_sub]
    have h1 : f + (r : ℂ) • ((M : ℂ) • x - T x) - (f + (r : ℂ) • ((M : ℂ) • w - T w)) =
        (r : ℂ) • ((M : ℂ) • (x - w) - T (x - w)) := by
      rw [map_sub]
      module
    rw [h1]
    refine (hRn _).trans ?_
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hr.le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
    have h2 := (T.le_opNorm (x - w)).trans (mul_le_mul_of_nonneg_right hTM (norm_nonneg _))
    linarith
  have hiter : ∀ j : ℕ,
      ‖(fun x ↦ R (f + (r : ℂ) • ((M : ℂ) • x - T x)))^[j] 0 - w‖ ≤ c ^ j * ‖w‖ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hc0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hiter ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖w‖

section Domination

variable {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} {v' : HilbertBasis η' ℂ ℓ²(Z, ℂ)}
  (hv : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x) (hlam : ∀ k, 0 ≤ lam k)
  (hv' : ∀ k x, (u' x : ℂ) * v' k x + T (v' k) x = lam' k * v' k x) (hlam' : ∀ k, 0 ≤ lam' k)
  (hu : ∀ x, 0 ≤ u x) (hu' : ∀ x, 0 ≤ u' x) {M : ℝ} (hTM : ‖T‖ ≤ M)
  (hRR : ∀ r, 0 < r → ∀ f g f' g' : ℓ²(Z, ℂ), Dominated J f g →
    (∀ x, f' x = ((1 + r * (u' x + M))⁻¹ : ℝ) * f x) →
      (∀ x, g' x = ((1 + r * (u x + M))⁻¹ : ℝ) * g x) → Dominated J f' g')
  (hTT : ∀ f g, Dominated J f g → Dominated J ((M : ℂ) • f - T f) ((M : ℂ) • g - T g))

include hv hv' hu hu' hTM hRR hTT

/-- The domination passes to the resolvents. -/
theorem dominated_resOp {r : ℝ} (hr : 0 < r) (hrM : r * M < 1) {f g : ℓ²(Z, ℂ)}
    (h : Dominated J f g) : Dominated J (resOp v' hlam' hr.le f) (resOp v hlam hr.le g) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hTM
  have hbd : ∀ {u : Z → ℝ}, (∀ x, 0 ≤ u x) → ∀ x, |(1 + r * (u x + M))⁻¹| ≤ 1 := fun hu x ↦ by
    have h1 := mul_nonneg hr.le (add_nonneg (hu x) hM)
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine Dominated.of_tendsto (tendsto_iterate_resOp hv' hlam' hu' hTM hr hrM
    (R := mulOp _ 1 (hbd hu')) (fun f x ↦ mulOp_apply ..) f)
    (tendsto_iterate_resOp hv hlam hu hTM hr hrM (R := mulOp _ 1 (hbd hu))
      (fun f x ↦ mulOp_apply ..) g) (.of_forall fun j ↦ ?_)
  induction j with
  | zero => exact Dominated.zero
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hRR r hr _ _ _ _ (h.add ((hTT _ _ ih).smul (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]))) (fun x ↦ mulOp_apply ..)
      fun x ↦ mulOp_apply ..

/-- **Domination of the semigroups**: `|f| ≤ g` implies `|e^{-t H'} f| ≤ e^{-t H} g`. -/
theorem dominated_expOp {t : ℝ} (ht : 0 < t) {f g : ℓ²(Z, ℂ)} (h : Dominated J f g) :
    Dominated J (expOp v' hlam' ht.le f) (expOp v hlam ht.le g) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, t / ((n + 1 : ℕ) : ℝ) * M < 1 := by
    have h1 : Tendsto (fun n : ℕ ↦ t / ((n + 1 : ℕ) : ℝ) * M) atTop (𝓝 (0 * M)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)).mul_const M
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds one_pos)
  refine Dominated.of_tendsto (tendsto_resOp_pow v' hlam' ht.le f)
    (tendsto_resOp_pow v hlam ht.le g) ?_
  filter_upwards [hsmall] with n hn
  have hr : 0 < t / ((n + 1 : ℕ) : ℝ) := div_pos ht (Nat.cast_pos.2 n.succ_pos)
  have key : ∀ m : ℕ, Dominated J
      (specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam' hr.le m) f)
      (specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam hr.le m) g) := fun m ↦ by
    induction m with
    | zero =>
      have h1 : specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ 0) 1
          (abs_inv_pow_le hlam hr.le 0) g = g :=
        v.repr.injective (lp.ext (funext fun k ↦ by rw [repr_specOp]; simp))
      have h2 : specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ 0) 1
          (abs_inv_pow_le hlam' hr.le 0) f = f :=
        v'.repr.injective (lp.ext (funext fun k ↦ by rw [repr_specOp]; simp))
      rwa [h1, h2]
    | succ m ih =>
      rw [← specOp_specOp v (abs_inv_one_add_le hlam hr.le) (abs_inv_pow_le hlam hr.le m)
        (abs_inv_pow_le hlam hr.le (m + 1)) fun k ↦ pow_succ' _ _,
        ← specOp_specOp v' (abs_inv_one_add_le hlam' hr.le) (abs_inv_pow_le hlam' hr.le m)
        (abs_inv_pow_le hlam' hr.le (m + 1)) fun k ↦ pow_succ' _ _]
      exact dominated_resOp hv hlam hv' hlam' hu hu' hTM hRR hTT hr hn ih
  exact key (n + 1)

end Domination

/-- **Domination of the traces.** Let `|f| ≤ g` imply `|(1 + r (u' + c))⁻¹ f| ≤ (1 + r (u + c))⁻¹ g`
for `r > 0`, `c ≥ 0`, and `|(M - T) f| ≤ (M - T) g`, with `‖T‖ ≤ M`, and `|Γ f| ≤ Γ g`. Then
`|Tr (e^{-β (u' + T)} Γ)| ≤ Re Tr (e^{-β (u + T)} Γ)`. -/
theorem IsThermalFamily.norm_twistedPartition_le_of_dominated
    (h : IsThermalFamily u T β ψ lam p z) (h' : IsThermalFamily u' T β ψ' lam' p' z')
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hψ' : ∀ x, HasSum (fun k ↦ ‖⟪ψ' k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (hβ : 0 < β)
    (hu : ∀ x, 0 ≤ u x) (hu' : ∀ x, 0 ≤ u' x) {M : ℝ} (hTM : ‖T‖ ≤ M)
    (hRR : ∀ c r, 0 ≤ c → 0 < r → ∀ f g f' g' : ℓ²(Z, ℂ), Dominated J f g →
      (∀ x, f' x = ((1 + r * (u' x + c))⁻¹ : ℝ) * f x) →
        (∀ x, g' x = ((1 + r * (u x + c))⁻¹ : ℝ) * g x) → Dominated J f' g')
    (hTT : ∀ f g, Dominated J f g → Dominated J ((M : ℂ) • f - T f) ((M : ℂ) • g - T g))
    {Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hΓ : ∀ f g, Dominated J f g → Dominated J (Γ f) (Γ g)) :
    ‖twistedPartition β ψ' lam' Γ‖ ≤ (twistedPartition β ψ lam Γ).re := by
  obtain ⟨v, hv⟩ := h.exists_hilbertBasis hψ
  obtain ⟨v', hv'⟩ := h'.exists_hilbertBasis hψ'
  have hM : 0 ≤ M := (norm_nonneg _).trans hTM
  have hlam : ∀ k, 0 ≤ lam k + M := fun k ↦ by linarith [h.neg_le_eigenvalue hu k]
  have hlam' : ∀ k, 0 ≤ lam' k + M := fun k ↦ by linarith [h'.neg_le_eigenvalue hu' k]
  have h1 := h.add_smul_one M
  have h1' := h'.add_smul_one M
  set T₁ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) := T + (M : ℂ) • 1 with hT₁
  have hT₁M : ‖T₁‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
    have h2 : ‖(1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith
  have hdom : ∀ f g, Dominated J f g →
      Dominated J (expOp v' hlam' hβ.le f) (expOp v hlam hβ.le g) := fun f g hfg ↦
    dominated_expOp (T := T₁) (M := 2 * M) (fun k x ↦ by rw [hv]; exact h1.eigen k x) hlam
      (fun k x ↦ by rw [hv']; exact h1'.eigen k x) hlam' hu hu' hT₁M
      (fun r hr f g f' g' ↦ hRR _ r (by positivity) hr f g f' g')
      (fun f g hfg ↦ by
        have h2 : ∀ f : ℓ²(Z, ℂ), ((2 * M : ℝ) : ℂ) • f - T₁ f = (M : ℂ) • f - T f := fun f ↦ by
          change ((2 * M : ℝ) : ℂ) • f - (T f + (M : ℂ) • f) = _
          push_cast
          module
        rw [h2, h2]
        exact hTT f g hfg) hβ hfg
  -- the phase of the trace
  obtain ⟨ζ, hζ1, hζ⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * twistedPartition β ψ' lam' Γ =
      (‖twistedPartition β ψ' lam' Γ‖ : ℂ) := by
    by_cases h0 : twistedPartition β ψ' lam' Γ = 0
    · exact ⟨1, norm_one, by rw [h0]; simp⟩
    · refine ⟨(‖twistedPartition β ψ' lam' Γ‖ : ℂ) / twistedPartition β ψ' lam' Γ, ?_,
        div_mul_cancel₀ _ h0⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  -- the trace of the difference
  set w : η ⊕ η' → ℝ := Sum.elim (fun k ↦ Real.exp (-(β * (lam k + M))))
    fun k ↦ -Real.exp (-(β * (lam' k + M))) with hw
  set φ : η ⊕ η' → ℓ²(Z, ℂ) := Sum.elim ψ ψ' with hφ
  set χ : η ⊕ η' → ℓ²(Z, ℂ) := Sum.elim (fun k ↦ ContinuousLinearMap.adjoint Γ (ψ k))
    fun k ↦ (starRingEnd ℂ ζ) • ContinuousLinearMap.adjoint Γ (ψ' k) with hχ
  have hφ1 : ∀ k, ‖φ k‖ = 1 := by
    rintro (k | k)
    exacts [h.orthonormal.1 k, h'.orthonormal.1 k]
  have hs : ∀ {F : η → ℂ} {F' : η' → ℂ} {G : η ⊕ η' → ℂ} {a b : ℂ},
      HasSum (fun k ↦ (Real.exp (-(β * (lam k + M))) : ℂ) * F k) a →
      HasSum (fun k ↦ (Real.exp (-(β * (lam' k + M))) : ℂ) * F' k) b →
      (∀ k, G (.inl k) = F k) → (∀ k, G (.inr k) = ζ * F' k) →
      HasSum (fun k ↦ (w k : ℂ) * G k) (a - ζ * b) := fun {F F' G a b} ha hb h2 h3 ↦ by
    rw [sub_eq_add_neg]
    refine HasSum.sum ?_ ?_
    · refine ha.congr_fun fun k ↦ ?_
      change _ * G (.inl k) = _
      rw [h2]
      rfl
    · refine (hb.mul_left ζ).neg.congr_fun fun k ↦ ?_
      change _ * G (.inr k) = _
      rw [h3]
      change ((-Real.exp (-(β * (lam' k + M))) : ℝ) : ℂ) * _ = _
      push_cast
      ring
  have hsw : Summable fun k ↦ |w k| := by
    refine (HasSum.sum (f := fun k ↦ |w k|) (h1.summable_exp.hasSum.congr_fun fun k ↦ ?_)
      (h1'.summable_exp.hasSum.congr_fun fun k ↦ ?_)).summable
    · exact abs_of_pos (Real.exp_pos _)
    · change |-Real.exp _| = _
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
  have hχ1 : ∀ k, ‖χ k‖ ≤ ‖ContinuousLinearMap.adjoint Γ‖ := by
    rintro (k | k)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h.orthonormal.1, mul_one])
    · change ‖(starRingEnd ℂ ζ) • ContinuousLinearMap.adjoint Γ (ψ' k)‖ ≤ _
      rw [norm_smul, RCLike.norm_conj, hζ1, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h'.orthonormal.1, mul_one])
  have key := re_tsum_inner_nonneg_of_indicator (ρ := ρ) hsw (ψ := fun k ↦ J (φ k))
    (χ := fun k ↦ J (χ k)) (C := ‖ContinuousLinearMap.adjoint Γ‖)
    (fun k ↦ by rw [J.norm_map, hφ1]) (fun k ↦ by rw [J.norm_map]; exact hχ1 k) fun {S} hS ↦ by
      set e := J.symm (indicatorL2 ρ hS) with he
      have hJe : J e = indicatorL2 ρ hS := J.apply_symm_apply _
      have h2 := hasSum_inner_expOp v hlam hβ.le e (Γ e)
      have h3 := hasSum_inner_expOp v' hlam' hβ.le e (Γ e)
      rw [hv] at h2
      rw [hv'] at h3
      rw [(hs (G := fun k ↦ ⟪indicatorL2 ρ hS, J (φ k)⟫_ℂ * ⟪J (χ k), indicatorL2 ρ hS⟫_ℂ) h2 h3
        (fun k ↦ ?_) fun k ↦ ?_).tsum_eq]
      · have h4 := hdom _ _ (hΓ e e (Dominated.of_mem_posCone
          (symm_indicatorL2_mem_posCone hS))) |>.norm_le S hS
        rw [← hJe, J.inner_map_map, J.inner_map_map] at h4
        rw [Complex.sub_re, sub_nonneg]
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, hζ1, one_mul]
        exact h4
      · change ⟪indicatorL2 ρ hS, J (ψ k)⟫_ℂ *
          ⟪J (ContinuousLinearMap.adjoint Γ (ψ k)), indicatorL2 ρ hS⟫_ℂ = _
        rw [← hJe, J.inner_map_map, J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
      · change ⟪indicatorL2 ρ hS, J (ψ' k)⟫_ℂ * ⟪J ((starRingEnd ℂ ζ) •
          ContinuousLinearMap.adjoint Γ (ψ' k)), indicatorL2 ρ hS⟫_ℂ = _
        rw [← hJe, J.inner_map_map, J.inner_map_map, inner_smul_left, Complex.conj_conj,
          ContinuousLinearMap.adjoint_inner_left]
        ring
  have h2 : ∀ {ζ' : Type _} (ψ : ζ' → ℓ²(Z, ℂ)) (lam : ζ' → ℝ) k,
      (Real.exp (-(β * (lam k + M))) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ =
        (Real.exp (-(β * M)) : ℂ) * ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ) :=
    fun ψ lam k ↦ by
      rw [show -(β * (lam k + M)) = -(β * M) + -(β * lam k) by ring, Real.exp_add]
      push_cast
      ring
  have h3 := (h1.summable_twistedPartition Γ).hasSum
  have h3' := (h1'.summable_twistedPartition Γ).hasSum
  rw [(hs (G := fun k ↦ ⟪J (χ k), J (φ k)⟫_ℂ) h3 h3' (fun k ↦ ?_) fun k ↦ ?_).tsum_eq] at key
  · rw [tsum_congr (h2 ψ lam)] at key
    have h4 : ∑' k, (Real.exp (-(β * (lam' k + M))) : ℂ) * ⟪ψ' k, Γ (ψ' k)⟫_ℂ =
        (Real.exp (-(β * M)) : ℂ) * twistedPartition β ψ' lam' Γ := by
      rw [twistedPartition, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [show -(β * (lam' k + M)) = -(β * M) + -(β * lam' k) by ring, Real.exp_add]
      push_cast
      ring
    rw [h4, tsum_mul_left, ← twistedPartition, mul_left_comm, hζ, ← mul_sub,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] at key
    have h5 := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 key
    linarith
  · change ⟪J (ContinuousLinearMap.adjoint Γ (ψ k)), J (ψ k)⟫_ℂ = _
    rw [J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  · change ⟪J ((starRingEnd ℂ ζ) • ContinuousLinearMap.adjoint Γ (ψ' k)), J (ψ' k)⟫_ℂ = _
    rw [J.inner_map_map, inner_smul_left, Complex.conj_conj, ContinuousLinearMap.adjoint_inner_left]

end LGT
