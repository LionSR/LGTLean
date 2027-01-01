/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent
import LGTLean.Net.ThermalFamily
import LGTLean.Reduction.FluxTailDynamics

/-!
# Existence of the Gibbs state of a bounded perturbation of a diagonal operator

Let `u ≥ 0` be a function on a set `Z` with `∑_x e^{-β u(x)} < ∞`, `β > 0`, and let `T` be a bounded
self-adjoint operator of `ℓ²(Z)`. Then `H = u + T` has an orthonormal basis of eigenvectors, and
`∑_k e^{-β λ_k} ≤ e^{β ‖T‖} ∑_x e^{-β u(x)}`, so that the Gibbs state `e^{-β H} / z` exists. More
generally this holds on every closed subspace `𝓥 ≠ 0` that is invariant under `T` and under the
bounded functions of `u`, for example the gauge-invariant functions
(`LGT.exists_isThermalFamily`). There is no bound on the size of `T`.

*Proof.* The operator `R = D (1 + D T D)⁻¹ D`, `D = (u + s)^{-1/2}`, is compact for a large number
`s`, and it is the inverse of `u + T + s`. The bound of the partition function is Jensen's
inequality for the probabilities `|ψ_k(x)|²` and Bessel's inequality.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

universe v

variable {Z : Type v}

theorem norm_mulOp_apply_le (G : Z → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C) (hC : 0 ≤ C)
    (ψ : ℓ²(Z, ℂ)) : ‖mulOp G C hG ψ‖ ≤ C * ‖ψ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← FluxTail.tsum_norm_sq, ← FluxTail.tsum_norm_sq ψ, ← tsum_mul_left]
  refine (FluxTail.summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_)
    ((FluxTail.summable_norm_sq ψ).mul_left _)
  rw [mulOp_apply, norm_mul, mul_pow, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (sq_nonneg _)

/-- **Multiplication by a function that tends to zero is compact.** -/
theorem isCompactOperator_mulOp (G : Z → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C)
    (hfin : ∀ δ, 0 < δ → {x | δ < |G x|}.Finite) : IsCompactOperator (mulOp G C hG) := by
  classical
  have hcl : IsClosed {A : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) | IsCompactOperator A} :=
    isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ ↦ ?_)
  set F := (hfin (δ / 2) (half_pos hδ)).toFinset with hF
  set B : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) :=
    ∑ x ∈ F, InnerProductSpace.rankOne ℂ ((G x : ℂ) • ketL2 x) (ketL2 x) with hB
  have hG' : ∀ x, |if x ∈ F then 0 else G x| ≤ δ / 2 := fun x ↦ by
    split_ifs with hx
    · simpa using (half_pos hδ).le
    · by_contra! h1
      exact hx ((hfin _ (half_pos hδ)).mem_toFinset.2 h1)
  have hBx : ∀ ψ x, B ψ x = if x ∈ F then (G x : ℂ) * ψ x else 0 := fun ψ x ↦ by
    simp only [hB, sum_apply, InnerProductSpace.rankOne_apply, inner_ketL2, lp.coeFn_sum,
      Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply, mul_ite, mul_one,
      mul_zero, mul_comm, ite_mul, zero_mul, Finset.sum_ite_eq]
  have h1 : mulOp G C hG - B = mulOp (fun x ↦ if x ∈ F then 0 else G x) (δ / 2) hG' := by
    ext ψ x
    change (G x : ℂ) * ψ x - B ψ x = ((if x ∈ F then 0 else G x : ℝ) : ℂ) * ψ x
    rw [hBx]
    split_ifs <;> simp
  refine ⟨B, ?_, ?_⟩
  · refine Finset.sum_induction _ (fun A : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) ↦ IsCompactOperator A)
      (fun _ _ h h' ↦ h.add h') isCompactOperator_zero fun x _ ↦ ?_
    exact (isCompactOperator_id.comp_clm (innerSL ℂ (ketL2 x))).clm_comp
      ((1 : ℂ →L[ℂ] ℂ).smulRight ((G x : ℂ) • ketL2 x))
  · rw [dist_eq_norm, h1]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hδ).le
      (norm_mulOp_apply_le _ _ hG' (half_pos hδ).le)) (half_lt_self hδ)

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ}

/-- **The partition function** of eigenvectors of `u + T` is at most `e^{β ‖T‖} ∑_x e^{-β u(x)}`. -/
theorem sum_exp_neg_eigenvalue_le (hu : ∀ x, 0 ≤ u x) (hβ : 0 < β)
    (hs : Summable fun x ↦ Real.exp (-(β * u x))) {η : Type*} {ψ : η → ℓ²(Z, ℂ)} {lam : η → ℝ}
    (hψ : Orthonormal ℂ ψ) (h : ∀ k x, u x * ψ k x + T (ψ k) x = lam k * ψ k x) (F : Finset η) :
    ∑ k ∈ F, Real.exp (-(β * lam k)) ≤ Real.exp (β * ‖T‖) * ∑' x, Real.exp (-(β * u x)) := by
  have hle1 : ∀ x, Real.exp (-(β * u x)) ≤ 1 := fun x ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le (hu x)))
  have h1 : ∀ k, Summable fun x ↦ ‖ψ k x‖ ^ 2 * Real.exp (-(β * u x)) := fun k ↦
    (FluxTail.summable_norm_sq (ψ k)).of_nonneg_of_le (fun x ↦ by positivity)
      fun x ↦ mul_le_of_le_one_right (sq_nonneg _) (hle1 x)
  -- Jensen's inequality for one eigenvector
  have h2 : ∀ k, Real.exp (-(β * lam k)) ≤
      Real.exp (β * ‖T‖) * ∑' x, ‖ψ k x‖ ^ 2 * Real.exp (-(β * u x)) := fun k ↦ by
    have h3 := hasSum_potential_of_eigen (hψ.1 k) (h k)
    set m := lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re with hm
    have h4 := FluxTail.hasSum_norm_sq (ψ k)
    rw [hψ.1, one_pow] at h4
    have h5 : HasSum (fun x ↦ ‖ψ k x‖ ^ 2 * (Real.exp (-(β * m)) * (1 - β * (u x - m))))
        (Real.exp (-(β * m)) * ((1 + β * m) * 1 - β * m)) :=
      (((h4.mul_left (1 + β * m)).sub (h3.mul_left β)).mul_left _).congr_fun fun x ↦ by ring
    have h6 : Real.exp (-(β * m)) ≤ ∑' x, ‖ψ k x‖ ^ 2 * Real.exp (-(β * u x)) := by
      have h7 := hasSum_le (fun x ↦ mul_le_mul_of_nonneg_left (?_ :
        Real.exp (-(β * m)) * (1 - β * (u x - m)) ≤ Real.exp (-(β * u x)))
          (sq_nonneg ‖ψ k x‖)) h5 (h1 k).hasSum
      · refine le_trans (le_of_eq ?_) h7
        ring
      · have h8 := Real.add_one_le_exp (-(β * (u x - m)))
        calc _ ≤ Real.exp (-(β * m)) * Real.exp (-(β * (u x - m))) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              linarith
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h9 := (abs_le.1 (abs_re_inner_le T (ψ k))).1
    rw [hψ.1, one_pow, mul_one] at h9
    calc _ ≤ Real.exp (β * ‖T‖) * Real.exp (-(β * m)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left (show m - ‖T‖ ≤ lam k by linarith) hβ.le
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun k _ ↦ h1 k]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (summable_sum fun k _ ↦ h1 k).tsum_le_tsum (fun x ↦ ?_) hs
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  have h3 := hψ.sum_inner_products_le (x := ketL2 x) (s := F)
  rw [orthonormal_ketL2.1, one_pow] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h3
  rw [norm_inner_symm, inner_ketL2]

/-- **The entropy of the Gibbs state is finite** if the potential has a finite partition function at
the inverse temperature `β / 2`. -/
theorem IsThermalFamily.entropy_ne_top (hu : ∀ x, 0 ≤ u x) (hβ : 0 < β)
    (hs : Summable fun x ↦ Real.exp (-(β / 2 * u x))) {η : Type*} {ψ : η → ℓ²(Z, ℂ)}
    {lam p : η → ℝ} {z : ℝ} (h : IsThermalFamily u T β ψ lam p z) :
    ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) ≠ ⊤ := by
  have h1 := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le)
    (sum_exp_neg_eigenvalue_le hu (half_pos hβ) hs h.orthonormal h.eigen)
  have h2 : ∀ k, Real.negMulLog (p k) ≤
      2 / z * Real.exp (-(β / 2 * lam k)) + Real.log z * p k := fun k ↦ by
    rw [h.negMulLog_weight, h.weight_eq]
    have h3 := (Real.add_one_le_exp (β / 2 * lam k)).trans' (le_add_of_nonneg_right zero_le_one)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(β * lam k))).le
    rw [← Real.exp_add, show β / 2 * lam k + -(β * lam k) = -(β / 2 * lam k) by ring] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (div_pos two_pos h.pos).le
    calc _ = 2 / z * (β / 2 * lam k * Real.exp (-(β * lam k))) +
          Real.log z * (Real.exp (-(β * lam k)) / z) := by ring
      _ ≤ _ := by linarith
  have h3 : ∀ k, 0 ≤ Real.negMulLog (p k) := fun k ↦
    Real.negMulLog_nonneg (h.weight_pos k).le (h.weight_le_one k)
  have h4 := ((h1.mul_left (2 / z)).add (h.hasSum.summable.mul_left (Real.log z))).of_nonneg_of_le
    h3 h2
  rw [← ENNReal.ofReal_tsum_of_nonneg h3 h4]
  exact ENNReal.ofReal_ne_top

theorem sum_exp_neg_sum_le {E κ : Type*} [Fintype E] {u : E → κ → ℝ}
    (h : ∀ e, Summable fun k ↦ Real.exp (-(β * u e k))) (F : Finset (E → κ)) :
    ∑ k ∈ F, Real.exp (-(β * ∑ e, u e (k e))) ≤ ∏ e, ∑' k, Real.exp (-(β * u e k)) := by
  classical
  have h1 : ∀ k : E → κ, Real.exp (-(β * ∑ e, u e (k e))) =
      ∏ e, Real.exp (-(β * u e (k e))) := fun k ↦ by
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  simp only [h1]
  calc ∑ k ∈ F, ∏ e, Real.exp (-(β * u e (k e)))
      ≤ ∑ k ∈ Fintype.piFinset fun e ↦ F.image fun k ↦ k e, ∏ e, Real.exp (-(β * u e (k e))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Fintype.mem_piFinset.2 fun e ↦
          Finset.mem_image_of_mem _ hk) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    _ = ∏ e, ∑ k ∈ F.image fun k ↦ k e, Real.exp (-(β * u e k)) := by
        rw [Finset.prod_univ_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        fun e _ ↦ (h e).sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le

/-- **The partition function of finitely many independent sites is finite.** -/
theorem summable_exp_neg_sum {E κ : Type*} [Fintype E] {u : E → κ → ℝ}
    (h : ∀ e, Summable fun k ↦ Real.exp (-(β * u e k))) :
    Summable fun k : E → κ ↦ Real.exp (-(β * ∑ e, u e (k e))) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (sum_exp_neg_sum_le h)

/-- The partition function of a finite set of sites is at most the product of those of the sites. -/
theorem tsum_exp_neg_sum_le {E κ : Type*} [Fintype E] {u : E → κ → ℝ}
    (h : ∀ e, Summable fun k ↦ Real.exp (-(β * u e k))) :
    ∑' k : E → κ, Real.exp (-(β * ∑ e, u e (k e))) ≤ ∏ e, ∑' k, Real.exp (-(β * u e k)) :=
  (summable_exp_neg_sum h).tsum_le_of_sum_le (sum_exp_neg_sum_le h)

/-- **The Gibbs state exists.** Let `u ≥ 0` with `∑_x e^{-β u(x)} < ∞`, `β > 0`, let `T` be bounded
and self-adjoint, and let `𝓥 ≠ 0` be a closed subspace invariant under `T` and under
multiplication by the bounded functions of `u`. There is an orthonormal basis of `𝓥` of
eigenvectors of `u + T` with a finite partition function. -/
theorem exists_isThermalFamily (hu : ∀ x, 0 ≤ u x) (hβ : 0 < β)
    (hs : Summable fun x ↦ Real.exp (-(β * u x))) (hT : IsSelfAdjoint T)
    (𝓥 : Submodule ℂ ℓ²(Z, ℂ)) (h𝓥 : IsClosed (𝓥 : Set ℓ²(Z, ℂ))) (h𝓥0 : 𝓥 ≠ ⊥)
    (h𝓥T : ∀ x ∈ 𝓥, T x ∈ 𝓥)
    (h𝓥u : ∀ (g : ℝ → ℝ) (C : ℝ) (hC : ∀ x, |g (u x)| ≤ C), ∀ x ∈ 𝓥,
      mulOp (fun x ↦ g (u x)) C hC x ∈ 𝓥) :
    ∃ (η : Type v) (ψ : η → ℓ²(Z, ℂ)) (lam p : η → ℝ) (z : ℝ), IsThermalFamily u T β ψ lam p z ∧
      (∀ k, ψ k ∈ 𝓥) ∧ (∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) ∧
      z ≤ Real.exp (β * ‖T‖) * ∑' x, Real.exp (-(β * u x)) := by
  -- the diagonal operator
  set s : ℝ := 2 * ‖T‖ + 1 with hs'
  have hs0 : 0 < s := by positivity
  have hus : ∀ x, 0 < u x + s := fun x ↦ add_pos_of_nonneg_of_pos (hu x) hs0
  set g : ℝ → ℝ := fun t ↦ (√(t + s))⁻¹ with hg
  have hg0 : ∀ x, 0 < g (u x) := fun x ↦ inv_pos.2 (Real.sqrt_pos.2 (hus x))
  have hg2 : ∀ x, g (u x) * g (u x) = (u x + s)⁻¹ := fun x ↦ by
    rw [hg]
    simp only
    rw [← mul_inv, Real.mul_self_sqrt (hus x).le]
  have hgC : ∀ x, |g (u x)| ≤ (√s)⁻¹ := fun x ↦ by
    rw [abs_of_pos (hg0 x)]
    exact inv_anti₀ (Real.sqrt_pos.2 hs0) (Real.sqrt_le_sqrt (by linarith [hu x]))
  set D := mulOp (fun x ↦ g (u x)) (√s)⁻¹ hgC with hD
  have hDx : ∀ ψ x, D ψ x = (g (u x) : ℂ) * ψ x := fun _ _ ↦ rfl
  have hDsa : IsSelfAdjoint D := isSelfAdjoint_mulOp _ _ _
  have hDn : ∀ ψ, ‖D ψ‖ ≤ (√s)⁻¹ * ‖ψ‖ := norm_mulOp_apply_le _ _ _ (by positivity)
  have hDc : IsCompactOperator D := by
    refine isCompactOperator_mulOp _ _ _ fun δ hδ ↦ ?_
    have h1 := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-(β * (δ ^ 2)⁻¹))))
    refine (Filter.eventually_cofinite.1 h1).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ.le))
    rw [abs_of_pos (hg0 x)] at hx
    have h2 : δ ^ 2 ≤ (u x + s)⁻¹ := by
      rw [← hg2, sq]
      exact mul_self_le_mul_self hδ.le hx.le
    have h3 := inv_anti₀ (by positivity) h2
    rw [inv_inv] at h3
    linarith
  -- the inverse of `1 + D T D`
  set B := D * T * D with hB
  have hBn : ‖-B‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := ‖T‖ / s) (by positivity)
      fun ψ ↦ ?_) ((div_lt_one hs0).2 (by linarith [norm_nonneg T]))
    calc ‖D (T (D ψ))‖ ≤ (√s)⁻¹ * ‖T (D ψ)‖ := hDn _
      _ ≤ (√s)⁻¹ * (‖T‖ * ((√s)⁻¹ * ‖ψ‖)) := by
          gcongr
          exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDn ψ) (norm_nonneg T))
      _ = ‖T‖ * ((√s)⁻¹ * (√s)⁻¹) * ‖ψ‖ := by ring
      _ = ‖T‖ / s * ‖ψ‖ := by rw [← mul_inv, Real.mul_self_sqrt hs0.le, div_eq_mul_inv]
  have hBn' : ‖B‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ψ ↦ ?_
    calc ‖D (T (D ψ))‖ ≤ (√s)⁻¹ * ‖T (D ψ)‖ := hDn _
      _ ≤ (√s)⁻¹ * (‖T‖ * ((√s)⁻¹ * ‖ψ‖)) := by
          gcongr
          exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDn ψ) (norm_nonneg T))
      _ = ‖T‖ * ((√s)⁻¹ * (√s)⁻¹) * ‖ψ‖ := by ring
      _ = ‖T‖ / s * ‖ψ‖ := by rw [← mul_inv, Real.mul_self_sqrt hs0.le, div_eq_mul_inv]
      _ ≤ 1 / 2 * ‖ψ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_iff₀ hs0]
          linarith
  set A : (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))ˣ := Units.oneSub (-B) hBn with hA
  have hAv : ∀ w, A.val w = w + D (T (D w)) := fun w ↦ by
    change (1 - -B) w = _
    rw [sub_neg_eq_add]
    rfl
  set N := A⁻¹.val with hN
  have hAN : ∀ w, A.val (N w) = w := fun w ↦ congrArg (fun F ↦ F w) A.mul_inv
  have hNA : ∀ w, N (A.val w) = w := fun w ↦ congrArg (fun F ↦ F w) A.inv_mul
  have hsymD : ∀ x y, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hDsa.adjoint_eq]
  have hsymT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
  have hsymA : ∀ x y, ⟪A.val x, y⟫_ℂ = ⟪x, A.val y⟫_ℂ := fun x y ↦ by
    rw [hAv, hAv, inner_add_left, inner_add_right, hsymD, hsymT, hsymD]
  have hsymN : ∀ x y, ⟪N x, y⟫_ℂ = ⟪x, N y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← hAN y]
    rw [← hsymA, hAN]
  -- the resolvent on the subspace
  have hD𝓥 : ∀ x ∈ 𝓥, D x ∈ 𝓥 := h𝓥u g _ hgC
  have hA𝓥 : ∀ x ∈ 𝓥, A.val x ∈ 𝓥 := fun x hx ↦ by
    rw [hAv]
    exact 𝓥.add_mem hx (hD𝓥 _ (h𝓥T _ (hD𝓥 _ hx)))
  have : CompleteSpace 𝓥 := h𝓥.completeSpace_coe
  have hN𝓥 : ∀ x ∈ 𝓥, N x ∈ 𝓥 := fun x hx ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := 𝓥.exists_add_mem_mem_orthogonal (N x)
    have h1 : A.val b = x - A.val a := by
      rw [eq_sub_iff_add_eq, add_comm, ← map_add, ← hab, hAN]
    have h2 : A.val b ∈ 𝓥 := h1 ▸ 𝓥.sub_mem hx (hA𝓥 a ha)
    have h3 : ⟪A.val b, A.val b⟫_ℂ = 0 := by
      rw [hsymA, ← hsymA, ← inner_conj_symm, ← hsymA,
        Submodule.inner_right_of_mem_orthogonal (hA𝓥 _ h2) hb, map_zero]
    have h4 : b = 0 := by rw [← hNA b, inner_self_eq_zero.1 h3, map_zero]
    rw [hab, h4, add_zero]
    exact ha
  have hR𝓥 : ∀ x ∈ 𝓥, (D * N * D) x ∈ 𝓥 := fun x hx ↦ hD𝓥 _ (hN𝓥 _ (hD𝓥 _ hx))
  set R : 𝓥 →L[ℂ] 𝓥 := ((D * N * D).comp 𝓥.subtypeL).codRestrict 𝓥 fun x ↦ hR𝓥 _ x.property with hR
  have hRx : ∀ y : 𝓥, ((R y : 𝓥) : ℓ²(Z, ℂ)) = D (N (D y)) := fun _ ↦ rfl
  have hRc : IsCompactOperator R := by
    have h1 : IsCompactOperator ((D * N * D).comp 𝓥.subtypeL) :=
      ((hDc.clm_comp (D * N)).comp_clm 𝓥.subtypeL)
    exact h1.codRestrict (fun x ↦ hR𝓥 _ x.property) h𝓥
  have hRn : ∀ y : 𝓥, 0 ≤ (⟪y, R y⟫_ℂ).re := fun y ↦ by
    rw [Submodule.coe_inner, hRx, ← hsymD]
    set w := N (D (y : ℓ²(Z, ℂ))) with hw
    have h1 : D (y : ℓ²(Z, ℂ)) = w + B w := by rw [← hAN (D y), hAv]; rfl
    rw [h1, inner_add_left, Complex.add_re, inner_self_eq_norm_sq_to_K]
    have h2 : |(⟪B w, w⟫_ℂ).re| ≤ 1 / 2 * ‖w‖ ^ 2 := by
      calc _ ≤ ‖⟪B w, w⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖B w‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ (1 / 2 * ‖w‖) * ‖w‖ := by
            gcongr
            exact (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right hBn' (norm_nonneg w))
        _ = _ := by ring
    have h3 : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by norm_cast
    have h4 := (abs_le.1 h2).1
    change 0 ≤ (((‖w‖ : ℝ) : ℂ) ^ 2).re + _
    rw [h3]
    nlinarith [sq_nonneg ‖w‖]
  have hDi : ∀ y, D y = 0 → y = 0 := fun y hy ↦ lp.ext <| funext fun x ↦ by
    have h1 : D y x = 0 := by rw [hy]; rfl
    rw [hDx] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (hg0 x).ne')
  have hRi : ∀ y, R y = 0 → y = 0 := fun y hy ↦ by
    have h1 := hDi _ ((hRx y).symm.trans (congrArg Subtype.val hy))
    have h2 : D (y : ℓ²(Z, ℂ)) = 0 := by rw [← hAN (D y), h1, map_zero]
    exact Subtype.ext (hDi _ h2)
  obtain ⟨η, v, r, hr, hv, -⟩ := exists_hilbertBasis_of_isCompactOperator hRc
    (fun x y ↦ by
      change ⟪((R x : 𝓥) : ℓ²(Z, ℂ)), (y : ℓ²(Z, ℂ))⟫_ℂ = ⟪(x : ℓ²(Z, ℂ)), ((R y : 𝓥) : ℓ²(Z, ℂ))⟫_ℂ
      rw [hRx, hRx, hsymD, hsymN, hsymD]) hRn hRi
  -- the eigenvectors
  have ho : Orthonormal ℂ fun k ↦ (v k : ℓ²(Z, ℂ)) := v.orthonormal.comp_linearIsometry 𝓥.subtypeₗᵢ
  have heig : ∀ k x, u x * (v k : ℓ²(Z, ℂ)) x + T (v k : ℓ²(Z, ℂ)) x =
      (((r k)⁻¹ - s : ℝ) : ℂ) * (v k : ℓ²(Z, ℂ)) x := fun k x ↦ by
    set f : ℓ²(Z, ℂ) := (v k : ℓ²(Z, ℂ)) with hf
    set w := N (D f) with hw
    have h1 : D w = (r k : ℂ) • f := (hRx (v k)).symm.trans (congrArg Subtype.val (hv k))
    have h2 : w + D (T (D w)) = D f := by rw [← hAv, hAN]
    have h3 : D w = D (D f) - (r k : ℂ) • D (D (T f)) := by
      rw [← map_smul D, ← map_smul D, ← map_smul T, ← h1, ← map_sub, ← h2, add_sub_cancel_right]
    have h4 := congrArg (fun φ : ℓ²(Z, ℂ) ↦ φ x) (h1.symm.trans h3)
    have h5 : (r k : ℂ) * f x = g (u x) * (g (u x) * f x) -
        r k * (g (u x) * (g (u x) * T f x)) := h4
    have h6 : (g (u x) : ℂ) * g (u x) = ((u x : ℂ) + s)⁻¹ := by
      rw [← Complex.ofReal_mul, hg2]
      push_cast
      rfl
    have h7 : (u x : ℂ) + s ≠ 0 := by exact_mod_cast (hus x).ne'
    have h8 : (r k : ℂ) ≠ 0 := by exact_mod_cast (hr k).ne'
    rw [← mul_assoc, ← mul_assoc (g (u x) : ℂ), h6] at h5
    field_simp at h5
    push_cast
    field_simp
    linear_combination h5
  -- the partition function
  have hη : Nonempty η := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    refine h𝓥0 ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)
    have h2 := v.hasSum_repr ⟨x, hx⟩
    exact congrArg Subtype.val (h2.unique hasSum_empty)
  have hsum := sum_exp_neg_eigenvalue_le hu hβ hs ho heig
  have hS := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le) hsum
  set z := ∑' k, Real.exp (-(β * ((r k)⁻¹ - s))) with hz
  have hz0 : 0 < z := hS.tsum_pos (fun k ↦ (Real.exp_pos _).le) hη.some (Real.exp_pos _)
  refine ⟨η, fun k ↦ v k, fun k ↦ (r k)⁻¹ - s,
    fun k ↦ Real.exp (-(β * ((r k)⁻¹ - s))) / z, z, ⟨ho, heig, hz0, fun _ ↦ rfl, ?_⟩,
    fun k ↦ (v k).property, fun x hx ↦ ?_, hS.tsum_le_of_sum_le hsum⟩
  · have h1 := hS.hasSum.div_const z
    rwa [div_self hz0.ne'] at h1
  · have h1 := v.hasSum_inner_mul_inner ⟨x, hx⟩ ⟨x, hx⟩
    have h2 := Complex.hasSum_re h1
    rw [inner_self_eq_norm_sq_to_K] at h2
    have h3 : (((‖(⟨x, hx⟩ : 𝓥)‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2 := by norm_cast
    refine (h3 ▸ h2).congr_fun fun k ↦ ?_
    rw [← inner_conj_symm (⟨x, hx⟩ : 𝓥) (v k), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    rfl

end LGT

end
