/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.PlaquettePainleve
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Loop equations of the one-plaquette integral of `U(N)`

Let `⟨·⟩` be the average with weight `exp(x Re Tr U)` over `U(N)`.  Invariance of the Haar measure
under `U ↦ exp(t X) U`, `X` skew-Hermitian, gives the Schwinger–Dyson equation

`⟨P'(U)(X U) + (x / 2)(Tr (X U) - Tr (U† X)) P(U)⟩ = 0`

for every polynomial `P` in the entries (`schwinger_dyson`), and by linearity for every matrix `X`.
The choices `X = E_{ij}` and `X = 1` give the loop equations

* `N ⟨Tr U⟩ + (x / 2)(⟨Tr U²⟩ - N) = 0` (`loop_one`);
* `N ⟨Tr U²⟩ + ⟨(Tr U)²⟩ + (x / 2)(⟨Tr U³⟩ - ⟨Tr U⟩) = 0` (`loop_two`);
* `N ⟨(Tr U)²⟩ + ⟨Tr U²⟩ + (x / 2)(⟨Tr U Tr U²⟩ - N ⟨Tr U⟩) = 0` (`loop_pair`);
* `⟨Tr U⟩ + (x / 2)(⟨(Tr U)²⟩ - ⟨|Tr U|²⟩) = 0` (`loop_center`).
-/

open Matrix MeasureTheory

open scoped Matrix.Norms.Operator

namespace LGT.OneLink

variable {N : ℕ}

/-- `P'` is the derivative of `P` along every differentiable curve of matrices. -/
structure IsCurveDeriv (P : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (P' : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) : Prop where
  deriv : ∀ (V : ℝ → Matrix (Fin N) (Fin N) ℂ) (V' : Matrix (Fin N) (Fin N) ℂ) (t : ℝ),
    HasDerivAt V V' t → HasDerivAt (fun t ↦ P (V t)) (P' (V t) V') t
  cont : Continuous P
  cont' : ∀ X, Continuous fun W ↦ P' W (X * W)

/-- The weight `exp(x Re Tr U)`. -/
noncomputable def plaqWeight (x : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Complex.exp (x * W.trace.re)

theorem continuous_plaqWeight (x : ℝ) : Continuous (plaqWeight (N := N) x) := by
  have : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ W.trace := continuous_id.matrix_trace
  unfold plaqWeight
  fun_prop

theorem hasDerivAt_trace {V : ℝ → Matrix (Fin N) (Fin N) ℂ} {V' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : HasDerivAt V V' t) : HasDerivAt (fun t ↦ (V t).trace) V'.trace t :=
  ((LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin N) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t h)

theorem hasDerivAt_entry {V : ℝ → Matrix (Fin N) (Fin N) ℂ} {V' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : HasDerivAt V V' t) (i j : Fin N) : HasDerivAt (fun t ↦ V t i j) (V' i j) t :=
  ((LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt t h)

variable (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable {P : Matrix (Fin N) (Fin N) ℂ → ℂ}
  {P' : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ}

/-- The integrand of the Schwinger–Dyson equation. -/
noncomputable def sdTerm (x : ℝ) (P : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (P' : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ)
    (X W : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (P' W (X * W) + x / 2 * ((X * W).trace - (Wᴴ * X).trace) * P W) * plaqWeight x W

theorem continuous_sdTerm (x : ℝ) (hP : IsCurveDeriv P P') (X : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (sdTerm x P P' X) := by
  have h1 := hP.cont
  have h2 := hP.cont' X
  have h3 := continuous_plaqWeight (N := N) x
  have h4 : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ (X * W).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have h5 : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ (Wᴴ * X).trace :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace
  exact (h2.add ((continuous_const.mul (h4.sub h5)).mul h1)).mul h3

omit [μ.IsMulLeftInvariant] in
theorem integrable_unitary {F : Matrix (Fin N) (Fin N) ℂ → ℂ} (hF : Continuous F) :
    Integrable (fun U ↦ F (inclU N U)) μ :=
  Continuous.integrable_of_hasCompactSupport (hF.comp continuous_inclU)
    (HasCompactSupport.of_compactSpace _)

private theorem schwinger_dyson_skew (x : ℝ) (hP : IsCurveDeriv P P')
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = -X) :
    ∫ U, sdTerm x P P' X (inclU N U) ∂μ = 0 := by
  let F : Matrix (Fin N) (Fin N) ℂ → ℂ := fun W ↦ P W * plaqWeight x W
  have hF : Continuous F := hP.cont.mul (continuous_plaqWeight x)
  have hu : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitaryGroup (Fin N) ℂ := fun t ↦ by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      conjTranspose_smul, hX, smul_neg, star_trivial, Matrix.exp_neg]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  let γ : ℝ → unitaryGroup (Fin N) ℂ := fun t ↦ ⟨_, hu t⟩
  have hd : ∀ (t : ℝ) (U : unitaryGroup (Fin N) ℂ),
      HasDerivAt (fun t ↦ F (inclU N (γ t * U))) (sdTerm x P P' X (inclU N (γ t * U))) t := by
    intro t U
    have h1 : HasDerivAt (fun t : ℝ ↦ inclU N (γ t * U)) (X * inclU N (γ t * U)) t := by
      have := (hasDerivAt_exp_smul_const' X t).mul_const (inclU N U)
      rw [mul_assoc] at this
      exact this
    have h2 := hP.deriv _ _ t h1
    have h3 := hasDerivAt_trace h1
    have h4 : HasDerivAt (fun t : ℝ ↦ (inclU N (γ t * U)).trace.re)
        (X * inclU N (γ t * U)).trace.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
    have h5 := ((h4.ofReal_comp.const_mul (x : ℂ)).cexp)
    refine (h2.mul h5).congr_deriv ?_
    set W := inclU N (γ t * U)
    have e : (((X * W).trace.re : ℝ) : ℂ) = ((X * W).trace - (Wᴴ * X).trace) / 2 := by
      have h6 : (Wᴴ * X).trace = -star (X * W).trace := by
        rw [← trace_conjTranspose, conjTranspose_mul, hX, mul_neg, trace_neg, neg_neg]
      rw [h6, sub_neg_eq_add]
      apply Complex.ext <;> simp
    rw [e, sdTerm, plaqWeight]
    ring
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_sdTerm x hP X).comp (continuous_inclU (N := N))).continuousOn
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (x₀ := 0)
    (s := Set.univ) (F := fun t U ↦ F (inclU N (γ t * U)))
    (F' := fun t U ↦ sdTerm x P P' X (inclU N (γ t * U))) (bound := fun _ ↦ C) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ ((hF.comp continuous_inclU).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Continuous.integrable_of_hasCompactSupport ((hF.comp continuous_inclU).comp
      (continuous_const.mul continuous_id)) (HasCompactSupport.of_compactSpace _))
    (((continuous_sdTerm x hP X).comp continuous_inclU).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t _ ↦ hC (γ t * U) (Set.mem_univ _))
    (integrable_const C) (Filter.Eventually.of_forall fun U t _ ↦ hd t U)).2
  have h2 : (fun t ↦ ∫ U, F (inclU N (γ t * U)) ∂μ) = fun _ ↦ ∫ U, F (inclU N U) ∂μ :=
    funext fun t ↦ integral_mul_left_eq_self (fun U ↦ F (inclU N U)) (γ t)
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) _)
  rwa [integral_mul_left_eq_self (fun U ↦ sdTerm x P P' X (inclU N U)) (γ 0)] at h3

/-- **The Schwinger–Dyson equation** of the one-plaquette integral, for every matrix `X`. -/
theorem schwinger_dyson (x : ℝ) (hP : IsCurveDeriv P P') (X : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, sdTerm x P P' X (inclU N U) ∂μ = 0 := by
  let A : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (X - Xᴴ)
  let B : Matrix (Fin N) (Fin N) ℂ := (-Complex.I / 2 : ℂ) • (X + Xᴴ)
  have hA : Aᴴ = -A := by
    simp only [A, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← smul_neg, neg_sub]; congr 1; simp
  have hB : Bᴴ = -B := by
    simp only [B, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    rw [← neg_smul, add_comm]; congr 1; simp [neg_div]
  have hXAB : X = A + Complex.I • B := by
    simp only [A, B, smul_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add, sub_add_add_cancel,
      ← two_smul ℂ X, smul_smul]
    norm_num
  have h : ∀ W, sdTerm x P P' X W = sdTerm x P P' A W + Complex.I * sdTerm x P P' B W := fun W ↦ by
    rw [hXAB]
    simp only [sdTerm, add_mul A, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, map_add,
      map_smul, trace_add, trace_smul, smul_eq_mul]
    ring
  simp only [h]
  rw [integral_add (integrable_unitary μ (continuous_sdTerm x hP A))
    ((integrable_unitary μ (continuous_sdTerm x hP B)).const_mul _), integral_const_mul,
    schwinger_dyson_skew μ x hP hA, schwinger_dyson_skew μ x hP hB]
  simp

/-! ### Loop equations -/

/-- `∫ F(U) exp(x Re Tr U) dU`. -/
noncomputable def plaqInt (x : ℝ) (F : Matrix (Fin N) (Fin N) ℂ → ℂ) : ℂ :=
  ∫ U, F (inclU N U) * plaqWeight x (inclU N U) ∂μ

/-- The derivative of a product. -/
theorem IsCurveDeriv.mul {Q : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {Q' : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ} (hP : IsCurveDeriv P P')
    (hQ : IsCurveDeriv Q Q') :
    IsCurveDeriv (fun W ↦ P W * Q W) fun W ↦ Q W • P' W + P W • Q' W where
  deriv V V' t h := ((hP.deriv V V' t h).mul (hQ.deriv V V' t h)).congr_deriv (by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
  cont := hP.cont.mul hQ.cont
  cont' X := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (hQ.cont.mul (hP.cont' X)).add (hP.cont.mul (hQ.cont' X))

theorem isCurveDeriv_trace :
    IsCurveDeriv (N := N) trace fun _ ↦ Matrix.traceLinearMap (Fin N) ℂ ℂ where
  deriv _ _ _ h := hasDerivAt_trace h
  cont := continuous_id.matrix_trace
  cont' _ := (continuous_const.matrix_mul continuous_id).matrix_trace

theorem isCurveDeriv_entry (i j : Fin N) :
    IsCurveDeriv (fun W ↦ W i j) fun _ ↦ Matrix.entryLinearMap ℂ ℂ i j where
  deriv _ _ _ h := hasDerivAt_entry h i j
  cont := continuous_id.matrix_elem i j
  cont' _ := (continuous_const.matrix_mul continuous_id).matrix_elem i j

/-- The derivative of the entries of `W²`. -/
noncomputable def sqDeriv (i j : Fin N) (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ i j ∘ₗ (LinearMap.mulRight ℂ W + LinearMap.mulLeft ℂ W)

theorem isCurveDeriv_sq (i j : Fin N) : IsCurveDeriv (fun W ↦ (W * W) i j) (sqDeriv i j) where
  deriv V V' t h := (hasDerivAt_entry (h.mul h) i j).congr_deriv rfl
  cont := (continuous_id.matrix_mul continuous_id).matrix_elem i j
  cont' X := by
    have : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ X * W * W + W * (X * W) := by fun_prop
    exact this.matrix_elem i j

/-- The sum over the matrix units. -/
theorem sum_schwinger_dyson (x : ℝ)
    {Q : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ → ℂ}
    {Q' : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ}
    (hQ : ∀ i j, IsCurveDeriv (Q i j) (Q' i j)) :
    ∫ U, ∑ i, ∑ j, sdTerm x (Q i j) (Q' i j) (single i j 1) (inclU N U) ∂μ = 0 := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_unitary μ (continuous_sdTerm x (hQ i j) _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_unitary μ (continuous_sdTerm x (hQ i j) _)]
  exact Finset.sum_eq_zero fun j _ ↦ schwinger_dyson μ x (hQ i j) _

private theorem trace_single_mul' (i j : Fin N) (W : Matrix (Fin N) (Fin N) ℂ) :
    ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * W).trace = W j i := by
  rw [trace_single_mul, one_smul]

private theorem trace_mul_single' (i j : Fin N) (W : Matrix (Fin N) (Fin N) ℂ) :
    (W * (single i j 1 : Matrix (Fin N) (Fin N) ℂ)).trace = W j i := by
  rw [trace_mul_comm, trace_single_mul']

private theorem sum_weight (V A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, ∑ j, V j i * A i j = (V * A).trace := by
  rw [Finset.sum_comm, trace]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [diag_apply, Matrix.mul_apply]

private theorem unitary_mul (U : unitaryGroup (Fin N) ℂ) :
    (inclU N U)ᴴ * inclU N U = 1 := mem_unitaryGroup_iff'.1 (inclU_mem U)

/-- The Schwinger–Dyson equation for the matrix units, with a matrix-valued observable `M`. -/
theorem sum_schwinger_dyson' (x : ℝ) {M : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    {Q' : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ}
    (hQ : ∀ i j, IsCurveDeriv (fun W ↦ M W i j) (Q' i j))
    {F : Matrix (Fin N) (Fin N) ℂ → ℂ} (hF : ∀ W, Wᴴ * W = 1 →
      ∑ i, ∑ j, Q' i j W (single i j 1 * W) + x / 2 * ((W * M W).trace - (Wᴴ * M W).trace) = F W) :
    plaqInt μ x F = 0 := by
  rw [← sum_schwinger_dyson μ x hQ, plaqInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only
  rw [← hF _ (unitary_mul U), ← sum_weight, ← sum_weight]
  simp only [sdTerm, trace_single_mul', trace_mul_single']
  simp only [add_mul, mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_assoc]

/-! ### Linearity of the integral -/

omit [μ.IsMulLeftInvariant] in
theorem plaqInt_add (x : ℝ) {F G : Matrix (Fin N) (Fin N) ℂ → ℂ} (hF : Continuous F)
    (hG : Continuous G) :
    plaqInt μ x (fun W ↦ F W + G W) = plaqInt μ x F + plaqInt μ x G := by
  simp only [plaqInt, add_mul]
  exact integral_add (integrable_unitary μ (hF.mul (continuous_plaqWeight x)))
    (integrable_unitary μ (hG.mul (continuous_plaqWeight x)))

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem plaqInt_const_mul (x : ℝ) (c : ℂ) (F : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    plaqInt μ x (fun W ↦ c * F W) = c * plaqInt μ x F := by
  rw [plaqInt, plaqInt, ← integral_const_mul]
  simp only [mul_assoc]

omit [μ.IsMulLeftInvariant] in
private theorem plaqInt_comb (x : ℝ) (a b c d : ℂ) {F G H K : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) (hK : Continuous K) :
    plaqInt μ x (fun W ↦ (a * F W + b * G W) + (c * H W + d * K W)) =
      (a * plaqInt μ x F + b * plaqInt μ x G) + (c * plaqInt μ x H + d * plaqInt μ x K) := by
  have h1 := continuous_const (y := a).mul hF
  have h2 := continuous_const (y := b).mul hG
  have h3 := continuous_const (y := c).mul hH
  have h4 := continuous_const (y := d).mul hK
  rw [plaqInt_add μ x (F := fun W ↦ a * F W + b * G W) (G := fun W ↦ c * H W + d * K W)
    (h1.add h2) (h3.add h4), plaqInt_add μ x (F := fun W ↦ a * F W) (G := fun W ↦ b * G W) h1 h2,
    plaqInt_add μ x (F := fun W ↦ c * H W) (G := fun W ↦ d * K W) h3 h4]
  simp only [plaqInt_const_mul]

private theorem cont_tr2 : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ (W * W).trace :=
  (continuous_id.matrix_mul continuous_id).matrix_trace

private theorem cont_tr3 : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ (W * (W * W)).trace :=
  (continuous_id.matrix_mul (continuous_id.matrix_mul continuous_id)).matrix_trace

private theorem sum_entry (W : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * W) i j =
      N * W.trace := by
  simp [trace]

private theorem sum_entry' (W : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, (W * ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * W)) i j =
      W.trace ^ 2 := by
  have : ∀ i j : Fin N, (W * ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * W)) i j =
      W i i * W j j := fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk ↦ by
      rw [single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]) (by simp), single_mul_apply_same, one_mul]
  simp only [this]
  rw [pow_two, trace, Finset.sum_mul_sum]
  rfl

/-- `N ⟨Tr U⟩ + (x / 2)(⟨Tr U²⟩ - N) = 0`, before normalization. -/
theorem loop_one (x : ℝ) : N * plaqInt μ x trace +
    x / 2 * (plaqInt μ x (fun W ↦ (W * W).trace) - N * plaqInt μ x fun _ ↦ 1) = 0 := by
  have h := sum_schwinger_dyson' μ x (M := fun W ↦ W)
    (F := fun W ↦ (N * W.trace + 0 * W.trace) + (x / 2 * (W * W).trace + -(x / 2 * N) * 1))
    (fun i j ↦ isCurveDeriv_entry i j) fun W hW ↦ by
      simp only [entryLinearMap_apply]
      rw [sum_entry, hW, trace_one, Fintype.card_fin]; ring
  replace h := (plaqInt_comb μ x _ _ _ _ continuous_id.matrix_trace continuous_id.matrix_trace
    cont_tr2 continuous_const).symm.trans h
  linear_combination h

/-- `N ⟨Tr U²⟩ + ⟨(Tr U)²⟩ + (x / 2)(⟨Tr U³⟩ - ⟨Tr U⟩) = 0`, before normalization. -/
theorem loop_two (x : ℝ) : N * plaqInt μ x (fun W ↦ (W * W).trace) +
    plaqInt μ x (fun W ↦ W.trace ^ 2) +
      x / 2 * (plaqInt μ x (fun W ↦ (W * (W * W)).trace) - plaqInt μ x trace) = 0 := by
  have h := sum_schwinger_dyson' μ x (M := fun W ↦ W * W)
    (F := fun W ↦ (N * (W * W).trace + 1 * W.trace ^ 2) +
      (x / 2 * (W * (W * W)).trace + -(x / 2) * W.trace))
    (fun i j ↦ isCurveDeriv_sq i j) fun W hW ↦ by
      have e : ∀ i j : Fin N, sqDeriv i j W (single i j 1 * W) =
          ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * (W * W)) i j +
            (W * ((single i j 1 : Matrix (Fin N) (Fin N) ℂ) * W)) i j := fun i j ↦ by
        rw [← Matrix.mul_assoc]; rfl
      simp only [e, Finset.sum_add_distrib]
      rw [sum_entry, sum_entry', ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]; ring
  replace h := (plaqInt_comb μ x _ _ _ _ cont_tr2 (continuous_id.matrix_trace.pow 2) cont_tr3
    continuous_id.matrix_trace).symm.trans h
  linear_combination h

/-- `N ⟨(Tr U)²⟩ + ⟨Tr U²⟩ + (x / 2)(⟨Tr U Tr U²⟩ - N ⟨Tr U⟩) = 0`, before normalization. -/
theorem loop_pair (x : ℝ) : N * plaqInt μ x (fun W ↦ W.trace ^ 2) +
    plaqInt μ x (fun W ↦ (W * W).trace) +
      x / 2 * (plaqInt μ x (fun W ↦ W.trace * (W * W).trace) - N * plaqInt μ x trace) = 0 := by
  have h := sum_schwinger_dyson' μ x (M := fun W ↦ W.trace • W)
    (F := fun W ↦ (N * W.trace ^ 2 + 1 * (W * W).trace) +
      (x / 2 * (W.trace * (W * W).trace) + -(x / 2 * N) * W.trace))
    (fun i j ↦ isCurveDeriv_trace.mul (isCurveDeriv_entry i j)) fun W hW ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, traceLinearMap_apply,
        entryLinearMap_apply, trace_single_mul', Finset.sum_add_distrib, ← Finset.mul_sum]
      have e : ∑ i : Fin N, ∑ j : Fin N, W i j * W j i = (W * W).trace := by
        rw [← sum_weight]; simp only [mul_comm]
      rw [sum_entry, e, Matrix.mul_smul, Matrix.mul_smul, hW, trace_smul, trace_smul, trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      ring
  replace h := (plaqInt_comb μ x _ _ _ _ (continuous_id.matrix_trace.pow 2) cont_tr2
    (continuous_id.matrix_trace.mul cont_tr2)
    continuous_id.matrix_trace).symm.trans h
  linear_combination h

/-- `⟨Tr U⟩ + (x / 2)(⟨(Tr U)²⟩ - ⟨|Tr U|²⟩) = 0`, before normalization. -/
theorem loop_center (x : ℝ) : plaqInt μ x trace +
    x / 2 * (plaqInt μ x (fun W ↦ W.trace ^ 2) -
      plaqInt μ x fun W ↦ W.trace * star W.trace) = 0 := by
  have h := schwinger_dyson μ x (isCurveDeriv_trace (N := N)) 1
  have e : ∀ W : Matrix (Fin N) (Fin N) ℂ, sdTerm x trace
      (fun _ ↦ Matrix.traceLinearMap (Fin N) ℂ ℂ) 1 W = ((1 * W.trace + 0 * W.trace) + (x / 2 *
        W.trace ^ 2 +
        -(x / 2) * (W.trace * star W.trace))) * plaqWeight x W := fun W ↦ by
    rw [sdTerm, traceLinearMap_apply, Matrix.one_mul, Matrix.mul_one, trace_conjTranspose]; ring
  simp only [e] at h
  change plaqInt μ x (fun W ↦ (1 * W.trace + 0 * W.trace) + (x / 2 * W.trace ^ 2 +
    -(x / 2) * (W.trace * star W.trace))) = 0 at h
  have hs : Continuous fun W : Matrix (Fin N) (Fin N) ℂ ↦ W.trace * star W.trace :=
    continuous_id.matrix_trace.mul (continuous_star.comp continuous_id.matrix_trace)
  replace h := (plaqInt_comb μ x _ _ _ _ continuous_id.matrix_trace continuous_id.matrix_trace
    (continuous_id.matrix_trace.pow 2) hs).symm.trans h
  linear_combination h

end LGT.OneLink
