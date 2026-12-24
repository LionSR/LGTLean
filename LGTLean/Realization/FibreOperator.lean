/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Square-integrable families of vectors of a Hilbert space

Let `(X, ν)` be a measure space and `H` a complex Hilbert space. A family `ψ : X → H` with
`∫ ‖ψ(x)‖² dν(x) < ∞` is a vector `Ψ` of `L²(X, ν; H)`, the integral `∫ |x⟩ ⊗ |ψ(x)⟩ dν(x)` of the
physics literature. This file has

* the operators acting in every fibre, `(K Ψ)(x) = K(x) Ψ(x)` for a bounded measurable family
  `K(x)` of bounded operators (`ManyBody.FibreL2.fibreOp`), and the operators `(T Ψ)(x) = Ψ(T x)`
  of a measure-preserving map (`ManyBody.FibreL2.translateOp`), with their products;
* the probability density `p(x) = ‖ψ(x)‖² / ∫ ‖ψ‖² dν` of a family
  (`ManyBody.FibreL2.density`) and the probability measure `p ν`
  (`ManyBody.FibreL2.densityMeasure`);
* the expectation values `⟨Ψ, K Ψ⟩ / ⟨Ψ, Ψ⟩` of the operators acting in every fibre as averages
  over `p` (`ManyBody.FibreL2.expect_of_fibre`, `ManyBody.FibreL2.expect_of_diagonal`), and those of
  operators mixing the fibres as averages of a quotient (`ManyBody.FibreL2.expect_eq_integral_div`).

No hypothesis is made on `X`, and the dimension of `H` is arbitrary. A family may vanish
somewhere: `p` is zero there. If `Ψ = 0`, the averages and expectation values are all zero.

This file mentions no gauge theory; it belongs in QICLean.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, `psibig` (lines 63–68), lines 184–206 and
appendix `appe` (lines 525–587), where `X` is the set of gauge field configurations.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ManyBody

namespace FibreL2

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-! ### Operators acting in every fibre -/

/-- **The operator `(K Ψ)(x) = K(x) Ψ(x)`** of an essentially bounded measurable family of bounded
operators. -/
def fibreOp (K : X → H →L[ℂ] H) (hK : MemLp K ∞ ν) : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL ν ∞ 2 2 (hK.toLp K)

theorem coeFn_fibreOp (K : X → H →L[ℂ] H) (hK : MemLp K ∞ ν) (Ψ : Lp H 2 ν) :
    fibreOp K hK Ψ =ᵐ[ν] fun x ↦ K x (Ψ x) := by
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.id ℂ (H →L[ℂ] H))
    (hK.toLp K) Ψ).trans ?_
  filter_upwards [hK.coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem fibreOp_toLp (K : X → H →L[ℂ] H) (hK : MemLp K ∞ ν) {ψ : X → H} (hψ : MemLp ψ 2 ν) :
    fibreOp K hK (hψ.toLp ψ) =ᵐ[ν] fun x ↦ K x (ψ x) := by
  filter_upwards [coeFn_fibreOp K hK (hψ.toLp ψ), hψ.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem memLp_mul {K L : X → H →L[ℂ] H} (hK : MemLp K ∞ ν) (hL : MemLp L ∞ ν) :
    MemLp (fun x ↦ K x * L x) ∞ ν :=
  (ContinuousLinearMap.compL ℂ H H H).memLp_of_bilin ∞ hK hL

/-- Operators acting in every fibre multiply in every fibre. -/
theorem fibreOp_mul {K L : X → H →L[ℂ] H} (hK : MemLp K ∞ ν) (hL : MemLp L ∞ ν) :
    fibreOp K hK * fibreOp L hL = fibreOp (fun x ↦ K x * L x) (memLp_mul hK hL) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ Lp.ext ?_
  filter_upwards [coeFn_fibreOp K hK (fibreOp L hL Ψ), coeFn_fibreOp L hL Ψ,
    coeFn_fibreOp _ (memLp_mul hK hL) Ψ] with x h1 h2 h3
  rw [mul_apply_eq_comp, h1, h2, h3]
  rfl

theorem fibreOp_congr {K L : X → H →L[ℂ] H} (h : K =ᵐ[ν] L) (hK : MemLp K ∞ ν)
    (hL : MemLp L ∞ ν) : fibreOp K hK = fibreOp L hL := by
  rw [fibreOp, fibreOp, (MemLp.toLp_eq_toLp_iff hK hL).mpr h]

theorem commute_fibreOp {K L : X → H →L[ℂ] H} (hK : MemLp K ∞ ν) (hL : MemLp L ∞ ν)
    (h : ∀ x, Commute (K x) (L x)) : Commute (fibreOp K hK) (fibreOp L hL) := by
  rw [Commute, SemiconjBy, fibreOp_mul, fibreOp_mul]
  exact fibreOp_congr (.of_forall fun x ↦ (h x).eq) _ _

/-- The finite sum of operators acting in every fibre. -/
theorem fibreOp_sum {κ : Type*} (s : Finset κ) {K : κ → X → H →L[ℂ] H}
    (hK : ∀ i, MemLp (K i) ∞ ν) :
    ∑ i ∈ s, fibreOp (K i) (hK i) =
      fibreOp (fun x ↦ ∑ i ∈ s, K i x) (memLp_finsetSum s fun i _ ↦ hK i) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ Lp.ext ?_
  have h : ∀ᵐ x ∂ν, ∀ i ∈ s, fibreOp (K i) (hK i) Ψ x = K i x (Ψ x) :=
    (Filter.eventually_all_finset s).mpr fun i _ ↦ coeFn_fibreOp _ _ Ψ
  rw [sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i ↦ fibreOp (K i) (hK i) Ψ,
    coeFn_fibreOp _ (memLp_finsetSum s fun i _ ↦ hK i) Ψ, h] with x h1 h2 h3
  rw [h1, h2, sum_apply]
  exact Finset.sum_congr rfl h3

variable (ν) in
/-- **A fixed operator of `H` acting in every fibre**, `(A Ψ)(x) = A Ψ(x)`, as a homomorphism of
algebras. -/
def constOp : (H →L[ℂ] H) →ₐ[ℂ] (Lp H 2 ν →L[ℂ] Lp H 2 ν) where
  toFun A := fibreOp (fun _ ↦ A) (memLp_top_const A)
  map_one' := ContinuousLinearMap.ext fun Ψ ↦ Lp.ext (coeFn_fibreOp _ _ Ψ)
  map_mul' A B := (fibreOp_mul _ _).symm
  map_zero' := ContinuousLinearMap.ext fun Ψ ↦ Lp.ext <| by
    filter_upwards [coeFn_fibreOp _ (memLp_top_const (μ := ν) (0 : H →L[ℂ] H)) Ψ,
      Lp.coeFn_zero H 2 ν] with x h1 h2
    rw [h1, zero_apply, zero_apply, h2, Pi.zero_apply]
  map_add' A B := ContinuousLinearMap.ext fun Ψ ↦ Lp.ext <| by
    rw [add_apply]
    filter_upwards [coeFn_fibreOp _ (memLp_top_const (μ := ν) (A + B)) Ψ,
      coeFn_fibreOp _ (memLp_top_const (μ := ν) A) Ψ,
      coeFn_fibreOp _ (memLp_top_const (μ := ν) B) Ψ,
      Lp.coeFn_add (fibreOp _ (memLp_top_const (μ := ν) A) Ψ)
        (fibreOp _ (memLp_top_const (μ := ν) B) Ψ)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, add_apply]
  commutes' z := ContinuousLinearMap.ext fun Ψ ↦ Lp.ext <| by
    filter_upwards [coeFn_fibreOp _
      (memLp_top_const (μ := ν) (algebraMap ℂ (H →L[ℂ] H) z)) Ψ, Lp.coeFn_smul z Ψ] with x h1 h2
    rw [h1, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_apply, smul_apply, one_apply_eq_self,
      one_apply_eq_self, h2, Pi.smul_apply]

theorem constOp_apply (A : H →L[ℂ] H) :
    constOp ν A = fibreOp (fun _ ↦ A) (memLp_top_const A) :=
  rfl

theorem coeFn_constOp (A : H →L[ℂ] H) (Ψ : Lp H 2 ν) : constOp ν A Ψ =ᵐ[ν] fun x ↦ A (Ψ x) :=
  coeFn_fibreOp _ _ Ψ

/-! ### Measure-preserving maps -/

/-- **The operator `(T Ψ)(x) = Ψ(T x)`** of a measure-preserving map. -/
def translateOp (T : X → X) (hT : MeasurePreserving T ν ν) : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap

theorem translateOp_apply (T : X → X) (hT : MeasurePreserving T ν ν) (Ψ : Lp H 2 ν) :
    translateOp T hT Ψ = Lp.compMeasurePreserving T hT Ψ :=
  rfl

theorem coeFn_translateOp (T : X → X) (hT : MeasurePreserving T ν ν) (Ψ : Lp H 2 ν) :
    translateOp T hT Ψ =ᵐ[ν] fun x ↦ Ψ (T x) :=
  Lp.coeFn_compMeasurePreserving Ψ hT

theorem translateOp_toLp (T : X → X) (hT : MeasurePreserving T ν ν) {ψ : X → H}
    (hψ : MemLp ψ 2 ν) : translateOp T hT (hψ.toLp ψ) =ᵐ[ν] fun x ↦ ψ (T x) :=
  (coeFn_translateOp T hT _).trans (hT.quasiMeasurePreserving.ae_eq_comp hψ.coeFn_toLp)

theorem translateOp_congr {S T : X → X} (h : S = T) (hS : MeasurePreserving S ν ν)
    (hT : MeasurePreserving T ν ν) : translateOp (H := H) S hS = translateOp T hT := by
  subst h
  rfl

theorem translateOp_id : translateOp (H := H) id (MeasurePreserving.id ν) = 1 :=
  ContinuousLinearMap.ext fun Ψ ↦ Lp.compMeasurePreserving_id_apply Ψ

theorem translateOp_mul {S T : X → X} (hS : MeasurePreserving S ν ν)
    (hT : MeasurePreserving T ν ν) :
    translateOp (H := H) S hS * translateOp T hT = translateOp (T ∘ S) (hT.comp hS) :=
  ContinuousLinearMap.ext fun Ψ ↦ (Lp.compMeasurePreserving_comp_apply Ψ hT hS).symm

/-- Moving a map past an operator acting in every fibre: `T K = K(T ·) T`. -/
theorem translateOp_mul_fibreOp {T : X → X} (hT : MeasurePreserving T ν ν) {K : X → H →L[ℂ] H}
    (hK : MemLp K ∞ ν) :
    translateOp T hT * fibreOp K hK =
      fibreOp (fun x ↦ K (T x)) (hK.comp_measurePreserving hT) * translateOp T hT := by
  refine ContinuousLinearMap.ext fun Ψ ↦ Lp.ext ?_
  filter_upwards [coeFn_translateOp T hT (fibreOp K hK Ψ),
    hT.quasiMeasurePreserving.ae_eq_comp (coeFn_fibreOp K hK Ψ),
    coeFn_fibreOp _ (hK.comp_measurePreserving hT) (translateOp T hT Ψ),
    coeFn_translateOp T hT Ψ] with x h1 h2 h3 h4
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1]
  refine Eq.trans h2 (Eq.trans ?_ h3.symm)
  rw [h4]
  rfl

/-! ### The probability density of a family -/

variable (ν) in
/-- **The probability density** `p(x) = ‖ψ(x)‖² / ∫ ‖ψ(y)‖² dν(y)` of a family. Source:
arXiv:1710.11013, lines 201–204. -/
def density (ψ : X → H) (x : X) : ℝ :=
  ‖ψ x‖ ^ 2 / ∫ y, ‖ψ y‖ ^ 2 ∂ν

omit [InnerProductSpace ℂ H] in
theorem density_nonneg (ψ : X → H) (x : X) : 0 ≤ density ν ψ x :=
  div_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)

theorem inner_toLp_toLp {ψ φ : X → H} (hψ : MemLp ψ 2 ν) (hφ : MemLp φ 2 ν) :
    ⟪hψ.toLp ψ, hφ.toLp φ⟫_ℂ = ∫ x, ⟪ψ x, φ x⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, hφ.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- `⟨Ψ, Ψ⟩ = ∫ ‖ψ‖² dν`. -/
theorem inner_toLp_self {ψ : X → H} (hψ : MemLp ψ 2 ν) :
    ⟪hψ.toLp ψ, hψ.toLp ψ⟫_ℂ = ((∫ x, ‖ψ x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [inner_toLp_toLp, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem integral_norm_sq_ne_zero {ψ : X → H} (hψ : MemLp ψ 2 ν) (h : hψ.toLp ψ ≠ 0) :
    ∫ x, ‖ψ x‖ ^ 2 ∂ν ≠ 0 := fun h0 ↦ h <| by
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_toLp_self, h0, Complex.ofReal_zero]

omit [InnerProductSpace ℂ H] in
theorem integrable_density {ψ : X → H} (hψ : MemLp ψ 2 ν) : Integrable (density ν ψ) ν :=
  (hψ.integrable_norm_pow two_ne_zero).div_const _

/-- **The density has integral one**, if the family is not almost everywhere zero. Source:
arXiv:1710.11013, lines 205–206. -/
theorem integral_density {ψ : X → H} (hψ : MemLp ψ 2 ν) (h : hψ.toLp ψ ≠ 0) :
    ∫ x, density ν ψ x ∂ν = 1 := by
  simp only [density, integral_div]
  exact div_self (integral_norm_sq_ne_zero hψ h)

omit [InnerProductSpace ℂ H] in
/-- The density at two points with vectors of the same norm. -/
theorem density_congr {ψ : X → H} {x y : X} (h : ‖ψ x‖ = ‖ψ y‖) :
    density ν ψ x = density ν ψ y := by
  rw [density, density, h]

variable (ν) in
/-- **The probability measure `p ν`** of a family. -/
def densityMeasure (ψ : X → H) : Measure X :=
  ν.withDensity fun x ↦ ENNReal.ofReal (density ν ψ x)

theorem isProbabilityMeasure_densityMeasure {ψ : X → H} (hψ : MemLp ψ 2 ν) (h : hψ.toLp ψ ≠ 0) :
    IsProbabilityMeasure (densityMeasure ν ψ) := ⟨by
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density hψ)
      (.of_forall (density_nonneg ψ)), integral_density hψ h, ENNReal.ofReal_one]⟩

omit [InnerProductSpace ℂ H] in
/-- An average over the probability measure is an integral with the density. -/
theorem integral_densityMeasure {ψ : X → H} (hψ : MemLp ψ 2 ν) (F : X → ℂ) :
    ∫ x, F x ∂densityMeasure ν ψ = ∫ x, F x * (density ν ψ x : ℂ) ∂ν := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_density hψ).aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (density_nonneg ψ x), Complex.real_smul, mul_comm]

omit [InnerProductSpace ℂ H] in
/-- The probability of a point. -/
theorem densityMeasure_real_singleton [MeasurableSingletonClass X] (ψ : X → H) (x : X) :
    (densityMeasure ν ψ).real {x} = density ν ψ x * ν.real {x} := by
  rw [Measure.real, densityMeasure, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_nonneg ψ x),
    Measure.real]

/-! ### Expectation values -/

/-- **The expectation value** `⟨Ψ, A Ψ⟩ / ⟨Ψ, Ψ⟩` of an operator of a Hilbert space. -/
def expect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (A : K →ₗ[ℂ] K) (Ψ : K) : ℂ :=
  ⟪Ψ, A Ψ⟫_ℂ / ⟪Ψ, Ψ⟫_ℂ

/-- An expectation value as an average over `p`: if `⟨Ψ, A Ψ⟩ = ∫ a dν` with `a` vanishing where `ψ`
does, then `⟨A⟩ = ∫ (a / ‖ψ‖²) p dν`. -/
theorem expect_eq_integral_div {ψ : X → H} (hψ : MemLp ψ 2 ν) {A : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν}
    {a : X → ℂ} (hA : ⟪hψ.toLp ψ, A (hψ.toLp ψ)⟫_ℂ = ∫ x, a x ∂ν) (ha : ∀ x, ψ x = 0 → a x = 0) :
    expect A (hψ.toLp ψ) = ∫ x, a x / ⟪ψ x, ψ x⟫_ℂ * (density ν ψ x : ℂ) ∂ν := by
  rw [expect, hA, inner_toLp_self, ← integral_div]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [density, inner_self_eq_norm_sq_to_K]
  by_cases h : ψ x = 0
  · rw [ha x h, zero_div, zero_div, zero_mul]
  · have h' : ((‖ψ x‖ : ℝ) : ℂ) ≠ 0 := by simpa using h
    change a x / _ = a x / (((‖ψ x‖ : ℝ) : ℂ) ^ 2) * _
    push_cast
    rw [div_mul_div_cancel₀ (pow_ne_zero 2 h')]

/-- **The expectation value of an operator acting in every fibre** is the average over `p` of the
expectation values in the fibres. Source: arXiv:1710.11013, appendix `appe`, lines 531–550. -/
theorem expect_of_fibre {ψ : X → H} (hψ : MemLp ψ 2 ν) {A : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν}
    {K : X → H →L[ℂ] H} (hA : A (hψ.toLp ψ) =ᵐ[ν] fun x ↦ K x (ψ x)) :
    expect A (hψ.toLp ψ) =
      ∫ x, ⟪ψ x, K x (ψ x)⟫_ℂ / ⟪ψ x, ψ x⟫_ℂ * (density ν ψ x : ℂ) ∂ν := by
  refine expect_eq_integral_div hψ ?_ fun x h ↦ by rw [h, inner_zero_left]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, hA] with x h1 h2
  rw [h1, h2]

/-- **The expectation value of a multiplication operator** is the average of the function over `p`.
Source: arXiv:1710.11013, lines 184–206. -/
theorem expect_of_diagonal {ψ : X → H} (hψ : MemLp ψ 2 ν) {A : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν}
    {F : X → ℂ} (hA : A (hψ.toLp ψ) =ᵐ[ν] fun x ↦ F x • ψ x) :
    expect A (hψ.toLp ψ) = ∫ x, F x * (density ν ψ x : ℂ) ∂ν := by
  rw [expect_of_fibre hψ (K := fun x ↦ F x • 1) (hA.trans (.of_forall fun x ↦ rfl))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_apply, one_apply_eq_self, inner_smul_right]
  by_cases h : ψ x = 0
  · simp [density, h]
  · rw [mul_div_assoc, div_self (inner_self_ne_zero.mpr h), mul_one]

end FibreL2

end ManyBody

end
