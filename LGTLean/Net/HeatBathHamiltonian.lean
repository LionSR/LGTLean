/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBath
import LGTLean.Net.HeatBathSymmetry
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The heat-bath Hamiltonian of a positive weight

For a weight `W > 0` on the configurations `ω : E → S` of a finite system and a region `A`, the
heat-bath Hamiltonian is the matrix
```
H_A = ∑ e ∈ A, (1 - P_{e})
```
on `ℓ²(E → S)`, where `P_{e}` is the conditional expectation given the configuration outside `e`
(`heatBathHamiltonian`). It is a sum of projections, one for each site, and `√W` is a zero vector
of every term.

If the region `A` has the heat-bath gap `c > 0` of `LGTLean/Net/HeatBath.lean`, then `H_A` is
gapped at the energy zero with gap `c` (`HasHeatBathGap.isGapped`), and its ground space is the
range of the conditional expectation `P_A` (`HasHeatBathGap.mem_groundSpace_iff`). For the region of
all sites the ground space is the line of `√W` (`HasHeatBathGap.groundSpace_univ`).

On a finite alphabet with uniform reference law the real Poincaré inequality is equivalent
to this complex matrix gap with reciprocal constant (`Weight.poincare_iff_hasHeatBathGap`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace LGT.HeatBath

open ConditionalProjection ContinuousLinearMap ManyBody

variable {E S : Type*} [DecidableEq E] [One S] [Fintype E] [Fintype S] [DecidableEq S]

/-- **The heat-bath Hamiltonian** `∑ e ∈ A, (1 - P_{e})` of the region `A`. -/
noncomputable def heatBathHamiltonian (W : (E → S) → ℝ) (A : Finset E) :
    Matrix (E → S) (E → S) ℂ :=
  ∑ e ∈ A, (1 - condProj W (keep {e}))

theorem toEuclideanLin_heatBathHamiltonian (W : (E → S) → ℝ) (A : Finset E)
    (v : EuclideanSpace ℂ (E → S)) :
    toEuclideanLin (heatBathHamiltonian W A) v = ∑ e ∈ A, (v - heatBath W {e} v) := by
  change toEuclideanCLM (n := E → S) (𝕜 := ℂ) (heatBathHamiltonian W A) v = _
  rw [heatBathHamiltonian, map_sum, sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [map_sub, map_one]
  rfl

variable {W : (E → S) → ℝ}

theorem isHermitian_heatBathHamiltonian (hW : ∀ ω, 0 < W ω) (A : Finset E) :
    (heatBathHamiltonian W A).IsHermitian :=
  isSelfAdjoint_sum _ fun _ _ ↦ (isStarProjection_condProj hW _).one_sub.isSelfAdjoint

/-- The energy of a vector is the sum of its variances. -/
theorem inner_heatBathHamiltonian (hW : ∀ ω, 0 < W ω) (A : Finset E)
    (v : EuclideanSpace ℂ (E → S)) :
    ⟪v, toEuclideanLin (heatBathHamiltonian W A) v⟫_ℂ =
      ((∑ e ∈ A, variance W {e} v : ℝ) : ℂ) := by
  rw [toEuclideanLin_heatBathHamiltonian, inner_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  have hQ := (isStarProjection_heatBath hW {e}).one_sub
  have h : v - heatBath W {e} v = (1 - heatBath W {e}) v := rfl
  have hinner : ⟪v, (1 - heatBath W {e}) v⟫_ℂ =
      ⟪(1 - heatBath W {e}) v, (1 - heatBath W {e}) v⟫_ℂ := by
    have hidem : (1 - heatBath W {e}) ((1 - heatBath W {e}) v) = (1 - heatBath W {e}) v :=
      congr($(hQ.isIdempotentElem.eq) v)
    have hadj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ.isSelfAdjoint) v
      ((1 - heatBath W {e}) v)
    change ⟪(1 - heatBath W {e}) v, _⟫_ℂ = ⟪v, (1 - heatBath W {e}) _⟫_ℂ at hadj
    rw [hadj, hidem]
  rw [h, hinner, inner_self_eq_norm_sq_to_K, variance, h]
  norm_cast

/-- The square root of the weight, as a vector. -/
noncomputable def sqrtWeight (W : (E → S) → ℝ) : EuclideanSpace ℂ (E → S) :=
  WithLp.toLp 2 fun ω ↦ (√(W ω) : ℂ)

omit [DecidableEq E] [Fintype E] [Fintype S] [DecidableEq S] in
theorem sqrtWeight_ne_zero (hW : ∀ ω, 0 < W ω) : sqrtWeight W ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℂ (E → S) ↦ v 1) h
  simp only [sqrtWeight, PiLp.zero_apply, Complex.ofReal_eq_zero] at this
  exact (Real.sqrt_pos.mpr (hW 1)).ne' this

private theorem heatBath_apply (A : Finset E) (v : EuclideanSpace ℂ (E → S)) (ω : E → S) :
    heatBath W A v ω = (√(W ω) : ℂ) * ((fiberWeight W (keep A) (keep A ω) : ℂ)⁻¹ *
      ∑ η with keep A η = keep A ω, (√(W η) : ℂ) * v η) :=
  condProj_mulVec W (keep A) (WithLp.ofLp v) ω

/-- The square root of the weight is invariant under every heat bath. -/
theorem heatBath_sqrtWeight (hW : ∀ ω, 0 < W ω) (A : Finset E) :
    heatBath W A (sqrtWeight W) = sqrtWeight W := by
  ext ω
  rw [heatBath_apply]
  have h : ∑ η with keep A η = keep A ω, (√(W η) : ℂ) * sqrtWeight W η =
      (fiberWeight W (keep A) (keep A ω) : ℂ) := by
    rw [fiberWeight, Complex.ofReal_sum]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [sqrtWeight, ← Complex.ofReal_mul, Real.mul_self_sqrt (hW η).le]
  rw [h, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (fiberWeight_pos hW _ ω).ne'), mul_one]
  rfl

/-- **The ground space of the heat-bath Hamiltonian** of a region with a gap is the range of the
conditional expectation given the configuration outside the region. -/
theorem HasHeatBathGap.mem_groundSpace_iff (hW : ∀ ω, 0 < W ω) {A : Finset E} {c : ℝ} (hc : 0 < c)
    (h : HasHeatBathGap W A c) {v : EuclideanSpace ℂ (E → S)} :
    v ∈ groundSpace (heatBathHamiltonian W A) 0 ↔ heatBath W A v = v := by
  rw [ManyBody.mem_groundSpace_iff, Complex.ofReal_zero, zero_smul]
  constructor
  · intro hv
    have h₀ : ∑ e ∈ A, variance W {e} v = 0 := by
      have := inner_heatBathHamiltonian hW A v
      rw [hv, inner_zero_right] at this
      exact_mod_cast this.symm
    have h₁ := h v
    rw [h₀] at h₁
    have h₂ : variance W A v = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h₁ hc) (variance_nonneg W A v)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₂))).symm
  · intro hv
    rw [toEuclideanLin_heatBathHamiltonian]
    refine sum_eq_zero fun e he ↦ sub_eq_zero.mpr ?_
    have := congr($(heatBath_mul_of_subset' hW (singleton_subset_iff.mpr he)) v)
    rw [mul_apply_eq_comp, hv] at this
    exact this.symm

/-- **The gap of the heat-bath Hamiltonian.** If the region `A` has the heat-bath gap `c > 0`, then
zero is an eigenvalue of `∑ e ∈ A, (1 - P_{e})` and every other eigenvalue is at least `c`. -/
theorem HasHeatBathGap.isGapped (hW : ∀ ω, 0 < W ω) {A : Finset E} {c : ℝ} (hc : 0 < c)
    (h : HasHeatBathGap W A c) : IsGapped (heatBathHamiltonian W A) 0 c := by
  refine ⟨fun hbot ↦ sqrtWeight_ne_zero hW ?_, fun μ hμ ↦ ?_⟩
  · have := (h.mem_groundSpace_iff hW hc).mpr (heatBath_sqrtWeight hW A)
    rwa [hbot, Submodule.mem_bot] at this
  rw [Complex.ofReal_zero, zero_add]
  refine or_iff_not_imp_left.mpr fun hμ0 ↦ ?_
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : toEuclideanLin (heatBathHamiltonian W A) v = μ • v := hv.apply_eq_smul
  -- `v` is orthogonal to the ground space
  have hPv : heatBath W A v = 0 := by
    have h₁ : heatBath W A (μ • v) = 0 := by
      rw [← hTv, toEuclideanLin_heatBathHamiltonian, map_sum]
      refine sum_eq_zero fun e he ↦ ?_
      have := congr($(heatBath_mul_of_subset hW (singleton_subset_iff.mpr he)) v)
      rw [mul_apply_eq_comp] at this
      rw [map_sub, this, sub_self]
    rw [map_smul] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left hμ0
  have hvar : variance W A v = ‖v‖ ^ 2 := by rw [variance, hPv, sub_zero]
  have hv0 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv.2) 2
  have henergy := inner_heatBathHamiltonian hW A v
  rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K] at henergy
  have hμ : μ = ((∑ e ∈ A, variance W {e} v) / ‖v‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hv0.ne'), ← henergy]
    norm_cast
  rw [hμ, Complex.real_le_real, le_div_iff₀ hv0, ← hvar]
  exact h v

/-- **The ground state of the whole system is unique**, and is the square root of the weight. -/
theorem HasHeatBathGap.groundSpace_univ (hW : ∀ ω, 0 < W ω) {c : ℝ} (hc : 0 < c)
    (h : HasHeatBathGap W univ c) :
    groundSpace (heatBathHamiltonian W univ) 0 = Submodule.span ℂ {sqrtWeight W} := by
  ext v
  rw [h.mem_groundSpace_iff hW hc, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨(fiberWeight W (keep univ) (keep univ 1) : ℂ)⁻¹ * ∑ η, (√(W η) : ℂ) * v η, ?_⟩
    ext ω
    have hkeep : ∀ η : E → S, keep univ η = keep univ 1 := fun η ↦
      keep_eq_keep_iff.mpr fun e he ↦ absurd (mem_univ e) he
    conv_rhs => rw [← hv, heatBath_apply]
    simp only [hkeep, filter_true]
    exact mul_comm _ _
  · rintro ⟨r, rfl⟩
    rw [map_smul, heatBath_sqrtWeight hW]


/-! ### Identification with product-space heat baths -/

namespace Weight

open MeasureTheory

variable [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
  (μ : E → Measure S) [∀ e, IsProbabilityMeasure (μ e)] (U : Weight E S)
  {c : ℝ} (hc : 0 < c) (hu : ∀ x, (Measure.pi μ).real {x} = c)

include hu in
omit [DecidableEq S] [One S] in
private theorem mean_eq_sum (f : C(E → S, ℝ)) : mean μ f = c * ∑ x, f x := by
  change ∫ x, f x ∂Measure.pi μ = _
  rw [integral_fintype (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), mul_sum]
  simp only [hu, smul_eq_mul]

include hc hu in
private theorem fiber_proj (A : Finset E) (f : C(E → S, ℝ)) (x : E → S) :
    ∑ y with keep A y = keep A x, U.val y * f y =
      fiberWeight U.val (keep A) (keep A x) * U.proj μ A f x := by
  let g : C(E → S, ℝ) :=
    ⟨fun y ↦ if keep A y = keep A x then 1 else 0, continuous_of_discreteTopology⟩
  have hg : Off A g := by
    intro y z h
    simp only [g, ContinuousMap.coe_mk, keep_eq_keep_iff.mpr h]
  have h := U.orthogonal μ f hg
  rw [mean_eq_sum μ hu] at h
  replace h := (mul_eq_zero.mp h).resolve_left hc.ne'
  rw [fiberWeight, sum_mul, ← sub_eq_zero, ← sum_sub_distrib, sum_filter]
  conv_rhs => rw [← h]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases he : keep A y = keep A x
  · have hxy := U.proj_off μ A f (keep_eq_keep_iff.mp he)
    simp [g, he, hxy, mul_sub]
  · simp [g, he]

/-- Ground-state transform of a complex observable given by two real components. -/
noncomputable def liftPair (f g : C(E → S, ℝ)) : EuclideanSpace ℂ (E → S) :=
  WithLp.toLp 2 fun x ↦ (√(U.val x) : ℂ) * (f x + (g x : ℂ) * Complex.I)

omit [DecidableEq E] [DecidableEq S] [One S] [MeasurableSpace S] [BorelSpace S]
    [Fintype E] [Fintype S] in
private theorem exists_liftPair [Finite E] (v : EuclideanSpace ℂ (E → S)) :
    ∃ f g, U.liftPair f g = v := by
  let u (x : E → S) := v x / (√(U.val x) : ℂ)
  refine ⟨⟨fun x ↦ (u x).re, continuous_of_discreteTopology⟩,
    ⟨fun x ↦ (u x).im, continuous_of_discreteTopology⟩, ?_⟩
  ext x
  simp only [liftPair, WithLp.ofLp_toLp, ContinuousMap.coe_mk, Complex.re_add_im, u]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (U.pos x)).ne')

include hc hu in
theorem heatBath_liftPair (A : Finset E) (f g : C(E → S, ℝ)) :
    heatBath U.val A (U.liftPair f g) = U.liftPair (U.proj μ A f) (U.proj μ A g) := by
  ext x
  rw [heatBath_apply]
  have h (y : E → S) : (√(U.val y) : ℂ) * U.liftPair f g y =
      ↑(U.val y * f y) + ↑(U.val y * g y) * Complex.I := by
    simp only [liftPair, WithLp.ofLp_toLp, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (U.pos y).le]
    push_cast
    ring
  simp only [h, sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, U.fiber_proj μ hc hu]
  simp only [Complex.ofReal_mul]
  rw [mul_assoc, ← mul_add, inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (fiberWeight_pos U.pos _ x).ne')]
  rfl

include hu in
omit [DecidableEq S] [One S] in
private theorem sq_liftPair (f g : C(E → S, ℝ)) :
    c * ‖U.liftPair f g‖ ^ 2 = U.sq μ f + U.sq μ g := by
  rw [EuclideanSpace.norm_sq_eq, sq, sq, mean_eq_sum μ hu, mean_eq_sum μ hu,
    ← mul_add, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
  simp only [liftPair, WithLp.ofLp_toLp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (U.pos x).le, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_apply, pow_apply]
  ring

include hc hu in
/-- The two unnormalized real forms add to the matrix variance times the common mass of
a configuration. This common scalar cancels in the gap. -/
theorem variance_liftPair (A : Finset E) (f g : C(E → S, ℝ)) :
    c * variance U.val A (U.liftPair f g) = U.energy μ A f + U.energy μ A g := by
  rw [variance, U.heatBath_liftPair μ hc hu, energy, energy, ← U.sq_liftPair μ hu]
  congr 3
  ext x
  simp only [liftPair, WithLp.ofLp_toLp, PiLp.sub_apply, sub_apply, Complex.ofReal_sub]
  ring

include hc hu in
/-- **Finite and compact formulations agree.** For the uniform reference law, the real
Poincaré inequality of constant `K` is exactly the matrix inequality of gap `1/K`. -/
theorem poincare_iff_hasHeatBathGap {A : Finset E} {K : ℝ} (hK : 0 < K) :
    U.Poincare μ A K ↔ HasHeatBathGap U.val A K⁻¹ := by
  constructor
  · intro h v
    obtain ⟨f, g, rfl⟩ := U.exists_liftPair v
    rw [inv_mul_le_iff₀ hK]
    apply le_of_mul_le_mul_left _ hc
    rw [U.variance_liftPair μ hc hu, mul_left_comm c, mul_sum]
    simp_rw [U.variance_liftPair μ hc hu, sum_add_distrib, mul_add]
    exact add_le_add (h f) (h g)
  · intro h f
    have he (B : Finset E) : U.energy μ B 0 = 0 := by simp [energy]
    have h' := h (U.liftPair f 0)
    rw [inv_mul_le_iff₀ hK] at h'
    replace h' := mul_le_mul_of_nonneg_left h' hc.le
    rw [U.variance_liftPair μ hc hu, mul_left_comm c, mul_sum] at h'
    simpa only [U.variance_liftPair μ hc hu, he, add_zero] using h'

/-- Haar probability on a finite group supplies the uniform reference law. -/
theorem Poincare.hasHeatBathGap {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {U : Weight E G} {A : Finset E} {K : ℝ}
    (h : U.Poincare (fun _ ↦ ν) A K) (hK : 0 < K) : HasHeatBathGap U.val A K⁻¹ := by
  let m := Measure.pi (fun _ : E ↦ ν)
  have hp : 0 < m.real {1} := ENNReal.toReal_pos
    ((isOpen_discrete {1}).measure_pos m (Set.singleton_nonempty 1)).ne' (measure_ne_top m _)
  have hmu (x : E → G) : m.real {x} = m.real {1} := by
    have hpre : (fun y ↦ x * y) ⁻¹' ({x} : Set (E → G)) = {1} := by ext; simp
    rw [measureReal_def, measureReal_def, ← measure_preimage_mul m x {x}, hpre]
  exact (U.poincare_iff_hasHeatBathGap _ hp hmu hK).mp h

end Weight

end LGT.HeatBath
