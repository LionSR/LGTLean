/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GapKernel
import LGTLean.Net.PeriodicAverage
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Solving `[S, N] = 𝒟(X) - X` for a generator with a spectral gap

Let `N` be a self-adjoint element of a C*-algebra, `τ_t(X) = e^{itN} X e^{-itN}` its evolution and
`G` the kernel of `LGT.GapKernel`. For `Δ > 0` the average
```
𝒮(X) = -i ∫ G(Δ t) τ_t(X) dt
```
has norm at most `(π / (2 Δ)) ‖X‖` and divides the matrix elements of `X` between two points
`μ, ν` of the spectrum at a distance at least `Δ` by `μ - ν`. If any two different points of the
spectrum are at such a distance (`HasGap`; the spectrum need not lie in `Δ ℤ`), then
```
𝒟(X) = X + [𝒮(X), N]
```
is the part of `X` commuting with `N`, and `‖𝒟(X)‖ ≤ ‖X‖`. The constant `π / (2 Δ)` is that of
`LGT.PeriodicAverage` for a generator with spectrum in `Δ ℤ`. For a spectrum in two parts, each of
them arbitrary, the same average inverts the commutator on the block-off-diagonal elements
(`LGTLean.Net.SchriefferWolff.GeneralGapInverse`).

Both maps preserve every closed subalgebra that contains `X` and the local part of the generator
(`average_mem`, `primitive_mem`).

This file mentions no gauge theory and belongs in QICLean.

Source: the commutator equation of perturbation theory, arXiv:1105.0675, lines 1799–1895, and
arXiv:1509.05386, lines 1256–1284, where the spectrum is integer. A
weighted time average for a generator with a gap is used by Hastings and Wen,
arXiv:cond-mat/0503554, with a Gaussian weight, for which the commutator equation holds up to a
small error; the constant is that of Bhatia, Davis and McIntosh, Linear Algebra Appl. 52–53 (1983)
45, see Bhatia, *Matrix Analysis*, section VII.2.

## Main definitions

* `LGT.GapAverage.HasGap` — different points of the spectrum are at least `Δ` apart.
* `LGT.GapAverage.average`, `LGT.GapAverage.primitive` — the maps `𝒟` and `𝒮`.

## Main results

* `LGT.GapAverage.commute_average_self`, `LGT.GapAverage.lie_primitive`.
* `LGT.GapAverage.norm_average_le`, `LGT.GapAverage.norm_primitive_le`.
* `LGT.GapAverage.average_mem`, `LGT.GapAverage.primitive_mem` — locality.
-/

namespace LGT

namespace GapAverage

open NormedSpace MeasureTheory Set PeriodicAverage GapKernel

open scoped Real

variable {A : Type*} [CStarAlgebra A]

/-- **Gap**: any two different points of the spectrum of `N` are at a distance at least `Δ`. -/
def HasGap (N : A) (Δ : ℝ) : Prop :=
  ∀ μ ∈ spectrum ℝ N, ∀ ν ∈ spectrum ℝ N, μ ≠ ν → Δ ≤ |μ - ν|

/-! ### The spectral resolution of a generator with a gap -/

section Resolution

variable {N : A} {Δ : ℝ}

theorem HasGap.finite (h : HasGap N Δ) (hΔ : 0 < Δ) : (spectrum ℝ N).Finite := by
  have hK : IsCompact (spectrum ℝ N) := ContinuousFunctionalCalculus.isCompact_spectrum N
  have hd : DiscreteTopology (spectrum ℝ N) :=
    DiscreteTopology.of_forall_le_dist hΔ fun x y hxy ↦
      h x x.property y y.property fun e ↦ hxy (Subtype.ext e)
  exact hK.finite ⟨hd⟩

/-- **The spectral resolution**: `1 = Σ_μ P_μ` with `N P_μ = P_μ N = μ P_μ`, a finite sum, and
everything that commutes with `N` commutes with the `P_μ`. -/
theorem HasGap.exists_resolution (h : HasGap N Δ) (hΔ : 0 < Δ) (hN : IsSelfAdjoint N) :
    ∃ (s : Finset ℝ) (P : ℝ → A), (∀ μ ∈ s, μ ∈ spectrum ℝ N) ∧ ∑ μ ∈ s, P μ = 1 ∧
      (∀ μ, N * P μ = (μ : ℂ) • P μ) ∧ (∀ μ, P μ * N = (μ : ℂ) • P μ) ∧
      ∀ μ Y, Commute Y N → Commute Y (P μ) := by
  classical
  have hfin := h.finite hΔ
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ N) := fun f ↦ hfin.continuousOn f
  set p : ℝ → ℝ → ℝ := fun μ x ↦ if x = μ then 1 else 0 with hp
  have hmul : ∀ μ, (fun x : ℝ ↦ x * p μ x) = fun x ↦ μ * p μ x := fun μ ↦ by
    funext x
    by_cases hx : x = μ <;> simp [hp, hx]
  refine ⟨hfin.toFinset, fun μ ↦ cfc (p μ) N, fun μ hμ ↦ hfin.mem_toFinset.mp hμ, ?_,
    fun μ ↦ ?_, fun μ ↦ ?_, fun μ Y hY ↦ (hY.symm.cfc_real _).symm⟩
  · rw [← cfc_sum (fun μ ↦ p μ) N hfin.toFinset fun μ _ ↦ hc _, ← cfc_const_one ℝ N hN]
    refine cfc_congr fun x hx ↦ ?_
    simp [hp, hfin.mem_toFinset.mpr hx, Finset.sum_apply]
  · have h1 := cfc_mul (fun x : ℝ ↦ x) (p μ) N (hc _) (hc _)
    rw [cfc_id' ℝ N hN, hmul, cfc_const_mul μ (p μ) N (hc _)] at h1
    rw [← h1, Complex.coe_smul]
  · have h1 := cfc_mul (p μ) (fun x : ℝ ↦ x) N (hc _) (hc _)
    have h2 : (fun x : ℝ ↦ p μ x * x) = fun x ↦ μ * p μ x := by
      rw [← hmul]
      funext x
      ring
    rw [cfc_id' ℝ N hN, h2, cfc_const_mul μ (p μ) N (hc _)] at h1
    rw [← h1, Complex.coe_smul]

/-- `e^a P = e^z P` if `a P = z P`. -/
theorem exp_mul_of_mul_eq {a P : A} {z : ℂ} (h : a * P = z • P) :
    exp a * P = Complex.exp z • P := by
  have h1 : ∀ m : ℕ, a ^ m * P = z ^ m • P := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, pow_succ]
  have h2 := (expSeries_hasSum_exp (𝕂 := ℂ) a).mul_right P
  have h3 := (expSeries_hasSum_exp (𝕂 := ℂ) z).smul_const P
  rw [← Complex.exp_eq_exp_ℂ] at h3
  refine h2.unique (h3.congr_fun fun m ↦ ?_)
  rw [expSeries_apply_eq, expSeries_apply_eq, smul_mul_assoc, h1, smul_assoc]

/-- `P e^a = e^z P` if `P a = z P`. -/
theorem mul_exp_of_mul_eq {a P : A} {z : ℂ} (h : P * a = z • P) :
    P * exp a = Complex.exp z • P := by
  have h1 : ∀ m : ℕ, P * a ^ m = z ^ m • P := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, pow_succ]
  have h2 := (expSeries_hasSum_exp (𝕂 := ℂ) a).mul_left P
  have h3 := (expSeries_hasSum_exp (𝕂 := ℂ) z).smul_const P
  rw [← Complex.exp_eq_exp_ℂ] at h3
  refine h2.unique (h3.congr_fun fun m ↦ ?_)
  rw [expSeries_apply_eq, expSeries_apply_eq, mul_smul_comm, h1, smul_assoc]

/-- The evolution of a matrix element between two eigenvalues is a phase. -/
theorem flow_corner {P Q : A} {μ ν : ℝ} (hP : N * P = (μ : ℂ) • P) (hQ : Q * N = (ν : ℂ) • Q)
    (X : A) (t : ℝ) :
    flow N t (P * X * Q) = Complex.exp ((t * (μ - ν) : ℝ) * Complex.I) • (P * X * Q) := by
  have h1 : exp (t • (Complex.I • N)) * P = Complex.exp (t * (μ * Complex.I)) • P := by
    refine exp_mul_of_mul_eq ?_
    rw [← Complex.coe_smul, smul_smul, smul_mul_assoc, hP, smul_smul]
    congr 1
    ring
  have h2 : Q * exp ((-t) • (Complex.I • N)) = Complex.exp (-t * (ν * Complex.I)) • Q := by
    refine mul_exp_of_mul_eq ?_
    rw [← Complex.coe_smul, smul_smul, mul_smul_comm, hQ, smul_smul]
    congr 1
    push_cast
    ring
  calc flow N t (P * X * Q)
      = exp (t • (Complex.I • N)) * P * X * (Q * exp ((-t) • (Complex.I • N))) := by
        rw [flow]
        simp only [mul_assoc]
    _ = _ := by
        rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast
        ring

end Resolution

/-! ### The two averages -/

private theorem integral_mem_of_isClosed {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B]
    {S : Subalgebra ℂ B} (hS : IsClosed (S : Set B)) {f : ℝ → B} (hf : Integrable f)
    (h : ∀ t, f t ∈ S) : ∫ t, f t ∈ S := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  have hg : Integrable fun t ↦ (⟨f t, h t⟩ : S) := by
    refine ⟨?_, hf.2⟩
    exact (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hf.1
  have h1 := (S.toSubmodule.subtypeL.restrictScalars ℝ).integral_comp_comm hg
  change ∫ t, f t = _ at h1
  rw [h1]
  exact Subtype.property _

section Average

variable {N : A} {Δ : ℝ}

theorem integrable_kernel_smul_flow (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (X : A) :
    Integrable fun t : ℝ ↦ kernel (Δ * t) • flow N t X := by
  refine ((integrable_kernel_mul hΔ).norm.mul_const ‖X‖).mono'
    ((integrable_kernel_mul hΔ).aestronglyMeasurable.smul
      (continuous_flow N X).aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_flow_le X t hN) (norm_nonneg _)

/-- **The solution of the commutator equation**: `𝒮(X) = -i ∫ G(Δ t) τ_t(X) dt`. -/
noncomputable def primitive (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) : A →ₗ[ℂ] A where
  toFun X := (-Complex.I) • ∫ t : ℝ, kernel (Δ * t) • flow N t X
  map_add' X Y := by
    simp only [flow_add, smul_add]
    rw [integral_add (integrable_kernel_smul_flow hN hΔ X) (integrable_kernel_smul_flow hN hΔ Y),
      smul_add]
  map_smul' c X := by
    simp only [flow_smul, RingHom.id_apply, smul_comm _ c, integral_smul]

/-- **The part of `X` commuting with `N`**: `𝒟(X) = X + [𝒮(X), N]`, for `N` with the gap `Δ`. -/
noncomputable def average (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) : A →ₗ[ℂ] A where
  toFun X := X + ⁅primitive hN hΔ X, N⁆
  map_add' X Y := by
    simp only [map_add, Ring.lie_def]
    noncomm_ring
  map_smul' c X := by
    simp only [map_smul, smul_lie', smul_add, RingHom.id_apply]

variable (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (X : A)

theorem primitive_apply :
    primitive hN hΔ X = (-Complex.I) • ∫ t : ℝ, kernel (Δ * t) • flow N t X := rfl

theorem average_apply : average hN hΔ X = X + ⁅primitive hN hΔ X, N⁆ := rfl

/-- **The commutator equation**: `[𝒮(X), N] = 𝒟(X) - X`. -/
theorem lie_primitive : ⁅primitive hN hΔ X, N⁆ = average hN hΔ X - X :=
  (add_sub_cancel_left _ _).symm

/-- **The bound of the solution**: `‖𝒮(X)‖ ≤ (π / (2 Δ)) ‖X‖`. -/
theorem norm_primitive_le : ‖primitive hN hΔ X‖ ≤ π / (2 * Δ) * ‖X‖ := by
  rw [primitive_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, ← integral_abs_kernel_mul hΔ,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_kernel_mul hΔ).norm.mul_const ‖X‖)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_flow_le X t hN) (norm_nonneg _)

theorem star_primitive : star (primitive hN hΔ X) = -primitive hN hΔ (star X) := by
  have h : star (∫ t : ℝ, kernel (Δ * t) • flow N t X) =
      ∫ t : ℝ, kernel (Δ * t) • flow N t (star X) := by
    rw [← starL'_apply (R := ℝ), ← ContinuousLinearEquiv.integral_comp_comm]
    simp only [starL'_apply, star_smul, star_trivial, star_flow _ _ hN]
  rw [primitive_apply, primitive_apply, star_smul, h]
  simp

theorem star_average : star (average hN hΔ X) = average hN hΔ (star X) := by
  have h := star_primitive hN hΔ X
  rw [average_apply, average_apply, star_add, Ring.lie_def, Ring.lie_def, star_sub, star_mul,
    star_mul, hN.star_eq, h]
  noncomm_ring

/-- Elements commuting with `N` are pulled out of `𝒮` on the left. -/
theorem primitive_mul_left {P : A} (hP : Commute P N) :
    primitive hN hΔ (P * X) = P * primitive hN hΔ X := by
  have h := (ContinuousLinearMap.mul ℝ A P).integral_comp_comm
    (integrable_kernel_smul_flow hN hΔ X)
  simp only [ContinuousLinearMap.mul_apply', mul_smul_comm, ← flow_mul_left N X _ hP] at h
  rw [primitive_apply, h, primitive_apply, mul_smul_comm]

/-- Elements commuting with `N` are pulled out of `𝒮` on the right. -/
theorem primitive_mul_right {P : A} (hP : Commute P N) :
    primitive hN hΔ (X * P) = primitive hN hΔ X * P := by
  have h := ((ContinuousLinearMap.mul ℝ A).flip P).integral_comp_comm
    (integrable_kernel_smul_flow hN hΔ X)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', smul_mul_assoc,
    ← flow_mul_right N X _ hP] at h
  rw [primitive_apply, h, primitive_apply, smul_mul_assoc]

/-- `𝒮` commutes with the commutator with `N`. -/
theorem primitive_lie : primitive hN hΔ ⁅N, X⁆ = ⁅N, primitive hN hΔ X⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, primitive_mul_left hN hΔ X (Commute.refl N),
    primitive_mul_right hN hΔ X (Commute.refl N)]

/-- `𝒮` vanishes on the elements that commute with `N`. -/
theorem primitive_of_commute {X : A} (hX : Commute X N) : primitive hN hΔ X = 0 := by
  have h1 : ∫ t : ℝ, kernel (Δ * t) = 0 := by
    have h2 := integral_neg_eq_self (fun t : ℝ ↦ kernel (Δ * t)) volume
    simp only [mul_neg, kernel_neg, integral_neg] at h2
    linarith
  rw [primitive_apply]
  simp only [flow_of_commute _ _ _ hX]
  rw [integral_smul_const, h1, zero_smul, smul_zero]

/-- An element commuting with `N` is its own diagonal part. -/
theorem average_of_commute {X : A} (hX : Commute X N) : average hN hΔ X = X := by
  rw [average_apply, primitive_of_commute hN hΔ hX, Ring.lie_def, zero_mul, mul_zero, sub_zero,
    add_zero]

/-- **The matrix elements of `𝒮`** between two eigenvalues at a distance at least `Δ` are those
of `X` divided by the difference of the eigenvalues. -/
theorem primitive_corner {P Q : A} {μ ν : ℝ} (hPl : N * P = (μ : ℂ) • P)
    (hPr : P * N = (μ : ℂ) • P) (hQl : N * Q = (ν : ℂ) • Q) (hQr : Q * N = (ν : ℂ) • Q)
    (h : Δ ≤ |μ - ν|) :
    ((μ : ℂ) - ν) • (P * primitive hN hΔ X * Q) = P * X * Q := by
  have h0 : ((μ : ℂ) - ν) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hΔ.trans_le h))
  rw [← primitive_mul_left hN hΔ X (hPr.trans hPl.symm),
    ← primitive_mul_right hN hΔ _ (hQr.trans hQl.symm), primitive_apply]
  have e : ∀ t : ℝ, kernel (Δ * t) • flow N t (P * X * Q) =
      ((kernel (Δ * t) : ℂ) * Complex.exp (t * (μ - ν : ℝ) * Complex.I)) • (P * X * Q) :=
    fun t ↦ by
      rw [flow_corner hPl hQr, ← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
  simp only [e]
  rw [integral_smul_const, integral_kernel_mul_mul_exp hΔ h, smul_smul, smul_smul]
  convert one_smul ℂ _
  push_cast
  field_simp
  rw [Complex.I_sq, neg_neg]

/-- **`𝒟(X)` commutes with `N`** if `N` has the gap `Δ`. -/
theorem commute_average_self (hgap : HasGap N Δ) : Commute N (average hN hΔ X) := by
  obtain ⟨s, P, hs, h1, hl, hr, -⟩ := hgap.exists_resolution hΔ hN
  set D := average hN hΔ X with hD
  -- the matrix elements of `𝒟(X)`
  have hcorner : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → P μ * D * P ν = 0 := by
    intro μ hμ ν hν hne
    have h2 := primitive_corner hN hΔ X (hl μ) (hr μ) (hl ν) (hr ν)
      (hgap μ (hs μ hμ) ν (hs ν hν) hne)
    have h3 : P μ * D * P ν = P μ * X * P ν + (P μ * primitive hN hΔ X * (N * P ν) -
        P μ * N * primitive hN hΔ X * P ν) := by
      rw [hD, average_apply, Ring.lie_def]
      noncomm_ring
    rw [h3, hl, hr, ← h2]
    simp only [mul_smul_comm, smul_mul_assoc, sub_smul]
    abel
  have hsum : ∀ Y : A, Y = ∑ μ ∈ s, ∑ ν ∈ s, P μ * Y * P ν := fun Y ↦ by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]
  have hN' : N * D - D * N = 0 := by
    rw [hsum (N * D - D * N)]
    refine Finset.sum_eq_zero fun μ hμ ↦ Finset.sum_eq_zero fun ν hν ↦ ?_
    have e : P μ * (N * D - D * N) * P ν = ((μ : ℂ) - ν) • (P μ * D * P ν) := by
      calc _ = P μ * N * D * P ν - P μ * D * (N * P ν) := by noncomm_ring
        _ = _ := by
            rw [hr, hl, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, sub_smul]
    rw [e]
    rcases eq_or_ne μ ν with rfl | hne
    · rw [sub_self, zero_smul]
    · rw [hcorner μ hμ ν hν hne, smul_zero]
  exact sub_eq_zero.mp hN'

/-- **`‖𝒟(X)‖ ≤ ‖X‖`** if `N` has the gap `Δ`: `𝒟(X)` is the limit of the averages of the
evolution of `X` over long times, `∫₀^T (τ_t(X) - 𝒟(X)) dt = -i (τ_T(𝒮(X)) - 𝒮(X))`. -/
theorem norm_average_le (hgap : HasGap N Δ) : ‖average hN hΔ X‖ ≤ ‖X‖ := by
  set D := average hN hΔ X with hD
  set S := primitive hN hΔ X with hS
  have hc : Commute D N := (commute_average_self hN hΔ X hgap).symm
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ flow N t S) (Complex.I • (flow N t X - D)) t :=
    fun t ↦ by
      refine (hasDerivAt_flow N S t).congr_deriv ?_
      have h1 : N * S - S * N = X - D := by
        rw [hD, average_apply, Ring.lie_def]
        abel
      rw [smul_lie', Ring.lie_def, ← flow_mul_left N S t (Commute.refl N),
        ← flow_mul_right N S t (Commute.refl N)]
      congr 1
      have h2 : flow N t (N * S - S * N) = flow N t (N * S) - flow N t (S * N) := by
        simp only [flow, mul_sub, sub_mul]
      have h3 : flow N t (X - D) = flow N t X - flow N t D := by
        simp only [flow, mul_sub, sub_mul]
      rw [← h2, h1, h3, flow_of_commute N D t hc]
  have hi : ∀ T : ℝ, IntervalIntegrable (fun t : ℝ ↦ flow N t X) volume 0 T := fun T ↦
    (continuous_flow N X).intervalIntegrable _ _
  have hT : ∀ T : ℝ, 0 < T → T * ‖D‖ ≤ T * ‖X‖ + 2 * ‖S‖ := fun T hT ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun t _ ↦ hd t) (Continuous.intervalIntegrable
        (((continuous_flow N X).sub continuous_const).const_smul _) _ _)
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub (hi T)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, flow_zero] at h1
    have h2 : T • D = (∫ t in (0 : ℝ)..T, flow N t X) + Complex.I • (flow N T S - S) := by
      rw [← h1, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t ↦ flow N t X) (C := ‖X‖) fun t _ ↦ norm_flow_le X t hN
    have h4 : ‖T • D‖ = T * ‖D‖ := by rw [norm_smul, Real.norm_of_nonneg hT.le]
    rw [sub_zero, abs_of_pos hT] at h3
    rw [← h4, h2]
    refine (norm_add_le _ _).trans (add_le_add (h3.trans_eq (mul_comm _ _)) ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [norm_flow_le S T hN])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hT ((2 * ‖S‖ + 1) / ε) (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ hε.ne',
    div_le_div_iff_of_pos_right hε] at h1
  have h2 := norm_nonneg S
  nlinarith

/-! ### Locality -/

variable {X}

/-- **Locality of `𝒮`**: if `N - M` commutes with `X` and `M`, every closed subalgebra containing
`M` and `X` contains `𝒮(X)`. -/
theorem primitive_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {M : A} (hM : M ∈ S)
    (hX : X ∈ S) (hMN : Commute M (N - M)) (hXN : Commute X (N - M)) :
    primitive hN hΔ X ∈ S := by
  refine S.smul_mem (integral_mem_of_isClosed hS (integrable_kernel_smul_flow hN hΔ X)
    fun t ↦ ?_) _
  have h := flow_generator_add t hMN hXN
  rw [add_sub_cancel] at h
  rw [h, ← Complex.coe_smul]
  exact S.smul_mem (flow_mem _ hS hM hX) _

/-- **Locality of `𝒟`**: if `N - M` commutes with `X` and `M`, every closed subalgebra containing
`M` and `X` contains `𝒟(X)`. -/
theorem average_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {M : A} (hM : M ∈ S)
    (hX : X ∈ S) (hMN : Commute M (N - M)) (hXN : Commute X (N - M)) :
    average hN hΔ X ∈ S := by
  have h1 := primitive_mem hN hΔ hS hM hX hMN hXN
  -- `𝒮(X)` commutes with `N - M`
  have h2 : Commute (primitive hN hΔ X) (N - M) := by
    have h3 := primitive_mem hN hΔ (S := Subalgebra.centralizer ℂ {N - M})
      (Set.isClosed_centralizer _) (M := M)
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hMN.symm)
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hXN.symm) hMN hXN
    exact (h3 (N - M) rfl).symm
  have h3 : average hN hΔ X = X + (primitive hN hΔ X * M - M * primitive hN hΔ X) := by
    have h4 := sub_eq_zero.mpr h2.eq
    rw [average_apply, Ring.lie_def, ← sub_eq_zero, ← h4]
    noncomm_ring
  rw [h3]
  exact S.add_mem hX (S.sub_mem (S.mul_mem h1 hM) (S.mul_mem hM h1))

end Average

end GapAverage

end LGT
