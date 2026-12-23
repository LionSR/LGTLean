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

Let `N` be a self-adjoint element of a C*-algebra, any two different points of whose spectrum are at
a distance at least `Δ > 0` (`HasGap`); the spectrum need not lie in `Δ ℤ`. With the
probability density `w` of `LGT.GapKernel` for the gap `Δ` and `τ_t(X) = e^{itN} X e^{-itN}`,
```
𝒟(X) = ∫ w(ξ) τ_{2πξ}(X) dξ,        𝒮(X) = -i ∫ w(ξ) (∫₀^{2πξ} τ_s(X) ds) dξ
```
satisfy `[𝒮(X), N] = 𝒟(X) - X`, `[N, 𝒟(X)] = 0`, `‖𝒟(X)‖ ≤ ‖X‖` and
`‖𝒮(X)‖ ≤ (2 √3 / Δ) ‖X‖`. The first identity and the bounds hold for every self-adjoint `N`;
the gap is used only for `[N, 𝒟(X)] = 0`. For a generator with integer spectrum
`LGT.PeriodicAverage` gives the smaller constant `π / 2` in place of `2 √3`.

Both maps are averages of the evolution and therefore preserve every closed subalgebra that
contains `X` and the local part of the generator (`average_mem`, `primitive_mem`).

This file mentions no gauge theory and belongs in QICLean.

Source: the commutator equation of perturbation theory, arXiv:1105.0675, lines 1799–1895, and
arXiv:1509.05386, lines 1247–1271, where the spectrum is integer. The use of an integrable
function for a gap follows Hastings and Wen, arXiv:cond-mat/0503554; compare Bhatia, *Matrix
Analysis*, section VII.2.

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

variable {N : A} {Δ : ℝ} (hΔ : 0 < Δ)

/-- The integral `∫₀^t τ_s(X) ds`. -/
noncomputable def timeIntegral (N : A) (t : ℝ) (X : A) : A := ∫ s in (0 : ℝ)..t, flow N s X

theorem timeIntegral_add (N : A) (t : ℝ) (X Y : A) :
    timeIntegral N t (X + Y) = timeIntegral N t X + timeIntegral N t Y := by
  simp only [timeIntegral, flow_add]
  exact intervalIntegral.integral_add ((continuous_flow N X).intervalIntegrable _ _)
    ((continuous_flow N Y).intervalIntegrable _ _)

theorem timeIntegral_smul (N : A) (t : ℝ) (c : ℂ) (X : A) :
    timeIntegral N t (c • X) = c • timeIntegral N t X := by
  simp only [timeIntegral, flow_smul, intervalIntegral.integral_smul]

theorem continuous_timeIntegral (N X : A) : Continuous fun t ↦ timeIntegral N t X :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_flow N X).intervalIntegrable a b) 0

theorem norm_timeIntegral_le (hN : IsSelfAdjoint N) (t : ℝ) (X : A) :
    ‖timeIntegral N t X‖ ≤ |t| * ‖X‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s ↦ flow N s X) (C := ‖X‖) fun s _ ↦ norm_flow_le X s hN
  rwa [sub_zero, mul_comm] at h

/-- `[i N, ∫₀^t τ_s(X) ds] = τ_t(X) - X`. -/
theorem lie_timeIntegral (N X : A) (t : ℝ) :
    ⁅Complex.I • N, timeIntegral N t X⁆ = flow N t X - X := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ flow N s X)
      (adCLM (Complex.I • N) (flow N s X)) s := hasDerivAt_flow N X
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ ↦ hd s)
    (((adCLM (Complex.I • N)).continuous.comp (continuous_flow N X)).intervalIntegrable _ _)
  rw [(adCLM (Complex.I • N)).intervalIntegral_comp_comm
    ((continuous_flow N X).intervalIntegrable _ _), flow_zero] at h
  exact h

include hΔ

theorem integrable_weight_smul_flow (hN : IsSelfAdjoint N) (X : A) :
    Integrable fun ξ : ℝ ↦ weight (Δ / 2) ξ • flow N (2 * π * ξ) X := by
  have hL : 0 < Δ / 2 := by positivity
  refine ((integrable_weight hL).mul_const ‖X‖).mono' (Continuous.aestronglyMeasurable
    ((continuous_weight _).smul ((continuous_flow N X).comp (continuous_const.mul continuous_id))))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg hL ξ)]
  exact mul_le_mul_of_nonneg_left (norm_flow_le X _ hN) (weight_nonneg hL ξ)

theorem norm_weight_smul_timeIntegral_le (hN : IsSelfAdjoint N) (X : A) (ξ : ℝ) :
    ‖weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X‖ ≤
      2 * π * |ξ| * weight (Δ / 2) ξ * ‖X‖ := by
  have hL : 0 < Δ / 2 := by positivity
  have h1 : |2 * π * ξ| = 2 * π * |ξ| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg hL ξ)]
  calc _ ≤ weight (Δ / 2) ξ * (|2 * π * ξ| * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_timeIntegral_le hN _ X) (weight_nonneg hL ξ)
    _ = _ := by rw [h1]; ring

theorem integrable_weight_smul_timeIntegral (hN : IsSelfAdjoint N) (X : A) :
    Integrable fun ξ : ℝ ↦ weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X :=
  ((integral_abs_mul_weight_le (L := Δ / 2) (by positivity)).1.mul_const ‖X‖).mono'
    (Continuous.aestronglyMeasurable ((continuous_weight _).smul
      ((continuous_timeIntegral N X).comp (continuous_const.mul continuous_id))))
    (Filter.Eventually.of_forall (norm_weight_smul_timeIntegral_le hΔ hN X))

omit hΔ in
/-- **The part of `X` commuting with `N`**: `𝒟(X) = ∫ w(ξ) τ_{2πξ}(X) dξ`. -/
noncomputable def average (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) : A →ₗ[ℂ] A where
  toFun X := ∫ ξ : ℝ, weight (Δ / 2) ξ • flow N (2 * π * ξ) X
  map_add' X Y := by
    simp only [flow_add, smul_add]
    exact integral_add (integrable_weight_smul_flow hΔ hN X) (integrable_weight_smul_flow hΔ hN Y)
  map_smul' c X := by
    simp only [flow_smul, RingHom.id_apply, smul_comm _ c, integral_smul]

omit hΔ in
/-- **The solution of the commutator equation**:
`𝒮(X) = -i ∫ w(ξ) (∫₀^{2πξ} τ_s(X) ds) dξ`. -/
noncomputable def primitive (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) : A →ₗ[ℂ] A where
  toFun X := (-Complex.I) • ∫ ξ : ℝ, weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X
  map_add' X Y := by
    simp only [timeIntegral_add, smul_add]
    rw [integral_add (integrable_weight_smul_timeIntegral hΔ hN X)
      (integrable_weight_smul_timeIntegral hΔ hN Y), smul_add]
  map_smul' c X := by
    simp only [timeIntegral_smul, RingHom.id_apply, smul_comm _ c, integral_smul]

omit hΔ
variable (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (X : A)

theorem average_apply :
    average hN hΔ X = ∫ ξ : ℝ, weight (Δ / 2) ξ • flow N (2 * π * ξ) X := rfl

theorem primitive_apply : primitive hN hΔ X =
    (-Complex.I) • ∫ ξ : ℝ, weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X := rfl

/-- **The commutator equation**: `[𝒮(X), N] = 𝒟(X) - X`, for every self-adjoint `N`. -/
theorem lie_primitive : ⁅primitive hN hΔ X, N⁆ = average hN hΔ X - X := by
  have hL : 0 < Δ / 2 := by positivity
  have h1 := (adCLM (Complex.I • N)).integral_comp_comm
    (integrable_weight_smul_timeIntegral hΔ hN X)
  have h2 : ∀ ξ : ℝ, adCLM (Complex.I • N) (weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X) =
      weight (Δ / 2) ξ • flow N (2 * π * ξ) X - weight (Δ / 2) ξ • X := fun ξ ↦ by
    rw [map_smul, adCLM_apply, lie_timeIntegral, smul_sub]
  simp only [h2] at h1
  rw [integral_sub (integrable_weight_smul_flow hΔ hN X) ((integrable_weight hL).smul_const X),
    integral_smul_const, integral_weight hL, one_smul, adCLM_apply, smul_lie'] at h1
  rw [average_apply, h1, primitive_apply, smul_lie', neg_smul, ← smul_neg]
  congr 1
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

theorem norm_average_le : ‖average hN hΔ X‖ ≤ ‖X‖ := by
  have hL : 0 < Δ / 2 := by positivity
  rw [average_apply]
  refine (norm_integral_le_of_norm_le ((integrable_weight hL).mul_const ‖X‖)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (weight_nonneg hL ξ)]
    exact mul_le_mul_of_nonneg_left (norm_flow_le X _ hN) (weight_nonneg hL ξ)
  · rw [integral_mul_const, integral_weight hL, one_mul]

/-- **The bound of the solution**: `‖𝒮(X)‖ ≤ (2 √3 / Δ) ‖X‖`. -/
theorem norm_primitive_le : ‖primitive hN hΔ X‖ ≤ 2 * √3 / Δ * ‖X‖ := by
  obtain ⟨h1, h2⟩ := integral_abs_mul_weight_le (L := Δ / 2) (by positivity)
  rw [primitive_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_integral_le_of_norm_le (h1.mul_const ‖X‖) (Filter.Eventually.of_forall
    (norm_weight_smul_timeIntegral_le hΔ hN X))).trans ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right (h2.trans_eq ?_) (norm_nonneg X)
  field_simp

theorem star_average : star (average hN hΔ X) = average hN hΔ (star X) := by
  rw [average_apply, average_apply, ← starL'_apply (R := ℝ),
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [starL'_apply, star_smul, star_flow _ _ hN, star_trivial]

theorem star_primitive : star (primitive hN hΔ X) = -primitive hN hΔ (star X) := by
  have h : star (∫ ξ : ℝ, weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) X) =
      ∫ ξ : ℝ, weight (Δ / 2) ξ • timeIntegral N (2 * π * ξ) (star X) := by
    rw [← starL'_apply (R := ℝ), ← ContinuousLinearEquiv.integral_comp_comm]
    simp only [starL'_apply, star_smul, star_trivial, timeIntegral, star_integral,
      star_flow _ _ hN]
  rw [primitive_apply, primitive_apply, star_smul, h]
  simp

/-- An element commuting with `N` is its own diagonal part. -/
theorem average_of_commute {X : A} (hX : Commute X N) : average hN hΔ X = X := by
  have hL : 0 < Δ / 2 := by positivity
  simp only [average_apply, flow_of_commute N X _ hX]
  rw [integral_smul_const, integral_weight hL, one_smul]

/-- **`𝒟(X)` commutes with `N`** if `N` has the gap `Δ`. -/
theorem commute_average_self (hgap : HasGap N Δ) : Commute N (average hN hΔ X) := by
  have hL : 0 < Δ / 2 := by positivity
  obtain ⟨s, P, hs, h1, hl, hr, -⟩ := hgap.exists_resolution hΔ hN
  set D := average hN hΔ X with hD
  -- the matrix elements of `𝒟(X)`
  have hcorner : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → P μ * D * P ν = 0 := by
    intro μ hμ ν hν hne
    have e1 : P μ * D * P ν = ∫ ξ : ℝ, weight (Δ / 2) ξ • flow N (2 * π * ξ) (P μ * X * P ν) := by
      set T : A →L[ℝ] A := ((ContinuousLinearMap.mul ℝ A).flip (P ν)).comp
        (ContinuousLinearMap.mul ℝ A (P μ))
      have h2 := T.integral_comp_comm (integrable_weight_smul_flow hΔ hN X)
      have h3 : ∀ Y, T Y = P μ * Y * P ν := fun Y ↦ rfl
      rw [hD, average_apply, ← h3, ← h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [h3]
      have hPl : Commute (P μ) N := (hr μ).trans (hl μ).symm
      have hPr : Commute (P ν) N := (hr ν).trans (hl ν).symm
      rw [flow_mul_right N _ _ hPr, flow_mul_left N _ _ hPl, mul_smul_comm, smul_mul_assoc]
    have e2 : ∀ ξ : ℝ, weight (Δ / 2) ξ • flow N (2 * π * ξ) (P μ * X * P ν) =
        ((weight (Δ / 2) ξ : ℂ) * Complex.exp ((2 * π * ξ * (μ - ν) : ℝ) * Complex.I)) •
          (P μ * X * P ν) := fun ξ ↦ by
      rw [flow_corner (hl μ) (hr ν), ← Complex.coe_smul, smul_smul]
    simp only [e2] at e1
    rw [e1, integral_smul_const, integral_weight_mul_exp_eq_zero hL, zero_smul]
    have := hgap μ (hs μ hμ) ν (hs ν hν) hne
    linarith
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

/-! ### Locality -/

variable {X}

/-- **Locality of `𝒟`**: if `N - M` commutes with `X` and `M`, every closed subalgebra containing
`M` and `X` contains `𝒟(X)`. -/
theorem average_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {M : A} (hM : M ∈ S)
    (hX : X ∈ S) (hMN : Commute M (N - M)) (hXN : Commute X (N - M)) :
    average hN hΔ X ∈ S := by
  refine integral_mem_of_isClosed hS (integrable_weight_smul_flow hΔ hN X) fun ξ ↦ ?_
  have h := flow_generator_add (2 * π * ξ) hMN hXN
  rw [add_sub_cancel] at h
  rw [h, ← Complex.coe_smul]
  exact S.smul_mem (flow_mem _ hS hM hX) _

/-- **Locality of `𝒮`**: if `N - M` commutes with `X` and `M`, every closed subalgebra containing
`M` and `X` contains `𝒮(X)`. -/
theorem primitive_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {M : A} (hM : M ∈ S)
    (hX : X ∈ S) (hMN : Commute M (N - M)) (hXN : Commute X (N - M)) :
    primitive hN hΔ X ∈ S := by
  refine S.smul_mem (integral_mem_of_isClosed hS (integrable_weight_smul_timeIntegral hΔ hN X)
    fun ξ ↦ ?_) _
  rw [← Complex.coe_smul]
  refine S.smul_mem (integral_mem hS (continuous_flow N X) (fun s ↦ ?_) _ _) _
  have h := flow_generator_add s hMN hXN
  rw [add_sub_cancel] at h
  rw [h]
  exact flow_mem _ hS hM hX

end Average

end GapAverage

end LGT
