/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LinearRate
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The creation of pairs: exact leakage and optimality of the exponent

Let `H` act on configurations `|n⟩`, `n = 0, 1, …`, as
```
H |n⟩ = r ((n + 1) |n + 1⟩ + n |n - 1⟩) .
```
This is `r (a† b† + a b)` on the states with `n` bosons of each of two kinds. Then
```
e^{-itH} |0⟩ = ∑_n (-i tanh (r t))^n / cosh (r t) |n⟩
```
(`ManyBody.hasSum_pairVacuum`), and the part with more than `Λ` pairs has norm exactly
`|tanh (r t)|^{Λ + 1}` (`ManyBody.norm_pairVacuum_sub_starProjection`). For a leakage of at most `ε`
it is necessary that
```
Λ + 1 ≥ (e^{2 |r t|} - 1) / 2 · log (1/ε)
```
(`ManyBody.le_cutoff_of_pairVacuum`). The closure of `H` is self-adjoint
(`ManyBody.isSelfAdjoint_closure_pair`), and its rate is linear with `γ = 2 |r|` and `β = |r|`
(`ManyBody.isLinearRate_pair`). So the cutoff
`(13/12) e^{γ |t|} (β/γ + log (1/ε))` of `ManyBody.IsLinearRate.leakage_le_of_cutoff` has the
correct exponent and the correct dependence on `ε`. No bound under the hypotheses of that theorem
can replace the exponential function of the time by a power.

The configurations `|n⟩` are an arbitrary sequence of elements of a basis, so that the statements
apply to one pair of modes inside a larger system, if the other terms vanish on the sequence.

*Proof.* The series `∑_n z^n |n⟩` is an analytic function of `z` in the unit disc. The generator is
closed, so that its value on the series is the sum of the values on the terms. The function above
then solves the Schrödinger equation, and the solution is unique. No condition of self-adjointness
is used.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M}

/-- **Uniqueness for the Schrödinger equation**: a differentiable curve in the domain of the
generator that solves the equation is the orbit of its initial value. -/
theorem UnitaryFlow.eq_apply_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {V : UnitaryFlow E} {ψ v : ℝ → E} (hd : ∀ t, HasDerivAt ψ (v t) t)
    (hg : ∀ t, (ψ t, v t) ∈ V.generatorGraph) (t : ℝ) : ψ t = V t (ψ 0) := by
  have h1 : ∀ t, HasDerivAt (fun t ↦ V (-1 * t) (ψ t)) 0 t := fun t ↦ by
    refine (UnitaryFlow.hasDerivAt_apply_comp (hd t) (hg t) (-1)).congr_deriv ?_
    rw [neg_one_smul, neg_add_cancel, map_zero]
  have h2 := is_const_of_deriv_eq_zero (fun t ↦ (h1 t).differentiableAt) (fun t ↦ (h1 t).deriv) t 0
  simp only [mul_zero, V.map_zero] at h2
  rw [← h2, ← V.map_add, show t + -1 * t = 0 by ring, V.map_zero]

/-! ### Geometric series of configurations -/

section Geometric

variable (b) (k : ℕ → κ)

/-- The state `∑_n z^n |k n⟩` for `|z| < 1`. -/
private def geom (z : ℂ) : ℓ²(κ, ℂ) := ∑' n : ℕ, z ^ n • toL2 b (b (k n))

/-- The derivative of the geometric series. -/
private def geom' (z : ℂ) : ℓ²(κ, ℂ) := ∑' n : ℕ, ((n : ℂ) * z ^ (n - 1)) • toL2 b (b (k n))

private theorem summable_mul_pow {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1) := by
  refine (summable_nat_add_iff 1).mp ?_
  have h2 := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := ρ) (by rwa [Real.norm_of_nonneg h0])
  refine (h3.add (summable_geometric_of_lt_one h0 h1)).congr fun n ↦ ?_
  rw [Nat.add_sub_cancel]
  push_cast
  ring

variable {b k}

private theorem norm_smul_toL2_basis (c : ℂ) (j : κ) : ‖c • toL2 b (b j)‖ = ‖c‖ := by
  rw [norm_smul, norm_toL2_basis, mul_one]

private theorem hasSum_geom {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n • toL2 b (b (k n))) (geom b k z) :=
  (Summable.of_norm (by
    simpa only [norm_smul_toL2_basis, norm_pow] using
      summable_geometric_of_lt_one (norm_nonneg z) hz)).hasSum

private theorem hasSum_geom' {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) * z ^ (n - 1)) • toL2 b (b (k n))) (geom' b k z) :=
  (Summable.of_norm (by
    simpa only [norm_smul_toL2_basis, norm_mul, norm_pow, Complex.norm_natCast] using
      summable_mul_pow (norm_nonneg z) hz)).hasSum

private theorem hasDerivAt_geom {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (geom b k) (geom' b k z) z := by
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hzρ.le
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (t := Metric.ball 0 ρ) (y₀ := 0)
    (u := fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1)) (g := fun n z ↦ z ^ n • toL2 b (b (k n)))
    (g' := fun n z ↦ ((n : ℂ) * z ^ (n - 1)) • toL2 b (b (k n)))
    (summable_mul_pow hρ0 hρ) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n w _ ↦ (hasDerivAt_pow n w).smul_const _) (fun n w hw ↦ ?_)
    (Metric.mem_ball_self ((norm_nonneg z).trans_lt hzρ)) (hasSum_geom (by simp)).summable
    (mem_ball_zero_iff.mpr hzρ)
  rw [norm_smul_toL2_basis, norm_mul, norm_pow, Complex.norm_natCast]
  have := (mem_ball_zero_iff.mp hw).le
  gcongr

end Geometric

/-! ### The evolution of the vacuum -/

section Vacuum

variable {k : ℕ → κ} {r : ℝ} {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hH : ∀ n : ℕ, H (b (k n)) =
    (r : ℂ) • ((n + 1 : ℂ) • b (k (n + 1)) + (n : ℂ) • b (k (n - 1))))
  (hU : IsGeneratedBy b U H)
include hH hU

/-- The geometric series are in the domain of the generator. -/
private theorem geom_mem_generatorGraph {z : ℂ} (hz : ‖z‖ < 1) :
    (geom b k z, -Complex.I • ((r : ℂ) • (z • geom b k z + (1 + z ^ 2) • geom' b k z))) ∈
      U.generatorGraph := by
  have hs : ∀ N : ℕ, (∑ n ∈ Finset.range N, z ^ n • toL2 b (b (k n)),
      -Complex.I • ∑ n ∈ Finset.range N, z ^ n • toL2 b (H (b (k n)))) ∈ U.generatorGraph :=
    fun N ↦ by
      have h1 : (toL2 b (∑ n ∈ Finset.range N, z ^ n • b (k n)), -Complex.I • toL2 b
          (H (∑ n ∈ Finset.range N, z ^ n • b (k n)))) ∈ U.generatorGraph :=
        hU (∑ n ∈ Finset.range N, z ^ n • b (k n))
      simpa only [map_sum, map_smul] using h1
  refine U.isClosed_generatorGraph.mem_of_tendsto
    (((hasSum_geom hz).tendsto_sum_nat).prodMk_nhds (Tendsto.const_smul ?_ _))
    (Eventually.of_forall hs)
  -- the sum of the images
  have h1 := (hasSum_geom (b := b) (k := k) hz).const_smul z
  have h2 := (hasSum_geom' (b := b) (k := k) hz)
  have h3 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * z ^ n) • toL2 b (b (k (n + 1)))) (geom' b k z) := by
    refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((n : ℂ) * z ^ (n - 1)) • toL2 b (b (k n)))
      1).mpr h2 |>.congr_fun ?_ |> fun h ↦ by simpa using h
    intro n
    simp
  have h4 : HasSum (fun n : ℕ ↦ ((n : ℂ) * z ^ n) • toL2 b (b (k (n - 1))))
      (z • geom b k z + z ^ 2 • geom' b k z) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h5 := h1.add (h2.const_smul (z ^ 2))
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    refine h5.congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, smul_smul, smul_smul, ← add_smul]
      congr 1
      rcases n with _ | n
      · push_cast
        ring
      · rw [show n + 1 + 1 - 1 = n + 1 from rfl]
        push_cast
        ring
  have h6 := (h3.add h4).const_smul (r : ℂ)
  have h7 : geom' b k z + (z • geom b k z + z ^ 2 • geom' b k z) =
      z • geom b k z + (1 + z ^ 2) • geom' b k z := by
    module
  rw [h7] at h6
  refine (h6.congr_fun fun n ↦ ?_).tendsto_sum_nat
  rw [hH, map_smul, map_add, map_smul, map_smul]
  module

/-- **The vacuum under the creation of pairs**: `U(t) |0⟩ = ∑_n (-i tanh (r t))^n / cosh (r t) |n⟩`.
-/
theorem hasSum_pairVacuum (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-Complex.I * Real.tanh (r * t)) ^ n * (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ)) •
      toL2 b (b (k n))) (U t (toL2 b (b (k 0)))) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun t ↦ -Complex.I * Real.tanh (r * t) := ⟨_, rfl⟩
  have hz1 : ∀ t, ‖z t‖ < 1 := fun t ↦ by
    rw [hz, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact Real.abs_tanh_lt_one _
  have hlin : ∀ t, HasDerivAt (fun t : ℝ ↦ r * t) r t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul r
  have hc : ∀ t, Real.cosh (r * t) ≠ 0 := fun t ↦ (Real.cosh_pos _).ne'
  have hcd : ∀ t, HasDerivAt (fun t ↦ ((Real.cosh (r * t))⁻¹ : ℝ))
      (-(r * Real.tanh (r * t) * (Real.cosh (r * t))⁻¹)) t := fun t ↦ by
    refine (((Real.hasDerivAt_cosh _).comp t (hlin t)).inv (hc t)).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have := hc t
    change -(Real.sinh (r * t) * r) / Real.cosh (r * t) ^ 2 = _
    field_simp
  have htd : ∀ t, HasDerivAt (fun t ↦ Real.tanh (r * t)) (r * (1 - Real.tanh (r * t) ^ 2)) t :=
    fun t ↦ by
      have h1 := ((Real.hasDerivAt_sinh _).comp t (hlin t)).mul (hcd t)
      refine (h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
      · rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
        rfl
      · rw [Real.tanh_eq_sinh_div_cosh]
        have := hc t
        change Real.cosh (r * t) * r * (Real.cosh (r * t))⁻¹ + Real.sinh (r * t) *
          -(r * (Real.sinh (r * t) / Real.cosh (r * t)) * (Real.cosh (r * t))⁻¹) = _
        field_simp
        ring
  have hzd : ∀ t, HasDerivAt z (-Complex.I * r * (1 + z t ^ 2)) t := fun t ↦ by
    rw [hz]
    refine ((htd t).ofReal_comp.const_mul (-Complex.I)).congr_deriv ?_
    push_cast
    linear_combination (-Complex.I * r * (Complex.tanh (r * t)) ^ 2) * -Complex.I_sq
  -- the solution, transported back by the group
  set ψ : ℝ → ℓ²(κ, ℂ) := fun t ↦ (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ) • geom b k (z t) with hψ
  have hψg : ∀ t, (ψ t, (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ) • -Complex.I • ((r : ℂ) •
      (z t • geom b k (z t) + (1 + z t ^ 2) • geom' b k (z t)))) ∈ U.generatorGraph := fun t ↦
    U.generatorGraph.smul_mem (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ)
      (geom_mem_generatorGraph hH hU (hz1 t))
  have hψd : ∀ t, HasDerivAt ψ ((((Real.cosh (r * t))⁻¹ : ℝ) : ℂ) • -Complex.I • ((r : ℂ) •
      (z t • geom b k (z t) + (1 + z t ^ 2) • geom' b k (z t)))) t := fun t ↦ by
    have h1 := (hcd t).ofReal_comp.smul ((hasDerivAt_geom (b := b) (k := k) (hz1 t)).scomp t
      (hzd t))
    refine h1.congr_deriv ?_
    have h2 : ((-(r * Real.tanh (r * t) * (Real.cosh (r * t))⁻¹) : ℝ) : ℂ) =
        (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ) * (-Complex.I * (r * z t)) := by
      simp only [hz]
      generalize Real.tanh (r * t) = τ
      generalize (Real.cosh (r * t))⁻¹ = c
      push_cast
      linear_combination (r * τ * c) * -Complex.I_sq
    rw [h2, Function.comp_apply]
    module
  have h3 : ψ 0 = toL2 b (b (k 0)) := by
    have h4 : z 0 = 0 := by simp [hz]
    rw [hψ]
    simp only [h4, mul_zero, Real.cosh_zero, inv_one, Complex.ofReal_one, one_smul]
    have h5 := (hasSum_geom (b := b) (k := k) (z := 0) (by simp)).unique
      (hasSum_single 0 fun n hn ↦ by rw [zero_pow hn, zero_smul])
    rw [h5, pow_zero, one_smul]
  rw [← h3, ← UnitaryFlow.eq_apply_of_hasDerivAt hψd hψg t]
  refine ((hasSum_geom (b := b) (k := k) (hz1 t)).const_smul
    (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ)).congr_fun fun n ↦ ?_
  rw [smul_smul, mul_comm, hz]

/-- **The exact leakage of the vacuum**: the norm of the part of `U(t) |0⟩` with more than `Λ` pairs
is `|tanh (r t)|^{Λ + 1}`. -/
theorem norm_pairVacuum_sub_starProjection (hk : Function.Injective k) {P : κ → Prop} {Λ : ℕ}
    (hP : ∀ n, P (k n) ↔ n ≤ Λ) (t : ℝ) :
    ‖U t (toL2 b (b (k 0))) - (cutoffSpace P).starProjection (U t (toL2 b (b (k 0))))‖ =
      |Real.tanh (r * t)| ^ (Λ + 1) := by
  classical
  set y := U t (toL2 b (b (k 0))) with hy
  have hsum := hasSum_pairVacuum hH hU t
  set c : ℕ → ℂ := fun n ↦ (-Complex.I * Real.tanh (r * t)) ^ n *
    (((Real.cosh (r * t))⁻¹ : ℝ) : ℂ) with hc
  -- the coordinates of the state
  have hcoord : ∀ j, HasSum (fun n ↦ c n * (if k n = j then 1 else 0)) (y j) := fun j ↦ by
    refine (hsum.mapL (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 j)).congr_fun fun n ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    change _ = toL2 b (b (k n)) j
    rw [toL2_apply, b.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hyk : ∀ n, y (k n) = c n := fun n ↦ by
    refine (hcoord (k n)).unique ?_
    convert hasSum_single n fun m hm ↦ ?_ using 1
    · simp
    · rw [ite_eq_right fun h ↦ hm (hk h), mul_zero]
  have hy0 : ∀ j ∉ Set.range k, y j = 0 := fun j hj ↦ by
    refine (hcoord j).unique ?_
    convert hasSum_zero using 2 with n
    rw [ite_eq_right fun h ↦ hj ⟨n, h⟩, mul_zero]
  set τ := Real.tanh (r * t) with hτ
  have hτ1 : τ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one τ).mpr (Real.abs_tanh_lt_one _)
  have hcosh : (Real.cosh (r * t))⁻¹ ^ 2 = 1 - τ ^ 2 := by
    have h1 := Real.cosh_sq (r * t)
    have h2 := (Real.cosh_pos (r * t)).ne'
    rw [hτ, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  have hcn : ∀ n, ‖c n‖ ^ 2 = (τ ^ 2) ^ n * (1 - τ ^ 2) := fun n ↦ by
    rw [hc]
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, sq_abs, sq_abs, hcosh]
  -- the sum of the squares
  have h1 := LGT.FluxTail.hasSum_norm_sq (y - (cutoffSpace P).starProjection y)
  have h2 : HasSum (fun n ↦ if n ≤ Λ then 0 else (τ ^ 2) ^ n * (1 - τ ^ 2))
      (‖y - (cutoffSpace P).starProjection y‖ ^ 2) := by
    refine ((hk.hasSum_iff fun j hj ↦ ?_).mpr h1).congr_fun fun n ↦ ?_
    · rw [lp.coeFn_sub, Pi.sub_apply, starProjection_cutoffSpace_apply, hy0 j hj]
      simp
    · rw [Function.comp_apply, lp.coeFn_sub, Pi.sub_apply, starProjection_cutoffSpace_apply, hyk]
      by_cases hn : n ≤ Λ
      · rw [ite_eq_left ((hP n).mpr hn), ite_eq_left hn, sub_self, norm_zero,
          zero_pow two_ne_zero]
      · rw [ite_eq_right fun h ↦ hn ((hP n).mp h), ite_eq_right hn, sub_zero, hcn]
  have h3 : HasSum (fun n ↦ if n ≤ Λ then 0 else (τ ^ 2) ^ n * (1 - τ ^ 2))
      ((τ ^ 2) ^ (Λ + 1)) := by
    refine (hasSum_nat_add_iff' (Λ + 1)).mp ?_
    rw [Finset.sum_eq_zero fun n hn ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),
      sub_zero]
    have h4 := ((hasSum_geometric_of_lt_one (sq_nonneg τ) hτ1).mul_left
      ((τ ^ 2) ^ (Λ + 1) * (1 - τ ^ 2)))
    rw [mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hτ1).ne', mul_one] at h4
    refine h4.congr_fun fun n ↦ ?_
    rw [ite_eq_right (by omega), pow_add]
    ring
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [h2.unique h3, ← pow_mul, ← pow_mul, mul_comm (Λ + 1) 2, pow_mul |τ|, sq_abs, ← pow_mul]

/-- **The cutoff that is necessary**: if the part of `U(t) |0⟩` with more than `Λ` pairs has norm at
most `ε`, then `Λ + 1 ≥ (e^{2 |r t|} - 1) / 2 · log (1/ε)`. So the factor `e^{γ |t|}` in
`ManyBody.IsLinearRate.leakage_le_of_cutoff`, with `γ = 2 |r|`, is needed, and also the factor
`log (1/ε)`. -/
theorem le_cutoff_of_pairVacuum (hk : Function.Injective k) {P : κ → Prop} {Λ : ℕ}
    (hP : ∀ n, P (k n) ↔ n ≤ Λ) {t ε : ℝ}
    (h : ‖U t (toL2 b (b (k 0))) - (cutoffSpace P).starProjection (U t (toL2 b (b (k 0))))‖ ≤ ε) :
    (Real.exp (2 * |r * t|) - 1) / 2 * Real.log (1 / ε) ≤ Λ + 1 := by
  rw [norm_pairVacuum_sub_starProjection hH hU hk hP] at h
  set u := |r * t| with hu
  have hT : |Real.tanh (r * t)| = Real.tanh u := by
    rcases abs_cases (r * t) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hu, h1, abs_of_nonneg (LGT.tanh_nonneg h2)]
    · rw [hu, h1, Real.tanh_neg, abs_of_nonpos]
      have := LGT.tanh_nonneg (neg_nonneg.mpr h2.le)
      rw [Real.tanh_neg] at this
      linarith
  rw [hT] at h
  rcases (abs_nonneg (r * t)).eq_or_lt with h0 | h0
  · rw [hu, ← h0]
    simp only [mul_zero, Real.exp_zero, sub_self, zero_div, zero_mul]
    positivity
  have he : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by positivity)
  have hTe : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
    have := (Real.exp_pos u).ne'
    field_simp
  have hT0 : 0 < Real.tanh u := by
    rw [hTe]
    exact div_pos (by linarith) (by linarith)
  have h1 := Real.log_le_log (pow_pos hT0 _) h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hT0)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
  rw [Real.log_inv, hTe, inv_div] at h2
  rw [hTe] at h1
  have h3 : (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1) - 1 = 2 / (Real.exp (2 * u) - 1) := by
    have : Real.exp (2 * u) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h3] at h2
  have h4 : Real.log (1 / ε) ≤ (Λ + 1) * (2 / (Real.exp (2 * u) - 1)) := by
    rw [one_div, Real.log_inv]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Λ + 1)
    linarith
  refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans_eq ?_
  have : Real.exp (2 * u) - 1 ≠ 0 := by linarith
  field_simp

end Vacuum

/-! ### The Hamiltonian of the pairs as an instance -/

section Instance

variable {b : Module.Basis ℕ ℂ M} {r : ℝ}
  (hH : ∀ n : ℕ, H (b n) = (r : ℂ) • ((n + 1 : ℂ) • b (n + 1) + (n : ℂ) • b (n - 1)))
include hH

private theorem basisInner_symm_pair (x y : M) :
    basisInner b (H x) y = basisInner b x (H y) := by
  refine basisInner_apply_of_basis (fun m n ↦ ?_) x y
  rw [basisInner_basis_left, basisInner_basis_right, hH, hH]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, b.repr_self, smul_eq_mul,
    Finsupp.single_apply]
  rcases eq_or_ne n (m + 1) with rfl | h1
  · simp [show m ≠ m + 1 + 1 by omega, show m + 1 ≠ m - 1 by omega]
  rcases eq_or_ne m (n + 1) with rfl | h2
  · simp [show n ≠ n + 1 + 1 by omega, show n + 1 ≠ n - 1 by omega]
  · rw [ite_eq_right h1, ite_eq_right h2]
    rcases m with _ | m <;> rcases n with _ | n
    · simp
    · simp [show 0 ≠ n by omega]
    · simp [show 0 ≠ m by omega]
    · simp [show n + 1 ≠ m by omega, show m + 1 ≠ n by omega]

private theorem apply_basis_pair (n : ℕ) : H (b n) = (0 : ℕ → ℂ) n • b n +
    ∑ i, (![fun n : ℕ ↦ (r : ℂ) * (n + 1), fun n : ℕ ↦ (r : ℂ) * n] : Fin 2 → ℕ → ℂ) i n •
      b ((![fun n : ℕ ↦ n + 1, fun n : ℕ ↦ n - 1] : Fin 2 → ℕ → ℕ) i n) := by
  rw [hH, Fin.sum_univ_two, Pi.zero_apply, zero_smul, zero_add, smul_add, smul_smul, smul_smul]
  rfl

/-- The creation of pairs with amplitude `r` has a rate that grows linearly in the number of pairs,
with `γ = 2 |r|` and `β = |r|`. -/
theorem isLinearRate_pair :
    IsLinearRate b H id (fun n ↦ (n : ℝ)) (fun j n ↦ ‖b.repr (H (b n)) j‖) (2 * |r|) |r| := by
  refine .of_monomials (basisInner_symm_pair hH) (apply_basis_pair hH)
    (fun n ↦ Nat.cast_nonneg n) (fun i n h ↦ ?_) fun n ↦ ?_
  · fin_cases i
    · simp
    · rcases n with _ | n
      · simp at h
      · simp
  · have h1 : ‖(n + 1 : ℂ)‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    have h2 : |((n + 1 : ℕ) : ℝ) - n| = 1 := by simp
    have h3 : |((n - 1 : ℕ) : ℝ) - n| ≤ 1 := by rcases n with _ | n <;> simp
    rw [Fin.sum_univ_two]
    change ‖(r : ℂ) * (n + 1)‖ * |((n + 1 : ℕ) : ℝ) - n| +
      ‖(r : ℂ) * n‖ * |((n - 1 : ℕ) : ℝ) - n| ≤ _
    rw [h2, norm_mul, norm_mul, h1, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |r| * (n : ℝ))]

/-- The closure of the Hamiltonian of the creation of pairs is self-adjoint. So all hypotheses of
`ManyBody.IsLinearRate.leakage_le_of_cutoff` hold for it. -/
theorem isSelfAdjoint_closure_pair : IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  refine isSelfAdjoint_closure_of_monomials (basisInner_symm_pair hH) (comp := fun _ ↦ ())
    (apply_basis_pair hH) (fun _ _ _ ↦ rfl) (fun n ↦ (n : ℝ) + 1) (fun n ↦ by simp)
    (fun _ R ↦ (Set.finite_Iic ⌊R⌋₊).subset fun n hn ↦ ?_) (c := 2 * |r|) (d := 1)
    (fun i n h ↦ ?_) fun n ↦ ?_
  · exact Nat.le_floor (by linarith [hn.2])
  · fin_cases i
    · simp
    · rcases n with _ | n
      · simp at h
      · simp
  · have h1 : ‖(n + 1 : ℂ)‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    rw [Fin.sum_univ_two]
    simp [h1]
    nlinarith [abs_nonneg r]

end Instance

end ManyBody
