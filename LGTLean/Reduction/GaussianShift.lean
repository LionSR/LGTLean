/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Window
import LGTLean.Reduction.DominatedSemigroup
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# A constant shift of commuting charges is dominated

Let `u = u₀ + Σ_e κ_e Q_e²` be a diagonal energy, `u₀ ≥ 0`, `κ_e ≥ 0`, with real functions `Q_e`,
  and
let `u' = u₀ + Σ_e κ_e (Q_e - c_e)²` with real constants `c_e`. Suppose that the operators `e^{-s
  u₀}`,
`s > 0`, and `e^{i θ Q_e}`, `θ ∈ ℝ`, preserve the functions that are not negative, for an
identification of the Hilbert space with an `L²` space. Then `|f| ≤ g` implies

`|(1 + r (u' + C))⁻¹ f| ≤ (1 + r (u + C))⁻¹ g`, `r > 0`, `C ≥ 0`

(`LGT.dominated_resolvent_of_phases`). For a gauge theory `Q_e` is the abelian electric flux of a
link, and `e^{i θ Q_e}` multiplies the link variable by a phase.

*Proof.* `e^{-s κ (Q - c)²}` is the mean of `e^{i t y (Q - c)}`, `t² = 2 s κ`, over a normal
  variable
`y`, and the numbers `e^{-i t y c}` have the modulus one.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

variable {Z X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {J : ℓ²(Z, ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- The multiplication by a function of modulus at most one. -/
def multL2 (m : Z → ℂ) (_ : ∀ x, ‖m x‖ ≤ 1) : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) := diagonalL2 m

theorem multL2_apply {m : Z → ℂ} (hm : ∀ x, ‖m x‖ ≤ 1) (f : ℓ²(Z, ℂ)) (x : Z) :
    multL2 m hm f x = m x * f x := diagonalL2_apply hm f x

/-- A diagonal operator that preserves the functions that are not negative preserves the
domination. -/
theorem Dominated.diagonal {m : Z → ℂ} (hm : ∀ x, ‖m x‖ ≤ 1)
    (h : ∀ f f' : ℓ²(Z, ℂ), f ∈ posCone J → (∀ x, f' x = m x * f x) → f' ∈ posCone J)
    {f g f' g' : ℓ²(Z, ℂ)} (hfg : Dominated J f g) (hf' : ∀ x, f' x = m x * f x)
    (hg' : ∀ x, g' x = m x * g x) : Dominated J f' g' := by
  have h1 := hfg.map_of_posCone (P := (multL2 m hm : ℓ²(Z, ℂ) →ₗ[ℂ] ℓ²(Z, ℂ))) fun x hx ↦
    h x _ hx fun j ↦ multL2_apply hm x j
  have h2 : ∀ {f f' : ℓ²(Z, ℂ)}, (∀ x, f' x = m x * f x) → f' = multL2 m hm f := fun hf ↦
    lp.ext (funext fun x ↦ by rw [hf, multL2_apply])
  rw [h2 hf', h2 hg']
  exact h1

/-- A Gaussian function as a mean of phases. -/
theorem integral_phase_gaussian (t w : ℝ) :
    ∫ y, Complex.exp ((y * (t * w) : ℝ) * Complex.I) ∂gaussianReal 0 1 =
      ((Real.exp (-(t ^ 2 / 2 * w ^ 2)) : ℝ) : ℂ) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) (t := t * w)
  rw [charFun_apply_real] at h1
  have h2 : ∀ y : ℝ, Complex.exp ((y * (t * w) : ℝ) * Complex.I) =
      Complex.exp (((t * w : ℝ) : ℂ) * y * Complex.I) := fun y ↦ by
    congr 2
    push_cast
    ring
  simp only [h2, h1]
  push_cast
  congr 1
  simp
  ring

variable [Countable Z] {E : Type*} [Fintype E] (Q : E → Z → ℝ) {κ : E → ℝ} (hκ : ∀ e, 0 ≤ κ e)
  (c : E → ℝ)

include hκ in
/-- The Gaussian factors with a shift are dominated by those without. -/
theorem dominated_gaussian (hW : ∀ e (θ : ℝ) (f f' : ℓ²(Z, ℂ)), f ∈ posCone J →
      (∀ x, f' x = Complex.exp ((θ * Q e x : ℝ) * Complex.I) * f x) → f' ∈ posCone J)
    {s : ℝ} (hs : 0 ≤ s) (F : Finset E) {f g : ℓ²(Z, ℂ)} (h : Dominated J f g) :
    ∀ f' g' : ℓ²(Z, ℂ),
      (∀ x, f' x = ((Real.exp (-(s * ∑ e ∈ F, κ e * (Q e x - c e) ^ 2)) : ℝ) : ℂ) * f x) →
      (∀ x, g' x = ((Real.exp (-(s * ∑ e ∈ F, κ e * Q e x ^ 2)) : ℝ) : ℂ) * g x) →
        Dominated J f' g' := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f' g' hf' hg'
    have h1 : ∀ {f f' : ℓ²(Z, ℂ)}, (∀ x, f' x = (1 : ℂ) * f x) → f' = f := fun hf ↦
      lp.ext (funext fun x ↦ by rw [hf, one_mul])
    simp only [Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one] at hf' hg'
    rwa [h1 hf', h1 hg']
  | insert e F he ih =>
    intro f' g' hf' hg'
    have hbd : ∀ c : E → ℝ, ∀ x,
        ‖((Real.exp (-(s * ∑ e ∈ F, κ e * (Q e x - c e) ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := fun c x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_nonpos]
      exact mul_nonneg hs (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hκ e) (sq_nonneg _))
    have hbd0 : ∀ x, ‖((Real.exp (-(s * ∑ e ∈ F, κ e * Q e x ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := fun x ↦ by
      simpa using hbd 0 x
    set f₁ := multL2 _ (hbd c) f with hf₁
    set g₁ := multL2 _ hbd0 g with hg₁
    have h1 : Dominated J f₁ g₁ := ih f₁ g₁ (fun x ↦ multL2_apply (hbd c) f x)
      fun x ↦ multL2_apply hbd0 g x
    set t : ℝ := √(2 * s * κ e) with ht
    have ht2 : t ^ 2 / 2 = s * κ e := by
      rw [ht, Real.sq_sqrt (mul_nonneg (by positivity) (hκ e))]
      ring
    have hph : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := fun r ↦
      Complex.norm_exp_ofReal_mul_I r
    set W : ℝ → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) := fun θ ↦
      multL2 (fun x ↦ Complex.exp ((θ * Q e x : ℝ) * Complex.I)) fun x ↦ (hph _).le with hWdef
    have hWa : ∀ θ f x, W θ f x = Complex.exp ((θ * Q e x : ℝ) * Complex.I) * f x := fun θ f x ↦
      multL2_apply _ f x
    have hWd : ∀ θ, Dominated J (W θ f₁) (W θ g₁) := fun θ ↦
      h1.diagonal (fun x ↦ (hph _).le) (hW e θ) (hWa θ f₁) (hWa θ g₁)
    have hmeas : ∀ (w : ℝ), AEStronglyMeasurable
        (fun y : ℝ ↦ Complex.exp ((y * (t * w) : ℝ) * Complex.I)) (gaussianReal 0 1) := fun w ↦
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((y * (t * w) : ℝ) * Complex.I)).aestronglyMeasurable
    refine Dominated.of_integral (P := gaussianReal 0 1) (B := fun _ ↦ 1)
      (m := fun y x ↦ Complex.exp ((y * (t * (Q e x - c e)) : ℝ) * Complex.I))
      (m' := fun y x ↦ Complex.exp ((y * (t * Q e x) : ℝ) * Complex.I)) (f := f₁) (g := g₁)
      (F := fun y ↦ Complex.exp ((-(y * t * c e) : ℝ) * Complex.I) • W (y * t) f₁)
      (F' := fun y ↦ ((1 : ℝ) : ℂ) • W (y * t) g₁)
      (fun x ↦ hmeas _) (fun x ↦ hmeas _) (integrable_const _) (fun y x ↦ (hph _).le)
      (fun y x ↦ (hph _).le) (fun y x ↦ ?_) (fun y x ↦ ?_)
      (fun y ↦ (hWd (y * t)).smul (hph _).le) (fun x ↦ ?_) fun x ↦ ?_
    · change _ * W (y * t) f₁ x = _
      rw [hWa, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · change ((1 : ℝ) : ℂ) * W (y * t) g₁ x = _
      rw [hWa, Complex.ofReal_one, one_mul]
      congr 3
      ring
    · rw [integral_phase_gaussian, ht2, hf', hf₁, multL2_apply, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add, Finset.sum_insert he]
      congr 3
      ring
    · rw [integral_phase_gaussian, ht2, hg', hg₁, multL2_apply, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add, Finset.sum_insert he]
      congr 3
      ring

include hκ in
/-- The semigroups of a diagonal energy with shifted charges are dominated by those without a
shift. -/
theorem dominated_semigroup_of_phases {u₀ : Z → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x)
    (hP : ∀ s : ℝ, 0 < s → ∀ f f' : ℓ²(Z, ℂ), f ∈ posCone J →
      (∀ x, f' x = ((Real.exp (-(s * u₀ x)) : ℝ) : ℂ) * f x) → f' ∈ posCone J)
    (hW : ∀ e (θ : ℝ) (f f' : ℓ²(Z, ℂ)), f ∈ posCone J →
      (∀ x, f' x = Complex.exp ((θ * Q e x : ℝ) * Complex.I) * f x) → f' ∈ posCone J)
    (s : ℝ) (hs : 0 ≤ s) (f g f₂ g₂ : ℓ²(Z, ℂ)) (h : Dominated J f g)
    (hf₂ : ∀ x, f₂ x =
      ((Real.exp (-(s * (u₀ x + ∑ e, κ e * (Q e x - c e) ^ 2))) : ℝ) : ℂ) * f x)
    (hg₂ : ∀ x, g₂ x = ((Real.exp (-(s * (u₀ x + ∑ e, κ e * Q e x ^ 2))) : ℝ) : ℂ) * g x) :
    Dominated J f₂ g₂ := by
  have hbd : ∀ x, ‖((Real.exp (-(s * u₀ x)) : ℝ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hs (hu₀ x)
  have hP' : ∀ f f' : ℓ²(Z, ℂ), f ∈ posCone J →
      (∀ x, f' x = ((Real.exp (-(s * u₀ x)) : ℝ) : ℂ) * f x) → f' ∈ posCone J :=
    fun f f' hf h1 ↦ by
      rcases hs.eq_or_lt with rfl | hs
      · have h2 : f' = f := lp.ext (funext fun x ↦ by rw [h1]; simp)
        rwa [h2]
      · exact hP s hs f f' hf h1
  have h1 := h.diagonal hbd hP' (multL2_apply hbd f) (multL2_apply hbd g)
  refine dominated_gaussian Q hκ c hW hs Finset.univ h1 f₂ g₂ (fun x ↦ ?_) fun x ↦ ?_
  · rw [hf₂, multL2_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  · rw [hg₂, multL2_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring

/-- A resolvent as an integral of the semigroup. -/
theorem integral_exp_abs_eq {w : ℝ} (hw : 0 < w) :
    ∫ s in Set.Ioi (0 : ℝ), ((Real.exp (-(|s| * w)) : ℝ) : ℂ) = ((w⁻¹ : ℝ) : ℂ) := by
  rw [integral_complex_ofReal]
  congr 1
  have h2 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(|s| * w)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-w * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      beta_reduce
      rw [abs_of_pos hs]
      congr 1
      ring
  rw [h2, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

theorem integrable_exp_neg_abs :
    Integrable (fun s : ℝ ↦ Real.exp (-|s|)) (volume.restrict (Set.Ioi 0)) := by
  refine (integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0)
  beta_reduce
  rw [abs_of_pos hs]

theorem norm_exp_abs_mul_le {w : ℝ} (hw : 1 ≤ w) (s : ℝ) :
    ‖((Real.exp (-(|s| * w)) : ℝ) : ℂ)‖ ≤ Real.exp (-|s|) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  exact le_mul_of_one_le_right (abs_nonneg _) hw

/-- **From semigroups to resolvents**: if the domination `|f| ≤ g` implies
`|e^{-s y'} f| ≤ e^{-s y} g` for `s ≥ 0`, with diagonal energies `y, y' ≥ 0`, it implies
`|(1 + r (y' + C))⁻¹ f| ≤ (1 + r (y + C))⁻¹ g`. -/
theorem dominated_resolvent_of_semigroup {y y' : Z → ℝ} (hy : ∀ x, 0 ≤ y x) (hy' : ∀ x, 0 ≤ y' x)
    {f g : ℓ²(Z, ℂ)}
    (h : ∀ s : ℝ, 0 ≤ s → ∀ f₂ g₂ : ℓ²(Z, ℂ),
      (∀ x, f₂ x = ((Real.exp (-(s * y' x)) : ℝ) : ℂ) * f x) →
      (∀ x, g₂ x = ((Real.exp (-(s * y x)) : ℝ) : ℂ) * g x) → Dominated J f₂ g₂)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) {f' g' : ℓ²(Z, ℂ)}
    (hf' : ∀ x, f' x = ((1 + r * (y' x + C))⁻¹ : ℝ) * f x)
    (hg' : ∀ x, g' x = ((1 + r * (y x + C))⁻¹ : ℝ) * g x) : Dominated J f' g' := by
  have hw : ∀ {y : Z → ℝ}, (∀ x, 0 ≤ y x) → ∀ x, 1 ≤ 1 + r * (y x + C) := fun hy x ↦ by
    have := mul_nonneg hr.le (add_nonneg (hy x) hC)
    linarith
  have hmeas : ∀ w : ℝ, AEStronglyMeasurable (fun s : ℝ ↦ ((Real.exp (-(|s| * w)) : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := fun w ↦
    (by fun_prop : Continuous fun s : ℝ ↦
      ((Real.exp (-(|s| * w)) : ℝ) : ℂ)).aestronglyMeasurable
  have hbd : ∀ (s : ℝ) {y : Z → ℝ}, (∀ x, 0 ≤ y x) → ∀ x,
      ‖((Real.exp (-(|s| * r * y x)) : ℝ) : ℂ)‖ ≤ 1 := fun s y hy x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
      neg_nonpos]
    exact mul_nonneg (by positivity) (hy x)
  have hval : ∀ (s : ℝ) {y : Z → ℝ} (hy : ∀ x, 0 ≤ y x) (f : ℓ²(Z, ℂ)) (x : Z),
      (((Real.exp (-(|s| * (1 + r * C))) : ℝ) : ℂ) • multL2 _ (hbd s hy) f) x =
        ((Real.exp (-(|s| * (1 + r * (y x + C)))) : ℝ) : ℂ) * f x := fun s y hy f x ↦ by
    change _ * multL2 _ (hbd s hy) f x = _
    rw [multL2_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  exact Dominated.of_integral (P := volume.restrict (Set.Ioi 0)) (B := fun s ↦ Real.exp (-|s|))
    (fun x ↦ hmeas _) (fun x ↦ hmeas _) integrable_exp_neg_abs
    (fun s x ↦ norm_exp_abs_mul_le (hw hy' x) s) (fun s x ↦ norm_exp_abs_mul_le (hw hy x) s)
    (fun s x ↦ hval s hy' f x) (fun s x ↦ hval s hy g x)
    (fun s ↦ (h (|s| * r) (by positivity) _ _ (multL2_apply (hbd s hy') f)
      (multL2_apply (hbd s hy) g)).smul
        (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]))
    (fun x ↦ by rw [integral_exp_abs_eq (one_pos.trans_le (hw hy' x)), hf'])
    fun x ↦ by rw [integral_exp_abs_eq (one_pos.trans_le (hw hy x)), hg']

include hκ in
/-- **The resolvents of a diagonal energy with shifted charges are dominated by those without a
shift.** -/
theorem dominated_resolvent_of_phases {u₀ : Z → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x)
    (hP : ∀ s : ℝ, 0 < s → ∀ f f' : ℓ²(Z, ℂ), f ∈ posCone J →
      (∀ x, f' x = ((Real.exp (-(s * u₀ x)) : ℝ) : ℂ) * f x) → f' ∈ posCone J)
    (hW : ∀ e (θ : ℝ) (f f' : ℓ²(Z, ℂ)), f ∈ posCone J →
      (∀ x, f' x = Complex.exp ((θ * Q e x : ℝ) * Complex.I) * f x) → f' ∈ posCone J)
    (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) (f g f' g' : ℓ²(Z, ℂ)) (h : Dominated J f g)
    (hf' : ∀ x, f' x = ((1 + r * (u₀ x + ∑ e, κ e * (Q e x - c e) ^ 2 + C))⁻¹ : ℝ) * f x)
    (hg' : ∀ x, g' x = ((1 + r * (u₀ x + ∑ e, κ e * Q e x ^ 2 + C))⁻¹ : ℝ) * g x) :
    Dominated J f' g' :=
  dominated_resolvent_of_semigroup
    (fun x ↦ add_nonneg (hu₀ x) (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hκ e) (sq_nonneg _)))
    (fun x ↦ add_nonneg (hu₀ x) (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hκ e) (sq_nonneg _)))
    (fun s hs f₂ g₂ ↦ dominated_semigroup_of_phases Q hκ c hu₀ hP hW s hs f g f₂ g₂ h) hC hr hf' hg'

end LGT
