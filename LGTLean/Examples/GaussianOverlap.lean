/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Overlaps of shifted complex Gaussians with quadratic factors

For `g > 0` and real `h`, `n` the product of the complex Gaussian `e^{-(g + ih) t² / 2π}` and the
conjugate of its translate by `2πn` is `LGT.GaussianOverlap.kernel`. Its integral over `t` is
`√(π²/g) e^{-π (g + h²/g) n²}`, and with `V = π/(2g)`, `r = h/g` the normalized averages of the
quadratic factors are (`LGT.GaussianOverlap.integral_kernel`)

* `⟨t²⟩ = V + π² n² (1 - ir)²`, `⟨(t - 2πn)²⟩ = V + π² n² (1 + ir)²`,
* `⟨(t - 2πn)² t²⟩ = ⟨(t - 2πn)²⟩ ⟨t²⟩ + 2V² - 4V π² n² (1 + r²)`.

`LGT.GaussianOverlap.integral_prod_kernel` is the case of several independent variables. The
formulas are used for the scalar products of the tangent vectors of the periodic Gaussian states of
arXiv:2006.10038v2 (`LGTLean/Examples/CompactQEDGram.lean`).
-/

open Complex MeasureTheory Finset
open scoped Real

noncomputable section

namespace LGT

namespace GaussianOverlap

/-! ### Moments of a Gaussian with a phase -/

/-- The integrand `u^m e^{-b u² + i c u}`. -/
def momentTerm (b c : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ m * cexp (-b * u ^ 2 + I * c * u)

/-- The moment `∫ u^m e^{-b u² + i c u} du`. -/
def moment (b c : ℝ) (m : ℕ) : ℂ :=
  ∫ u, momentTerm b c m u

theorem integrable_momentTerm {b : ℝ} (hb : 0 < b) (c : ℝ) (m : ℕ) :
    Integrable (momentTerm b c m) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := m) (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)).norm
  refine h.mono' (Continuous.aestronglyMeasurable (by unfold momentTerm; fun_prop)) (.of_forall ?_)
  intro u
  rw [momentTerm, norm_mul, norm_mul, norm_exp, norm_pow, norm_real, Real.rpow_natCast, norm_pow]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  rw [Real.norm_eq_abs, Real.abs_exp]
  congr 1
  rw [show (-b * u ^ 2 + I * c * u : ℂ) = ((-b * u ^ 2 : ℝ) : ℂ) + ((c * u : ℝ) : ℂ) * I by
    push_cast; ring, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The recursion of the moments, by integration by parts. -/
theorem integral_momentTerm_succ {b : ℝ} (hb : 0 < b) (c : ℝ) (m : ℕ) :
    2 * b * moment b c (m + 1) =
      m * moment b c (m - 1) + I * c * moment b c m := by
  have hd : ∀ u : ℝ, HasDerivAt (momentTerm b c m)
      (m * momentTerm b c (m - 1) u + I * c * momentTerm b c m u -
        2 * b * momentTerm b c (m + 1) u) u := fun u ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 u := ofRealCLM.hasDerivAt
    have h2 := (h1.pow m).mul (((h1.pow 2).const_mul (-b : ℂ)).add (h1.const_mul (I * c))).cexp
    refine h2.congr_deriv ?_
    simp only [momentTerm, Pi.add_apply, Pi.pow_apply]
    push_cast
    ring
  have i1 := (integrable_momentTerm hb c (m - 1)).const_mul (m : ℂ)
  have i2 := (integrable_momentTerm hb c m).const_mul (I * c)
  have i3 := (integrable_momentTerm hb c (m + 1)).const_mul (2 * b : ℂ)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd ((i1.add i2).sub i3)
    (integrable_momentTerm hb c m)
  rw [integral_sub (f := fun u ↦ m * momentTerm b c (m - 1) u + I * c * momentTerm b c m u)
    (i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    sub_eq_zero] at h
  exact h.symm

/-- The moments of order one to four, in terms of the mean `μ = i c / 2b` and the variance
`V = 1 / 2b`. -/
theorem integral_momentTerm {b : ℝ} (hb : 0 < b) (c : ℝ) {μ V : ℂ} (hμ : μ = I * c / (2 * b))
    (hV : V = 1 / (2 * b)) :
    moment b c 1 = μ * moment b c 0 ∧
    moment b c 2 = (V + μ ^ 2) * moment b c 0 ∧
    moment b c 3 = (3 * V * μ + μ ^ 3) * moment b c 0 ∧
    moment b c 4 = (3 * V ^ 2 + 6 * V * μ ^ 2 + μ ^ 4) * moment b c 0 := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have h0 := integral_momentTerm_succ hb c 0
  have h1 := integral_momentTerm_succ hb c 1
  have h2 := integral_momentTerm_succ hb c 2
  have h3 := integral_momentTerm_succ hb c 3
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add, one_mul,
    Nat.reduceAdd, Nat.reduceSub] at h0 h1 h2 h3
  have key : ∀ X Y Z : ℂ, 2 * b * X = Y + I * c * Z → X = V * Y + μ * Z := fun X Y Z h ↦ by
    rw [hμ, hV]
    field_simp
    linear_combination h
  have e1 := key _ 0 _ (by rw [h0, zero_add])
  have e2 := key _ _ _ h1
  have e3 := key _ _ _ h2
  have e4 := key _ _ _ h3
  rw [mul_zero, zero_add] at e1
  refine ⟨e1, ?_, ?_, ?_⟩
  · rw [e2, e1]; ring
  · rw [e3, e2, e1]; ring
  · rw [e4, e3, e2, e1]; ring

theorem integral_momentTerm_mul_poly {b : ℝ} (hb : 0 < b) (c : ℝ) (a₀ a₁ a₂ a₃ a₄ : ℂ) :
    ∫ u, momentTerm b c 0 u * (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) =
      a₀ * moment b c 0 + a₁ * moment b c 1 + a₂ * moment b c 2 + a₃ * moment b c 3 +
        a₄ * moment b c 4 := by
  have h : ∀ u : ℝ, momentTerm b c 0 u * (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) =
      a₀ * momentTerm b c 0 u + a₁ * momentTerm b c 1 u + a₂ * momentTerm b c 2 u +
        a₃ * momentTerm b c 3 u + a₄ * momentTerm b c 4 u := fun u ↦ by
    simp only [momentTerm]; ring
  have i := fun (a : ℂ) (m : ℕ) ↦ (integrable_momentTerm hb c m).const_mul a
  simp only [h]
  have j1 := (i a₀ 0).add (i a₁ 1)
  have j2 := j1.add (i a₂ 2)
  have j3 := j2.add (i a₃ 3)
  refine (integral_add j3 (i a₄ 4)).trans (Eq.trans (congrArg (· + _) ((integral_add j2
    (i a₃ 3)).trans (congrArg (· + _) ((integral_add j1 (i a₂ 2)).trans
      (congrArg (· + _) (integral_add (i a₀ 0) (i a₁ 1))))))) ?_)
  simp only [integral_const_mul, moment]

/-! ### The overlap of one mode -/

/-- The product `conj φ(t - 2πn) φ(t)` for `φ(t) = e^{-(g + ih) t² / 2π}`. -/
def kernel (g h : ℝ) (n : ℝ) (t : ℝ) : ℂ :=
  cexp (-((g - I * h) / (2 * π)) * (t - 2 * π * n) ^ 2 - (g + I * h) / (2 * π) * t ^ 2)

/-- The value of the overlap without a factor. -/
def overlap (g h : ℝ) (n : ℝ) : ℝ :=
  √(π ^ 2 / g) * Real.exp (-π * (g + h ^ 2 / g) * n ^ 2)

theorem kernel_shift (g h n u : ℝ) :
    kernel g h n (u + π * n) =
      cexp (-π * g * n ^ 2) * cexp (-(g / π : ℝ) * u ^ 2 + I * (-2 * h * n : ℝ) * u) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [kernel, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **The overlap of one mode with quadratic factors**, for `r = h / g` and `V = π / 2g`. -/
theorem integral_kernel {g : ℝ} (hg : 0 < g) (h n : ℝ) :
    ∫ t, kernel g h n t = overlap g h n ∧
    ∫ t, kernel g h n t * (t : ℂ) ^ 2 =
      (π / (2 * g) + π ^ 2 * n ^ 2 * (1 - I * (h / g)) ^ 2) * overlap g h n ∧
    ∫ t, kernel g h n t * ((t : ℂ) - 2 * π * n) ^ 2 =
      (π / (2 * g) + π ^ 2 * n ^ 2 * (1 + I * (h / g)) ^ 2) * overlap g h n ∧
    ∫ t, kernel g h n t * (((t : ℂ) - 2 * π * n) ^ 2 * (t : ℂ) ^ 2) =
      ((π / (2 * g) + π ^ 2 * n ^ 2 * (1 + I * (h / g)) ^ 2) *
        (π / (2 * g) + π ^ 2 * n ^ 2 * (1 - I * (h / g)) ^ 2) +
        (2 * (π / (2 * g)) ^ 2 - 4 * (π / (2 * g)) * π ^ 2 * n ^ 2 * (1 + (h / g) ^ 2))) *
          overlap g h n := by
  have hπ := Real.pi_pos
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have hg' : (g : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg.ne'
  have hb : 0 < g / π := div_pos hg hπ
  set c := -2 * h * n with hc
  obtain ⟨m1, m2, m3, m4⟩ := integral_momentTerm hb c rfl rfl
  have hi := integrable_momentTerm hb c
  have hM : cexp (-π * g * n ^ 2) * moment (g / π) c 0 = overlap g h n := by
    have h0 : ∀ u, momentTerm (g / π) c 0 u = cexp (-(g / π : ℝ) * u ^ 2 + I * c * u + 0) :=
      fun u ↦ by rw [momentTerm, pow_zero, one_mul, add_zero]
    have hs : ((√(π ^ 2 / g) : ℝ) : ℂ) = (π ^ 2 / g : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
      push_cast
      rfl
    simp only [moment, h0]
    rw [integral_cexp_quadratic (by rw [neg_re, ofReal_re]; exact neg_neg_of_pos hb), overlap,
      ofReal_mul (√_), hs, ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    · push_cast
      field_simp
    · rw [hc]
      push_cast
      field_simp
      linear_combination (4 * π * h ^ 2 * n ^ 2 : ℂ) * I_sq
  have hμ : I * c / (2 * (g / π : ℝ)) = -(I * (h / g) * (π * n)) := by
    rw [hc]; push_cast; field_simp
  have hV : 1 / (2 * ((g / π : ℝ) : ℂ)) = π / (2 * g) := by push_cast; field_simp
  rw [hμ, hV] at m2 m3 m4
  rw [hμ] at m1
  set E := cexp (-π * g * n ^ 2)
  have hk : ∀ u : ℝ, kernel g h n (u + π * n) = E * momentTerm (g / π) c 0 u := fun u ↦ by
    rw [kernel_shift, momentTerm, pow_zero, one_mul]
  -- the integrals of the kernel with a polynomial factor
  have hp : ∀ (f : ℝ → ℂ) (a₀ a₁ a₂ a₃ a₄ : ℂ),
      (∀ u : ℝ, f (u + π * n) = a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) →
      ∫ t, kernel g h n t * f t = E * (a₀ * moment (g / π) c 0 + a₁ * moment (g / π) c 1 +
        a₂ * moment (g / π) c 2 + a₃ * moment (g / π) c 3 + a₄ * moment (g / π) c 4) :=
    fun f a₀ a₁ a₂ a₃ a₄ hf ↦ by
      rw [← integral_add_right_eq_self _ (π * n), ← integral_momentTerm_mul_poly hb,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [hk, hf]
      ring
  have hI := I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← integral_add_right_eq_self _ (π * n)]
    simp only [hk]
    rw [integral_const_mul, ← hM, moment]
  · rw [hp _ (π ^ 2 * n ^ 2) (2 * π * n) 1 0 0 fun u ↦ by push_cast; ring, ← hM, m1, m2]
    ring
  · rw [hp (fun t ↦ ((t : ℂ) - 2 * π * n) ^ 2) (π ^ 2 * n ^ 2) (-2 * π * n) 1 0 0
      fun u ↦ by push_cast; ring, ← hM, m1, m2]
    ring
  · rw [hp (fun t ↦ ((t : ℂ) - 2 * π * n) ^ 2 * (t : ℂ) ^ 2) (π ^ 4 * n ^ 4) 0
      (-2 * π ^ 2 * n ^ 2) 0 1 fun u ↦ by push_cast; ring, ← hM, m2, m4]
    linear_combination (4 * (π / (2 * g)) * π ^ 2 * n ^ 2 * (h / g) ^ 2 * E *
      moment (g / π) c 0 : ℂ) * hI

/-- The kernel with polynomial factors is integrable. -/
theorem integrable_kernel_mul {g : ℝ} (hg : 0 < g) (h n : ℝ) (a b : ℕ) :
    Integrable fun t : ℝ ↦ kernel g h n t * (((t : ℂ) - 2 * π * n) ^ a * (t : ℂ) ^ b) := by
  have hb : 0 < g / π := div_pos hg Real.pi_pos
  have h1 : ∀ m : ℕ, Integrable fun t : ℝ ↦ (t : ℂ) ^ m * kernel g h n t := fun m ↦ by
    have h2 : ∀ t : ℝ, (t : ℂ) ^ m * kernel g h n t = ∑ i ∈ range (m + 1),
        cexp (-π * g * n ^ 2) * ((π * n : ℂ) ^ (m - i) * m.choose i) *
          momentTerm (g / π) (-2 * h * n) i (t - π * n) := fun t ↦ by
      have h3 := kernel_shift g h n (t - π * n)
      rw [sub_add_cancel] at h3
      rw [h3, show (t : ℂ) = ((t - π * n : ℝ) : ℂ) + π * n by push_cast; ring, add_pow, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [momentTerm]
      push_cast
      ring_nf
    simp only [h2]
    exact integrable_finsetSum _ fun i _ ↦
      ((integrable_momentTerm hb _ i).comp_sub_right (π * n)).const_mul _
  have h4 : ∀ t : ℝ, kernel g h n t * (((t : ℂ) - 2 * π * n) ^ a * (t : ℂ) ^ b) =
      ∑ i ∈ range (a + 1), ((-(2 * π * n) : ℂ) ^ (a - i) * a.choose i) *
        ((t : ℂ) ^ (i + b) * kernel g h n t) := fun t ↦ by
    rw [sub_eq_add_neg, add_pow, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  simp only [h4]
  exact integrable_finsetSum _ fun i _ ↦ (h1 _).const_mul _

/-! ### The overlap of several modes -/

section Product

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The expectation of the square of the ket variable, `V + π² n² (1 - i r)²`. -/
def ketSq (g h n : ℝ) : ℂ :=
  π / (2 * g) + π ^ 2 * n ^ 2 * (1 - I * (h / g)) ^ 2

/-- The expectation of the square of the bra variable, `V + π² n² (1 + i r)²`. -/
def braSq (g h n : ℝ) : ℂ :=
  π / (2 * g) + π ^ 2 * n ^ 2 * (1 + I * (h / g)) ^ 2

/-- The correlation of the two squares in one mode, `2V² - 4V π² n² (1 + r²)`. -/
def corr (g h n : ℝ) : ℂ :=
  2 * (π / (2 * g)) ^ 2 - 4 * (π / (2 * g)) * π ^ 2 * n ^ 2 * (1 + (h / g) ^ 2)

/-- The exponents of the factor at the mode `l`. -/
private def expo (s : Finset J) (l : J) : ℕ :=
  if l ∈ s then 2 else 0

private theorem prod_expo (s : Finset J) (f : J → ℂ) : ∏ l, f l ^ expo s l = ∏ l ∈ s, f l ^ 2 := by
  rw [← prod_subset (subset_univ s) fun l _ hl ↦ by simp [expo, hl]]
  exact prod_congr rfl fun l hl ↦ by simp [expo, hl]

omit [DecidableEq J] in
theorem integrable_prod_kernel {g : J → ℝ} (hg : ∀ l, 0 < g l) (h n : J → ℝ) (s s' : Finset J) :
    Integrable fun t : J → ℝ ↦ (∏ l, kernel (g l) (h l) (n l) (t l)) *
      ((∏ l ∈ s, ((t l : ℂ) - 2 * π * n l) ^ 2) * ∏ l ∈ s', (t l : ℂ) ^ 2) := by
  classical
  have h1 := Integrable.fintype_prod fun l ↦
    integrable_kernel_mul (hg l) (h l) (n l) (expo s l) (expo s' l)
  refine h1.congr (.of_forall fun t ↦ ?_)
  simp only [prod_mul_distrib]
  rw [prod_expo s fun l ↦ (t l : ℂ) - 2 * π * n l, prod_expo s' fun l ↦ (t l : ℂ)]

theorem integral_prod_kernel_aux {g : J → ℝ} (h n : J → ℝ) (s s' : Finset J) :
    ∫ t : J → ℝ, (∏ l, kernel (g l) (h l) (n l) (t l)) *
      ((∏ l ∈ s, ((t l : ℂ) - 2 * π * n l) ^ 2) * ∏ l ∈ s', (t l : ℂ) ^ 2) =
      ∏ l, ∫ t : ℝ, kernel (g l) (h l) (n l) t *
        (((t : ℂ) - 2 * π * n l) ^ expo s l * (t : ℂ) ^ expo s' l) := by
  rw [← integral_fintype_prod_eq_prod (μ := fun _ : J ↦ volume) (fun (l : J) (t : ℝ) ↦
    kernel (g l) (h l) (n l) t *
      (((t : ℂ) - 2 * π * n l) ^ expo s l * (t : ℂ) ^ expo s' l)), ← volume_pi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [prod_mul_distrib]
  rw [prod_expo s fun l ↦ (t l : ℂ) - 2 * π * n l, prod_expo s' fun l ↦ (t l : ℂ)]

/-- **The overlap of several modes with quadratic factors**: a factor for the bra at the mode `i`
and one for the ket at the mode `j`. -/
theorem integral_prod_kernel {g : J → ℝ} (hg : ∀ l, 0 < g l) (h n : J → ℝ) :
    ∫ t : J → ℝ, ∏ l, kernel (g l) (h l) (n l) (t l) = ∏ l, (overlap (g l) (h l) (n l) : ℂ) ∧
    (∀ j, ∫ t : J → ℝ, (∏ l, kernel (g l) (h l) (n l) (t l)) * (t j : ℂ) ^ 2 =
      ketSq (g j) (h j) (n j) * ∏ l, (overlap (g l) (h l) (n l) : ℂ)) ∧
    (∀ i, ∫ t : J → ℝ, (∏ l, kernel (g l) (h l) (n l) (t l)) * ((t i : ℂ) - 2 * π * n i) ^ 2 =
      braSq (g i) (h i) (n i) * ∏ l, (overlap (g l) (h l) (n l) : ℂ)) ∧
    ∀ i j, ∫ t : J → ℝ, (∏ l, kernel (g l) (h l) (n l) (t l)) *
        (((t i : ℂ) - 2 * π * n i) ^ 2 * (t j : ℂ) ^ 2) =
      (braSq (g i) (h i) (n i) * ketSq (g j) (h j) (n j) +
        if i = j then corr (g i) (h i) (n i) else 0) *
        ∏ l, (overlap (g l) (h l) (n l) : ℂ) := by
  have key : ∀ s s' : Finset J, ∫ t : J → ℝ, (∏ l, kernel (g l) (h l) (n l) (t l)) *
      ((∏ l ∈ s, ((t l : ℂ) - 2 * π * n l) ^ 2) * ∏ l ∈ s', (t l : ℂ) ^ 2) =
      (∏ l, if l ∈ s then if l ∈ s' then
          braSq (g l) (h l) (n l) * ketSq (g l) (h l) (n l) + corr (g l) (h l) (n l)
        else braSq (g l) (h l) (n l) else if l ∈ s' then ketSq (g l) (h l) (n l) else 1) *
      ∏ l, (overlap (g l) (h l) (n l) : ℂ) := fun s s' ↦ by
    rw [integral_prod_kernel_aux, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := integral_kernel (hg l) (h l) (n l)
    by_cases hs : l ∈ s <;> by_cases hs' : l ∈ s' <;>
      simp only [expo, hs, hs', ite_true, ite_false, pow_zero, one_mul, mul_one]
    · exact h4
    · exact h3
    · exact h2
    · exact h1
  refine ⟨by simpa using key ∅ ∅, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have := key ∅ {j}
    simpa using this
  · have := key {i} ∅
    simpa using this
  · have h1 := key {i} {j}
    simp only [prod_singleton, mem_singleton] at h1
    rw [h1]
    congr 1
    by_cases hij : i = j
    · subst hij
      rw [prod_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp
    · rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _
        (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩), prod_eq_one]
      · simp [hij, Ne.symm hij]
      · intro l hl
        have hl1 := (mem_erase.mp hl).1
        have hl2 := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [hl1, hl2]

end Product

end GaussianOverlap

end LGT
