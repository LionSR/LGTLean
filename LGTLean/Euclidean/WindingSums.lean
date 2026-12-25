/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The quark number density of one-dimensional QCD as a finite sum over windings

arXiv:1307.1416, Appendix `app:nP`, considers `SU(3)` lattice QCD in `0 + 1` dimensions with `N_f`
flavors, where a configuration is a Polyakov loop `P`. With the eigenvalues `e_1, e_2, e_3` of `P`,
`p_j = e^μ e_j` and `det D = ∏_j (2 cosh μ_c + p_j + 1 / p_j)`, the quark number density is
`n = (1 / N_f) ∂_μ log Z`, `Z = ∫ dP det D^{N_f}`. The source expands it into geometric series for
`μ < - μ_c`, `- μ_c < μ < μ_c` and `μ > μ_c`, which end at the winding number `ω = 2 N_f + 3`
(equation `finsums`):

* `n = - 3 - 2 ∑_ω (-1)^ω cosh (ω μ_c) e^{ω μ} ⟨tr P^ω⟩`,
* `n = ∑_ω (-1)^ω e^{- ω μ_c} (e^{- ω μ} ⟨tr P^{†ω}⟩ - e^{ω μ} ⟨tr P^ω⟩)`,
* `n = 3 + 2 ∑_ω (-1)^ω cosh (ω μ_c) e^{- ω μ} ⟨tr P^{†ω}⟩`,

and conjectures that the three finite sums agree for all `μ`, after a check for `N_f = 1, 2`. This
is proved here for all `N_f ≥ 1` (`quarkDensity_eq_sumLow`, `quarkDensity_eq_sumMiddle`,
`quarkDensity_eq_sumHigh`): each sum is the density for all `μ` and `μ_c`.

*Proof.* The product of `2 cosh μ_c + p + 1 / p` with a sum truncated at `K` telescopes to `p - 1 /
p` and terms with `p^{±K}` and `p^{±(K+1)}` (`mul_highSum`, `mul_midSum`). In the integrand such a
term is multiplied by a Laurent polynomial in the `e_j`. Give `e_j` the weight `2` and the other
two eigenvalues the weight `-1`. For `K ≥ 2 N_f + 3` all monomials then have a weight of the same
strict sign, so none is constant on the torus, and the integral vanishes. No series and no analytic
continuation is needed.

The average over `SU(3)` is taken in the eigenvalue representation of the source (Appendix
`app:eigrep`), with the Jacobian `J`. The Weyl integration formula behind it is not proved here.
-/

open MeasureTheory Finset

namespace LGT.Euclidean.WindingSums

/-! ### Definitions -/

/-- The eigenvalues `e^{iθ₁}, e^{iθ₂}, e^{-iθ₁-iθ₂}` of the Polyakov loop. -/
noncomputable def eig (j : Fin 3) (θ : ℝ × ℝ) : ℂ :=
  Complex.exp (![(θ.1 : ℂ), θ.2, -θ.1 - θ.2] j * Complex.I)

/-- The Jacobian of the eigenvalue representation, arXiv:1307.1416, equation `eq:J`. -/
noncomputable def jacobian (θ : ℝ × ℝ) : ℝ :=
  1 / (24 * Real.pi ^ 2) *
    ‖(eig 0 θ - eig 1 θ) * (eig 0 θ - eig 2 θ) * (eig 1 θ - eig 2 θ)‖ ^ 2

/-- The torus `[0, 2π]²`. -/
noncomputable def torus : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)

/-- The average of a class function over `SU(3)`. -/
noncomputable def haarAverage (f : ℝ × ℝ → ℂ) : ℂ := ∫ θ in torus, (jacobian θ : ℂ) * f θ

/-- The factor `2 cosh μ_c + p + 1 / p` of an eigenvalue, `p = e^μ e_j`. -/
noncomputable def factor (μc μ : ℝ) (j : Fin 3) (θ : ℝ × ℝ) : ℂ :=
  2 * Real.cosh μc + Real.exp μ * eig j θ + (Real.exp μ * eig j θ)⁻¹

/-- The Dirac determinant of one flavor. -/
noncomputable def diracDet (μc μ : ℝ) (θ : ℝ × ℝ) : ℂ := ∏ j, factor μc μ j θ

/-- The partition function with `Nf` flavors. -/
noncomputable def partitionFunction (Nf : ℕ) (μc μ : ℝ) : ℂ :=
  haarAverage fun θ ↦ diracDet μc μ θ ^ Nf

/-- The expectation value `⟨tr P^ω⟩`; `⟨tr P^{†ω}⟩` is the one for `-ω`. -/
noncomputable def loopAverage (Nf : ℕ) (μc μ : ℝ) (ω : ℤ) : ℂ :=
  haarAverage (fun θ ↦ diracDet μc μ θ ^ Nf * ∑ j, eig j θ ^ ω) / partitionFunction Nf μc μ

/-- The quark number density `(1 / N_f) ∂_μ log Z`. -/
noncomputable def quarkDensity (Nf : ℕ) (μc μ : ℝ) : ℂ :=
  1 / Nf * (deriv (partitionFunction Nf μc) μ / partitionFunction Nf μc μ)

/-- The finite sum derived for `μ < - μ_c`, arXiv:1307.1416, equation `finsums`. -/
noncomputable def sumLow (Nf : ℕ) (μc μ : ℝ) : ℂ :=
  -3 - 2 * ∑ ω ∈ Icc 1 (2 * Nf + 3), (-1) ^ ω * Real.cosh (ω * μc) * Real.exp (ω * μ) *
    loopAverage Nf μc μ ω

/-- The finite sum derived for `- μ_c < μ < μ_c`, arXiv:1307.1416, equation `finsums`. -/
noncomputable def sumMiddle (Nf : ℕ) (μc μ : ℝ) : ℂ :=
  ∑ ω ∈ Icc 1 (2 * Nf + 3), (-1) ^ ω * Real.exp (-(ω * μc)) *
    (Real.exp (-(ω * μ)) * loopAverage Nf μc μ (-ω) - Real.exp (ω * μ) * loopAverage Nf μc μ ω)

/-- The finite sum derived for `μ > μ_c`, arXiv:1307.1416, equation `finsums`. -/
noncomputable def sumHigh (Nf : ℕ) (μc μ : ℝ) : ℂ :=
  3 + 2 * ∑ ω ∈ Icc 1 (2 * Nf + 3), (-1) ^ ω * Real.cosh (ω * μc) * Real.exp (-(ω * μ)) *
    loopAverage Nf μc μ (-ω)

/-! ### Telescoping sums -/

theorem mul_highSum {a p : ℂ} (ha : a ≠ 0) (hp : p ≠ 0) (K : ℕ) :
    (a + a⁻¹ + p + p⁻¹) *
        (1 + ∑ ω ∈ Icc 1 K, (-1) ^ ω * (a ^ ω + (a ^ ω)⁻¹) * (p ^ ω)⁻¹) =
      p - p⁻¹ + (-1) ^ K * ((a ^ (K + 1) + (a ^ (K + 1))⁻¹) * (p ^ K)⁻¹ +
        (a ^ K + (a ^ K)⁻¹) * (p ^ (K + 1))⁻¹) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, mul_add, ih]
    have h1 := pow_ne_zero K ha
    have h2 := pow_ne_zero K hp
    simp only [pow_succ]
    field_simp
    ring

theorem mul_midSum {a p : ℂ} (ha : a ≠ 0) (hp : p ≠ 0) (K : ℕ) :
    (a + a⁻¹ + p + p⁻¹) * ∑ ω ∈ Icc 1 K, (-1) ^ ω * (a ^ ω)⁻¹ * ((p ^ ω)⁻¹ - p ^ ω) =
      p - p⁻¹ + (-1) ^ K * ((a ^ (K + 1))⁻¹ * (p ^ K)⁻¹ + (a ^ K)⁻¹ * (p ^ (K + 1))⁻¹) -
        (-1) ^ K * ((a ^ (K + 1))⁻¹ * p ^ K + (a ^ K)⁻¹ * p ^ (K + 1)) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    have h1 := pow_ne_zero K ha
    have h2 := pow_ne_zero K hp
    simp only [pow_succ]
    field_simp
    ring

/-! ### Laurent polynomials on the torus -/

/-- The monomial `e_1^{x_1} e_2^{x_2} e_3^{x_3}`. -/
noncomputable def mono (x : Fin 3 → ℤ) (θ : ℝ × ℝ) : ℂ := ∏ j, eig j θ ^ x j

/-- The weight of a monomial: `2` for the eigenvalue `j` and `-1` for the others. -/
def weight (j : Fin 3) (x : Fin 3 → ℤ) : ℤ := 3 * x j - ∑ i, x i

/-- The Laurent polynomials with monomials of `s`-times weight at most `n`, for a sign `s`. -/
noncomputable def bounded (s : ℤ) (j : Fin 3) (n : ℤ) : Submodule ℂ (ℝ × ℝ → ℂ) :=
  Submodule.span ℂ (mono '' {x | s * weight j x ≤ n})

theorem eig_ne_zero (j : Fin 3) (θ : ℝ × ℝ) : eig j θ ≠ 0 := Complex.exp_ne_zero _

theorem mono_mem {s : ℤ} {j : Fin 3} {n : ℤ} {x : Fin 3 → ℤ} (h : s * weight j x ≤ n) :
    mono x ∈ bounded s j n := Submodule.subset_span ⟨x, h, rfl⟩

theorem bounded_mono {s : ℤ} {j : Fin 3} {n n' : ℤ} (h : n ≤ n') : bounded s j n ≤ bounded s j n' :=
  Submodule.span_mono (Set.image_mono fun _ hx ↦ le_trans hx h)

theorem mul_mem_bounded {s : ℤ} {j : Fin 3} {n n' : ℤ} {f g : ℝ × ℝ → ℂ} (hf : f ∈ bounded s j n)
    (hg : g ∈ bounded s j n') : f * g ∈ bounded s j (n + n') := by
  have h := Submodule.mul_mem_mul hf hg
  rw [bounded, bounded, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨x + y, ?_, ?_⟩
  · have : weight j (x + y) = weight j x + weight j y := by
      simp only [weight, Pi.add_apply, sum_add_distrib]; ring
    rw [Set.mem_ofPred_eq, this, mul_add]
    exact add_le_add hx hy
  · funext θ
    simp only [mono, Pi.mul_apply, Pi.add_apply, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ zpow_add₀ (eig_ne_zero i θ) _ _

theorem const_mem_bounded (s : ℤ) (j : Fin 3) {n : ℤ} (hn : 0 ≤ n) (c : ℂ) :
    (fun _ ↦ c) ∈ bounded s j n := by
  have h : (fun _ : ℝ × ℝ ↦ c) = c • mono 0 := by funext θ; simp [mono]
  rw [h]
  exact Submodule.smul_mem _ _ (mono_mem (by simpa [weight] using hn))

theorem pow_mem_bounded {s : ℤ} {j : Fin 3} {n : ℤ} {f : ℝ × ℝ → ℂ} (hf : f ∈ bounded s j n)
    (k : ℕ) : f ^ k ∈ bounded s j (k * n) := by
  induction k with
  | zero => exact const_mem_bounded s j (by simp) 1
  | succ k ih =>
    rw [pow_succ]
    rw [show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
    exact mul_mem_bounded ih hf

theorem zpow_eig_mem (s : ℤ) (j i : Fin 3) (m : ℤ) :
    (fun θ ↦ eig i θ ^ m) ∈ bounded s j (s * m * if i = j then 2 else -1) := by
  have h : (fun θ ↦ eig i θ ^ m) = mono (Pi.single i m) := by
    funext θ
    rw [mono, prod_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp), Pi.single_eq_same]
  rw [h]
  refine mono_mem (le_of_eq ?_)
  have h1 : ∑ k, (Pi.single i m : Fin 3 → ℤ) k = m := by simp
  rw [weight, h1]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, ite_eq_left rfl]; ring
  · rw [Pi.single_eq_of_ne (Ne.symm hij), ite_eq_right hij]; ring

theorem continuous_eig (j : Fin 3) : Continuous (eig j) := by
  unfold eig
  fin_cases j <;> simp <;> fun_prop

theorem continuous_mono (x : Fin 3 → ℤ) : Continuous (mono x) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_eig j).zpow₀ _ fun θ ↦ .inl (eig_ne_zero j θ)

theorem isCompact_torus : IsCompact torus := isCompact_Icc.prod isCompact_Icc

theorem integral_exp_int {m : ℤ} (hm : m ≠ 0) :
    ∫ t in Set.Icc 0 (2 * Real.pi), Complex.exp (m * t * Complex.I) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  have hc : (m * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have h := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
  have h1 (t : ℝ) : Complex.exp (m * t * Complex.I) = Complex.exp (m * Complex.I * t) := by
    congr 1; ring
  simp only [h1, h]
  have h2 : Complex.exp (m * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  rw [h2]
  simp

/-- A monomial that is not constant on the torus has integral zero. -/
theorem integral_mono {x : Fin 3 → ℤ} (hx : ¬ (x 0 = x 2 ∧ x 1 = x 2)) :
    ∫ θ in torus, mono x θ = 0 := by
  have h (θ : ℝ × ℝ) : mono x θ = Complex.exp ((x 0 - x 2 : ℤ) * θ.1 * Complex.I) *
      Complex.exp ((x 1 - x 2 : ℤ) * θ.2 * Complex.I) := by
    rw [mono, Fin.prod_univ_three, eig, eig, eig, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp
    ring
  simp only [h]
  rw [torus, Measure.volume_eq_prod, setIntegral_prod_mul
    (fun t : ℝ ↦ Complex.exp ((x 0 - x 2 : ℤ) * t * Complex.I))
    fun t : ℝ ↦ Complex.exp ((x 1 - x 2 : ℤ) * t * Complex.I)]
  by_cases h0 : x 0 = x 2
  · rw [integral_exp_int (m := x 1 - x 2) fun h1 ↦ hx ⟨h0, by omega⟩, mul_zero]
  · rw [integral_exp_int (m := x 0 - x 2) (by omega), zero_mul]

theorem continuous_of_mem {s : ℤ} {j : Fin 3} {n : ℤ} {f : ℝ × ℝ → ℂ} (hf : f ∈ bounded s j n) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨x, _, rfl⟩ := hf; exact continuous_mono x
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- **Weight count.** A Laurent polynomial whose monomials all have a negative weight has integral
zero. -/
theorem integral_eq_zero {s : ℤ} {j : Fin 3} {n : ℤ} (hn : n < 0) {f : ℝ × ℝ → ℂ}
    (hf : f ∈ bounded s j n) : ∫ θ in torus, f θ = 0 := by
  have hint {g : ℝ × ℝ → ℂ} (hg : g ∈ bounded s j n) : IntegrableOn g torus :=
    (continuous_of_mem hg).continuousOn.integrableOn_compact isCompact_torus
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    refine integral_mono fun h ↦ ?_
    have h0 : weight j x = 0 := by
      rw [weight, Fin.sum_univ_three, h.1, h.2]
      have h2 : x j = x 2 := by fin_cases j <;> simp [h.1, h.2]
      rw [h2]; ring
    rw [Set.mem_ofPred_eq, h0, mul_zero] at hx
    omega
  | zero => simp
  | add f g hf hg h1 h2 =>
    simp only [Pi.add_apply]
    rw [integral_add (hint hf) (hint hg), h1, h2, add_zero]
  | smul c f _ h =>
    simp only [Pi.smul_apply]
    rw [integral_smul, h, smul_zero]

/-! ### The weights of the integrand -/

theorem add_mem_bounded {s : ℤ} {j : Fin 3} {n : ℤ} {f g : ℝ × ℝ → ℂ} (hf : f ∈ bounded s j n)
    (hg : g ∈ bounded s j n) : (fun θ ↦ f θ + g θ) ∈ bounded s j n := Submodule.add_mem _ hf hg

theorem const_mul_mem_bounded {s : ℤ} {j : Fin 3} {n : ℤ} {f : ℝ × ℝ → ℂ} (c : ℂ)
    (hf : f ∈ bounded s j n) : (fun θ ↦ c * f θ) ∈ bounded s j n := Submodule.smul_mem _ c hf

theorem factor_mem (s : ℤ) (hs : s = 1 ∨ s = -1) (μc μ : ℝ) (j i : Fin 3) :
    factor μc μ i ∈ bounded s j (if i = j then 2 else 1) := by
  have h1 := zpow_eig_mem s j i 1
  have h2 := zpow_eig_mem s j i (-1)
  have h (θ : ℝ × ℝ) : factor μc μ i θ = 2 * Real.cosh μc + Real.exp μ * eig i θ ^ (1 : ℤ) +
      (Real.exp μ : ℂ)⁻¹ * eig i θ ^ (-1 : ℤ) := by
    rw [factor, zpow_one, zpow_neg_one, mul_inv]
  rw [show factor μc μ i = _ from funext h]
  refine add_mem_bounded (add_mem_bounded (const_mem_bounded s j (by split_ifs <;> norm_num) _)
    (const_mul_mem_bounded _ (bounded_mono ?_ h1))) (const_mul_mem_bounded _ (bounded_mono ?_ h2))
  all_goals rcases hs with rfl | rfl <;> split_ifs <;> norm_num

/-- `|e_a - e_b|²` as a Laurent polynomial. -/
theorem diff_mem (s : ℤ) (hs : s = 1 ∨ s = -1) (j a b : Fin 3) :
    (fun θ ↦ (eig a θ - eig b θ) * ((eig a θ)⁻¹ - (eig b θ)⁻¹)) ∈
      bounded s j (if a = j ∨ b = j then 3 else 0) := by
  have h (θ : ℝ × ℝ) : (eig a θ - eig b θ) * ((eig a θ)⁻¹ - (eig b θ)⁻¹) =
      2 + (-1) * (eig a θ ^ (1 : ℤ) * eig b θ ^ (-1 : ℤ)) +
        (-1) * (eig a θ ^ (-1 : ℤ) * eig b θ ^ (1 : ℤ)) := by
    have ha := eig_ne_zero a θ
    have hb := eig_ne_zero b θ
    rw [zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  simp only [h]
  have h1 := mul_mem_bounded (zpow_eig_mem s j a 1) (zpow_eig_mem s j b (-1))
  have h2 := mul_mem_bounded (zpow_eig_mem s j a (-1)) (zpow_eig_mem s j b 1)
  refine add_mem_bounded (add_mem_bounded (const_mem_bounded s j (by split_ifs <;> norm_num) _)
    (const_mul_mem_bounded _ (bounded_mono ?_ h1))) (const_mul_mem_bounded _ (bounded_mono ?_ h2))
  all_goals
    by_cases ha : a = j <;> by_cases hb : b = j <;> rcases hs with rfl | rfl <;> simp [ha, hb]

theorem star_eig (j : Fin 3) (θ : ℝ × ℝ) : (starRingEnd ℂ) (eig j θ) = (eig j θ)⁻¹ := by
  rw [eig, ← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_I]
  congr 1
  fin_cases j <;> simp

theorem jacobian_eq (θ : ℝ × ℝ) : (jacobian θ : ℂ) = (1 / (24 * Real.pi ^ 2) : ℝ) *
    (((eig 0 θ - eig 1 θ) * ((eig 0 θ)⁻¹ - (eig 1 θ)⁻¹)) *
      ((eig 0 θ - eig 2 θ) * ((eig 0 θ)⁻¹ - (eig 2 θ)⁻¹)) *
      ((eig 1 θ - eig 2 θ) * ((eig 1 θ)⁻¹ - (eig 2 θ)⁻¹))) := by
  rw [jacobian, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_mul, map_sub, star_eig]
  ring

theorem jacobian_mem (s : ℤ) (hs : s = 1 ∨ s = -1) (j : Fin 3) :
    (fun θ ↦ (jacobian θ : ℂ)) ∈ bounded s j 6 := by
  simp only [jacobian_eq]
  have h := mul_mem_bounded (mul_mem_bounded (diff_mem s hs j 0 1) (diff_mem s hs j 0 2))
    (diff_mem s hs j 1 2)
  refine const_mul_mem_bounded _ (bounded_mono ?_ h)
  fin_cases j <;> simp

/-- The Dirac determinant of `N + 1` flavors without one factor of the eigenvalue `j`. -/
noncomputable def cofactor (N : ℕ) (μc μ : ℝ) (j : Fin 3) (θ : ℝ × ℝ) : ℂ :=
  factor μc μ j θ ^ N * ∏ i ∈ univ.erase j, factor μc μ i θ ^ (N + 1)

theorem factor_mul_cofactor (N : ℕ) (μc μ : ℝ) (j : Fin 3) (θ : ℝ × ℝ) :
    factor μc μ j θ * cofactor N μc μ j θ = diracDet μc μ θ ^ (N + 1) := by
  rw [cofactor, diracDet, ← prod_pow, ← mul_prod_erase univ _ (mem_univ j), pow_succ]
  ring

theorem exists_erase_eq_pair : ∀ j : Fin 3, ∃ a b : Fin 3, a ≠ j ∧ b ≠ j ∧ a ≠ b ∧
    (univ.erase j : Finset (Fin 3)) = {a, b} := by decide

theorem cofactor_mem (N : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) (μc μ : ℝ) (j : Fin 3) :
    cofactor N μc μ j ∈ bounded s j (4 * N + 2) := by
  have h0 := pow_mem_bounded (factor_mem s hs μc μ j j) N
  have h1 (i : Fin 3) (hi : i ≠ j) :
      factor μc μ i ^ (N + 1) ∈ bounded s j ((N + 1 : ℕ) * 1) := by
    have h := pow_mem_bounded (factor_mem s hs μc μ j i) (N + 1)
    rwa [ite_eq_right hi] at h
  rw [ite_eq_left rfl] at h0
  obtain ⟨a, b, ha, hb, hab, he⟩ := exists_erase_eq_pair j
  have h : cofactor N μc μ j =
      factor μc μ j ^ N * (factor μc μ a ^ (N + 1) * factor μc μ b ^ (N + 1)) := by
    funext θ
    simp only [cofactor, he, prod_pair hab, Pi.mul_apply, Pi.pow_apply]
  rw [h]
  refine bounded_mono (le_of_eq ?_) (mul_mem_bounded h0 (mul_mem_bounded (h1 a ha) (h1 b hb)))
  push_cast; ring

/-- **The boundary terms vanish.** -/
theorem haarAverage_boundary (N : ℕ) (μc μ : ℝ) (j : Fin 3) {m : ℤ} (hm : 2 * N + 5 ≤ |m|) :
    haarAverage (fun θ ↦ cofactor N μc μ j θ * eig j θ ^ m) = 0 := by
  obtain ⟨s, hs, hsm⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * m = -|m| := by
    rcases le_total 0 m with h | h
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_nonpos h]; ring⟩
  have h := mul_mem_bounded (jacobian_mem s hs j)
    (mul_mem_bounded (cofactor_mem N s hs μc μ j) (zpow_eig_mem s j j m))
  rw [ite_eq_left rfl, hsm] at h
  exact integral_eq_zero (by linarith) h

/-! ### Linearity -/

theorem continuous_jacobian : Continuous fun θ ↦ (jacobian θ : ℂ) :=
  continuous_of_mem (jacobian_mem 1 (.inl rfl) 0)

theorem continuous_factor (μc μ : ℝ) (j : Fin 3) : Continuous (factor μc μ j) :=
  continuous_of_mem (factor_mem 1 (.inl rfl) μc μ 0 j)

theorem continuous_diracDet (μc μ : ℝ) : Continuous (diracDet μc μ) :=
  continuous_finsetProd _ fun j _ ↦ continuous_factor μc μ j

theorem continuous_cofactor (N : ℕ) (μc μ : ℝ) (j : Fin 3) : Continuous (cofactor N μc μ j) :=
  continuous_of_mem (cofactor_mem N 1 (.inl rfl) μc μ j)

theorem continuous_zpow_eig (j : Fin 3) (m : ℤ) : Continuous fun θ ↦ eig j θ ^ m :=
  (continuous_eig j).zpow₀ _ fun θ ↦ .inl (eig_ne_zero j θ)

theorem haarAverage_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    haarAverage (fun θ ↦ f θ + g θ) = haarAverage f + haarAverage g := by
  unfold haarAverage
  simp only [mul_add]
  exact integral_add
    ((continuous_jacobian.mul hf).continuousOn.integrableOn_compact isCompact_torus)
    ((continuous_jacobian.mul hg).continuousOn.integrableOn_compact isCompact_torus)

theorem haarAverage_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) :
    haarAverage (fun θ ↦ c * f θ) = c * haarAverage f := by
  unfold haarAverage
  rw [← integral_const_mul]
  congr 1
  funext θ
  ring

theorem haarAverage_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ × ℝ → ℂ}
    (hf : ∀ i ∈ t, Continuous (f i)) :
    haarAverage (fun θ ↦ ∑ i ∈ t, f i θ) = ∑ i ∈ t, haarAverage (f i) := by
  unfold haarAverage
  simp only [mul_sum]
  exact integral_finsetSum _ fun i hi ↦
    (continuous_jacobian.mul (hf i hi)).continuousOn.integrableOn_compact isCompact_torus

/-- Four summands with average zero can be dropped. -/
theorem haarAverage_add_four {f b₀ b₁ b₂ b₃ : ℝ × ℝ → ℂ} (hf : Continuous f) (h₀ : Continuous b₀)
    (h₁ : Continuous b₁) (h₂ : Continuous b₂) (h₃ : Continuous b₃) (e₀ : haarAverage b₀ = 0)
    (e₁ : haarAverage b₁ = 0) (e₂ : haarAverage b₂ = 0) (e₃ : haarAverage b₃ = 0) :
    haarAverage (fun θ ↦ f θ + (b₀ θ + b₁ θ + b₂ θ + b₃ θ)) = haarAverage f := by
  have h01 : Continuous fun θ ↦ b₀ θ + b₁ θ := h₀.add h₁
  have h012 : Continuous fun θ ↦ b₀ θ + b₁ θ + b₂ θ := h01.add h₂
  have h0123 : Continuous fun θ ↦ b₀ θ + b₁ θ + b₂ θ + b₃ θ := h012.add h₃
  rw [haarAverage_add hf h0123, haarAverage_add h012 h₃, haarAverage_add h01 h₂,
    haarAverage_add h₀ h₁, e₀, e₁, e₂, e₃]
  ring

/-! ### The numerators -/

/-- The numerator of the density: `(1 / N_f) ∂_μ Z` with `N_f = N + 1`. -/
noncomputable def densityNumerator (N : ℕ) (μc μ : ℝ) : ℂ :=
  haarAverage fun θ ↦ ∑ j, cofactor N μc μ j θ * (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹)

/-- The numerator of `⟨tr P^ω⟩`. -/
noncomputable def loopNumerator (Nf : ℕ) (μc μ : ℝ) (ω : ℤ) : ℂ :=
  haarAverage fun θ ↦ diracDet μc μ θ ^ Nf * ∑ j, eig j θ ^ ω

theorem two_cosh (μc : ℝ) : (2 * Real.cosh μc : ℂ) =
    (Real.exp μc : ℂ) + (Real.exp μc : ℂ)⁻¹ := by
  rw [Real.cosh_eq, Real.exp_neg]; push_cast; ring

theorem two_cosh_mul (ω : ℕ) (μc : ℝ) : (2 * Real.cosh (ω * μc) : ℂ) =
    (Real.exp μc : ℂ) ^ ω + ((Real.exp μc : ℂ) ^ ω)⁻¹ := by
  rw [two_cosh, Real.exp_nat_mul]; push_cast; rfl

theorem exp_ne_zero' (x : ℝ) : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'

/-- A sum over the eigenvalues whose integrand differs from that of the density by boundary terms
has the same average. -/
theorem haarAverage_eq_densityNumerator (N : ℕ) (μc μ : ℝ) {K : ℕ} (hK : 2 * N + 5 ≤ K)
    (T : Fin 3 → ℝ × ℝ → ℂ) (c : Fin 4 → ℂ)
    (h : ∀ j θ, factor μc μ j θ * T j θ =
      Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹ + (c 0 * eig j θ ^ (K : ℤ) +
        c 1 * eig j θ ^ ((K + 1 : ℕ) : ℤ) + c 2 * eig j θ ^ (-(K : ℤ)) +
          c 3 * eig j θ ^ (-((K + 1 : ℕ) : ℤ)))) :
    haarAverage (fun θ ↦ diracDet μc μ θ ^ (N + 1) * ∑ j, T j θ) = densityNumerator N μc μ := by
  have hb (j : Fin 3) (d : ℂ) (m : ℤ) (hm : 2 * N + 5 ≤ |m|) :
      haarAverage (fun θ ↦ d * (cofactor N μc μ j θ * eig j θ ^ m)) = 0 := by
    rw [haarAverage_const_mul, haarAverage_boundary N μc μ j hm, mul_zero]
  have hcb (j : Fin 3) (d : ℂ) (m : ℤ) :
      Continuous fun θ ↦ d * (cofactor N μc μ j θ * eig j θ ^ m) :=
    continuous_const.mul ((continuous_cofactor N μc μ j).mul (continuous_zpow_eig j m))
  have hcd (j : Fin 3) : Continuous fun θ ↦ cofactor N μc μ j θ *
      (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹) := by
    have h1 : Continuous fun θ ↦ (Real.exp μ : ℂ) * eig j θ :=
      continuous_const.mul (continuous_eig j)
    exact (continuous_cofactor N μc μ j).mul (h1.sub (h1.inv₀ fun θ ↦
      mul_ne_zero (exp_ne_zero' μ) (eig_ne_zero j θ)))
  have h1 (θ : ℝ × ℝ) : diracDet μc μ θ ^ (N + 1) * ∑ j, T j θ =
      ∑ j, (cofactor N μc μ j θ * (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹) +
        (c 0 * (cofactor N μc μ j θ * eig j θ ^ (K : ℤ)) +
          c 1 * (cofactor N μc μ j θ * eig j θ ^ ((K + 1 : ℕ) : ℤ)) +
          c 2 * (cofactor N μc μ j θ * eig j θ ^ (-(K : ℤ))) +
          c 3 * (cofactor N μc μ j θ * eig j θ ^ (-((K + 1 : ℕ) : ℤ))))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← factor_mul_cofactor N μc μ j]
    linear_combination cofactor N μc μ j θ * h j θ
  have hK1 : (2 * N + 5 : ℤ) ≤ |(K : ℤ)| := by rw [abs_of_nonneg (by positivity)]; omega
  have hK2 : (2 * N + 5 : ℤ) ≤ |((K + 1 : ℕ) : ℤ)| := by
    rw [abs_of_nonneg (by positivity)]; push_cast; omega
  simp only [h1]
  have hall (j : Fin 3) : Continuous fun θ ↦
      cofactor N μc μ j θ * (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹) +
        (c 0 * (cofactor N μc μ j θ * eig j θ ^ (K : ℤ)) +
          c 1 * (cofactor N μc μ j θ * eig j θ ^ ((K + 1 : ℕ) : ℤ)) +
          c 2 * (cofactor N μc μ j θ * eig j θ ^ (-(K : ℤ))) +
          c 3 * (cofactor N μc μ j θ * eig j θ ^ (-((K + 1 : ℕ) : ℤ)))) :=
    (hcd j).add ((((hcb j _ _).add (hcb j _ _)).add (hcb j _ _)).add (hcb j _ _))
  rw [densityNumerator, haarAverage_sum _ fun j _ ↦ hcd j, haarAverage_sum _ fun j _ ↦ hall j]
  exact sum_congr rfl fun j _ ↦ haarAverage_add_four (hcd j) (hcb j _ _) (hcb j _ _) (hcb j _ _)
    (hcb j _ _) (hb j _ _ hK1) (hb j _ _ hK2) (hb j _ _ (by rwa [abs_neg]))
      (hb j _ _ (by rwa [abs_neg]))

/-- Averages of finite combinations of windings. -/
theorem haarAverage_windings (Nf : ℕ) (μc μ : ℝ) (t : Finset ℕ) (d : ℂ) (c : ℕ → ℂ) (m : ℕ → ℤ) :
    haarAverage (fun θ ↦ diracDet μc μ θ ^ Nf * ∑ j, (d + ∑ ω ∈ t, c ω * eig j θ ^ m ω)) =
      3 * d * partitionFunction Nf μc μ + ∑ ω ∈ t, c ω * loopNumerator Nf μc μ (m ω) := by
  have hD : Continuous fun θ ↦ diracDet μc μ θ ^ Nf := (continuous_diracDet μc μ).pow _
  have hs (ω : ℕ) : Continuous fun θ ↦ diracDet μc μ θ ^ Nf * ∑ j, eig j θ ^ m ω :=
    hD.mul (continuous_finsetSum _ fun j _ ↦ continuous_zpow_eig j _)
  have h (θ : ℝ × ℝ) : diracDet μc μ θ ^ Nf * ∑ j, (d + ∑ ω ∈ t, c ω * eig j θ ^ m ω) =
      3 * d * diracDet μc μ θ ^ Nf +
        ∑ ω ∈ t, c ω * (diracDet μc μ θ ^ Nf * ∑ j, eig j θ ^ m ω) := by
    rw [sum_add_distrib, sum_comm]
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, mul_sum]
    push_cast
    congr 1
    · ring
    · exact sum_congr rfl fun ω _ ↦ by ring
  have h1 : Continuous fun θ ↦ 3 * d * diracDet μc μ θ ^ Nf := continuous_const.mul hD
  have h2 (ω : ℕ) : Continuous fun θ ↦
      c ω * (diracDet μc μ θ ^ Nf * ∑ j, eig j θ ^ m ω) := continuous_const.mul (hs ω)
  simp only [h]
  rw [haarAverage_add h1 (continuous_finsetSum _ fun ω _ ↦ h2 ω), haarAverage_const_mul,
    haarAverage_sum _ fun ω _ ↦ h2 ω]
  simp only [haarAverage_const_mul]
  rfl

theorem factor_eq (μc μ : ℝ) (j : Fin 3) (θ : ℝ × ℝ) : factor μc μ j θ =
    (Real.exp μc : ℂ) + (Real.exp μc : ℂ)⁻¹ + Real.exp μ * eig j θ + (Real.exp μ * eig j θ)⁻¹ := by
  rw [factor, two_cosh]

/-- The numerator of the third sum. -/
theorem highNumerator (N : ℕ) (μc μ : ℝ) :
    3 * partitionFunction (N + 1) μc μ + 2 * ∑ ω ∈ Icc 1 (2 * (N + 1) + 3),
      (-1) ^ ω * Real.cosh (ω * μc) * Real.exp (-(ω * μ)) *
        loopNumerator (N + 1) μc μ (-ω) = densityNumerator N μc μ := by
  have ha := exp_ne_zero' μc
  have hx := exp_ne_zero' μ
  set K := 2 * (N + 1) + 3 with hK
  rw [← haarAverage_eq_densityNumerator N μc μ (K := K) (by omega)
    (fun j θ ↦ 1 + ∑ ω ∈ Icc 1 K, (-1) ^ ω * (2 * Real.cosh (ω * μc)) * Real.exp (-(ω * μ)) *
      eig j θ ^ (-(ω : ℤ)))
    ![0, 0, (-1) ^ K * ((Real.exp μc : ℂ) ^ (K + 1) + ((Real.exp μc : ℂ) ^ (K + 1))⁻¹) *
        ((Real.exp μ : ℂ) ^ K)⁻¹,
      (-1) ^ K * ((Real.exp μc : ℂ) ^ K + ((Real.exp μc : ℂ) ^ K)⁻¹) *
        ((Real.exp μ : ℂ) ^ (K + 1))⁻¹]]
  · rw [haarAverage_windings, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun ω _ ↦ by ring
  · intro j θ
    have h := mul_highSum ha (mul_ne_zero hx (eig_ne_zero j θ)) K
    rw [← factor_eq] at h
    have h1 : ∑ ω ∈ Icc 1 K, (-1 : ℂ) ^ ω * (2 * Real.cosh (ω * μc)) * Real.exp (-(ω * μ)) *
        eig j θ ^ (-(ω : ℤ)) = ∑ ω ∈ Icc 1 K, (-1) ^ ω * ((Real.exp μc : ℂ) ^ ω +
          ((Real.exp μc : ℂ) ^ ω)⁻¹) * ((Real.exp μ * eig j θ) ^ ω)⁻¹ := by
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [two_cosh_mul, Real.exp_neg, Real.exp_nat_mul, zpow_neg, zpow_natCast, mul_pow, mul_inv]
      push_cast
      ring
    rw [h1, h]
    simp only [Matrix.cons_val, zpow_neg, zpow_natCast, mul_pow, mul_inv]
    ring

/-- The numerator of the first sum. -/
theorem lowNumerator (N : ℕ) (μc μ : ℝ) :
    -3 * partitionFunction (N + 1) μc μ - 2 * ∑ ω ∈ Icc 1 (2 * (N + 1) + 3),
      (-1) ^ ω * Real.cosh (ω * μc) * Real.exp (ω * μ) *
        loopNumerator (N + 1) μc μ ω = densityNumerator N μc μ := by
  have ha := exp_ne_zero' μc
  have hx := exp_ne_zero' μ
  set K := 2 * (N + 1) + 3 with hK
  rw [← haarAverage_eq_densityNumerator N μc μ (K := K) (by omega)
    (fun j θ ↦ -1 + ∑ ω ∈ Icc 1 K, -((-1) ^ ω * (2 * Real.cosh (ω * μc)) * Real.exp (ω * μ)) *
      eig j θ ^ (ω : ℤ))
    ![-((-1) ^ K * ((Real.exp μc : ℂ) ^ (K + 1) + ((Real.exp μc : ℂ) ^ (K + 1))⁻¹) *
        (Real.exp μ : ℂ) ^ K),
      -((-1) ^ K * ((Real.exp μc : ℂ) ^ K + ((Real.exp μc : ℂ) ^ K)⁻¹) *
        (Real.exp μ : ℂ) ^ (K + 1)), 0, 0]]
  · rw [haarAverage_windings, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun ω _ ↦ by ring
  · intro j θ
    have h := mul_highSum ha (inv_ne_zero (mul_ne_zero hx (eig_ne_zero j θ))) K
    rw [inv_inv, add_right_comm, ← factor_eq] at h
    have h1 : ∑ ω ∈ Icc 1 K, -((-1 : ℂ) ^ ω * (2 * Real.cosh (ω * μc)) * Real.exp (ω * μ)) *
        eig j θ ^ (ω : ℤ) = -∑ ω ∈ Icc 1 K, (-1) ^ ω * ((Real.exp μc : ℂ) ^ ω +
          ((Real.exp μc : ℂ) ^ ω)⁻¹) * (((Real.exp μ * eig j θ)⁻¹) ^ ω)⁻¹ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [two_cosh_mul, Real.exp_nat_mul, zpow_natCast, inv_pow, inv_inv, mul_pow]
      push_cast
      ring
    rw [h1]
    simp only [Matrix.cons_val, zpow_natCast]
    simp only [inv_pow, inv_inv, mul_pow] at h ⊢
    linear_combination -h

/-- The numerator of the second sum. -/
theorem middleNumerator (N : ℕ) (μc μ : ℝ) :
    ∑ ω ∈ Icc 1 (2 * (N + 1) + 3), (-1) ^ ω * Real.exp (-(ω * μc)) *
      (Real.exp (-(ω * μ)) * loopNumerator (N + 1) μc μ (-ω) -
        Real.exp (ω * μ) * loopNumerator (N + 1) μc μ ω) = densityNumerator N μc μ := by
  have ha := exp_ne_zero' μc
  have hx := exp_ne_zero' μ
  set K := 2 * (N + 1) + 3 with hK
  have hc (j : Fin 3) (c : ℕ → ℂ) (m : ℕ → ℤ) :
      Continuous fun θ ↦ ∑ ω ∈ Icc 1 K, c ω * eig j θ ^ m ω :=
    continuous_finsetSum _ fun ω _ ↦ continuous_const.mul (continuous_zpow_eig j _)
  rw [← haarAverage_eq_densityNumerator N μc μ (K := K) (by omega)
    (fun j θ ↦ (0 + ∑ ω ∈ Icc 1 K, ((-1) ^ ω * Real.exp (-(ω * μc)) * Real.exp (-(ω * μ))) *
      eig j θ ^ (-(ω : ℤ))) + (0 + ∑ ω ∈ Icc 1 K, (-((-1) ^ ω * Real.exp (-(ω * μc)) *
        Real.exp (ω * μ))) * eig j θ ^ (ω : ℤ)))
    ![-((-1) ^ K * ((Real.exp μc : ℂ) ^ (K + 1))⁻¹ * (Real.exp μ : ℂ) ^ K),
      -((-1) ^ K * ((Real.exp μc : ℂ) ^ K)⁻¹ * (Real.exp μ : ℂ) ^ (K + 1)),
      (-1) ^ K * ((Real.exp μc : ℂ) ^ (K + 1))⁻¹ * ((Real.exp μ : ℂ) ^ K)⁻¹,
      (-1) ^ K * ((Real.exp μc : ℂ) ^ K)⁻¹ * ((Real.exp μ : ℂ) ^ (K + 1))⁻¹]]
  · have hD : Continuous fun θ ↦ diracDet μc μ θ ^ (N + 1) := (continuous_diracDet μc μ).pow _
    have h3 (c : ℕ → ℂ) (m : ℕ → ℤ) : Continuous fun θ ↦
        diracDet μc μ θ ^ (N + 1) * ∑ j, (0 + ∑ ω ∈ Icc 1 K, c ω * eig j θ ^ m ω) :=
      hD.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.add (hc j c m))
    simp only [sum_add_distrib (s := (univ : Finset (Fin 3))) (f := fun j ↦ (0 : ℂ) +
      ∑ ω ∈ Icc 1 K, ((-1 : ℂ) ^ ω * Real.exp (-(ω * μc)) * Real.exp (-(ω * μ))) *
        eig j _ ^ (-(ω : ℤ))), mul_add (diracDet μc μ _ ^ (N + 1))]
    rw [haarAverage_add (h3 _ _) (h3 _ _), haarAverage_windings, haarAverage_windings, mul_zero,
      zero_mul, zero_add, zero_add, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ ↦ by ring
  · intro j θ
    have h := mul_midSum ha (mul_ne_zero hx (eig_ne_zero j θ)) K
    rw [← factor_eq] at h
    have h1 : (0 + ∑ ω ∈ Icc 1 K, ((-1 : ℂ) ^ ω * Real.exp (-(ω * μc)) * Real.exp (-(ω * μ))) *
      eig j θ ^ (-(ω : ℤ))) + (0 + ∑ ω ∈ Icc 1 K, (-((-1 : ℂ) ^ ω * Real.exp (-(ω * μc)) *
        Real.exp (ω * μ))) * eig j θ ^ (ω : ℤ)) =
        ∑ ω ∈ Icc 1 K, (-1) ^ ω * ((Real.exp μc : ℂ) ^ ω)⁻¹ *
          (((Real.exp μ * eig j θ) ^ ω)⁻¹ - (Real.exp μ * eig j θ) ^ ω) := by
      rw [zero_add, zero_add, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, zpow_neg, zpow_natCast,
        mul_pow, mul_inv]
      push_cast
      ring
    rw [h1, h]
    simp only [Matrix.cons_val, zpow_neg, zpow_natCast, mul_pow, mul_inv]
    ring

/-! ### The partition function is positive -/

/-- The alternating sum `det (e_j^{x_i})`. -/
noncomputable def alt (x : Fin 3 → ℤ) (θ : ℝ × ℝ) : ℂ :=
  (Matrix.of fun i j ↦ eig j θ ^ x i).det

/-- The exponents of the Vandermonde determinant. -/
def rho : Fin 3 → ℤ := ![2, 1, 0]

theorem alt_eq (x : Fin 3 → ℤ) (θ : ℝ × ℝ) :
    alt x θ = ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℂ) * mono (x ∘ σ) θ := by
  rw [alt, Matrix.det_apply']
  rfl

theorem conj_alt (x : Fin 3 → ℤ) (θ : ℝ × ℝ) : (starRingEnd ℂ) (alt x θ) =
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℂ) * mono (-(x ∘ σ)) θ := by
  rw [alt_eq, map_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast, mono, mono, map_prod]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [map_zpow₀, star_eig, Pi.neg_apply, zpow_neg, inv_zpow]

theorem jacobian_eq_alt (θ : ℝ × ℝ) : (jacobian θ : ℂ) = (1 / (24 * Real.pi ^ 2) : ℝ) *
    ((starRingEnd ℂ) (alt rho θ) * alt rho θ) := by
  have h : alt rho θ = (eig 0 θ - eig 1 θ) * (eig 0 θ - eig 2 θ) * (eig 1 θ - eig 2 θ) := by
    rw [alt, Matrix.det_fin_three]
    simp [rho]
    ring
  rw [jacobian, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', h, mul_comm
    ((starRingEnd ℂ) _)]

theorem perm_eq_of_lt_iff : ∀ σ τ : Equiv.Perm (Fin 3),
    (∀ j k, σ j < σ k ↔ τ j < τ k) → σ = τ := by decide

theorem integral_mono_const {x : Fin 3 → ℤ} (hx : x 0 = x 2 ∧ x 1 = x 2) :
    ∫ θ in torus, mono x θ = ((2 * Real.pi) ^ 2 : ℝ) := by
  have h (θ : ℝ × ℝ) : mono x θ = 1 := by
    rw [mono, Fin.prod_univ_three, hx.1, hx.2, ← mul_zpow, ← mul_zpow, eig, eig, eig,
      ← Complex.exp_add, ← Complex.exp_add]
    simp only [Matrix.cons_val]
    rw [show (θ.1 * Complex.I + θ.2 * Complex.I + (-θ.1 - θ.2) * Complex.I : ℂ) = 0 by ring,
      Complex.exp_zero, one_zpow]
  simp only [h]
  rw [setIntegral_const, torus, Measure.volume_eq_prod, measureReal_prod_prod]
  simp [Real.pi_pos.le]
  ring

theorem continuous_alt (x : Fin 3 → ℤ) : Continuous (alt x) := by
  rw [show alt x = _ from funext (alt_eq x)]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (continuous_mono _)

/-- For weakly decreasing exponents the average of an alternating sum against the Vandermonde
determinant is nonnegative. -/
theorem integral_alt {x : Fin 3 → ℤ} (h01 : x 1 ≤ x 0) (h12 : x 2 ≤ x 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (x = rho → 0 < r) ∧
      ∫ θ in torus, (starRingEnd ℂ) (alt rho θ) * alt x θ = r := by
  let y (σ τ : Equiv.Perm (Fin 3)) : Fin 3 → ℤ := -(rho ∘ τ) + x ∘ σ
  let v (σ τ : Equiv.Perm (Fin 3)) : ℝ :=
    if y σ τ 0 = y σ τ 2 ∧ y σ τ 1 = y σ τ 2 then (2 * Real.pi) ^ 2 else 0
  have hv0 (σ τ) : 0 ≤ v σ τ := by unfold v; split_ifs <;> positivity
  have hv (σ τ) : ((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * (v σ τ : ℂ) = v σ τ := by
    by_cases h : y σ τ 0 = y σ τ 2 ∧ y σ τ 1 = y σ τ 2
    · have hρ : ∀ a b : Fin 3, rho a - rho b = (b : ℤ) - (a : ℤ) := by decide
      have hx : ∀ a b : Fin 3, a ≤ b → x b ≤ x a := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
      have hc (j k : Fin 3) : x (σ j) - x (σ k) = rho (τ j) - rho (τ k) := by
        have h1 : ∀ j, y σ τ j = y σ τ 2 := by
          intro j; fin_cases j
          · exact h.1
          · exact h.2
          · rfl
        have h2 := (h1 j).trans (h1 k).symm
        simp only [y, Pi.add_apply, Pi.neg_apply, Function.comp_apply] at h2
        linarith
      have hστ : σ = τ := by
        refine perm_eq_of_lt_iff σ τ fun j k ↦ ?_
        have h1 := hc j k
        rw [hρ] at h1
        have h2 : (τ j < τ k) ↔ ((τ j : ℕ) : ℤ) < (τ k : ℕ) := by rw [Fin.lt_def]; omega
        rw [h2]
        constructor
        · intro hlt
          rcases (hx _ _ hlt.le).lt_or_eq with h3 | h3
          · linarith
          · exfalso
            have h4 : τ j = τ k := Fin.ext (by have := h1; rw [h3] at this; omega)
            exact hlt.ne (congrArg σ (τ.injective h4))
        · intro hlt
          by_contra hge
          have := hx _ _ (not_lt.mp hge)
          linarith
      subst hστ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    · have : v σ τ = 0 := ite_eq_right h
      rw [this]; simp
  have hint (σ τ : Equiv.Perm (Fin 3)) : ∫ θ in torus, mono (y σ τ) θ = v σ τ := by
    by_cases h : y σ τ 0 = y σ τ 2 ∧ y σ τ 1 = y σ τ 2
    · rw [integral_mono_const h, show v σ τ = _ from ite_eq_left h]
    · rw [integral_mono h, show v σ τ = _ from ite_eq_right h, Complex.ofReal_zero]
  refine ⟨∑ τ, ∑ σ, v σ τ, sum_nonneg fun τ _ ↦ sum_nonneg fun σ _ ↦ hv0 σ τ, ?_, ?_⟩
  · intro hx
    refine lt_of_lt_of_le ?_ (single_le_sum (fun τ _ ↦ sum_nonneg fun σ _ ↦ hv0 σ τ)
      (mem_univ (1 : Equiv.Perm (Fin 3))))
    refine lt_of_lt_of_le ?_ (single_le_sum (fun σ _ ↦ hv0 σ 1)
      (mem_univ (1 : Equiv.Perm (Fin 3))))
    have h1 : y 1 1 0 = y 1 1 2 ∧ y 1 1 1 = y 1 1 2 := by simp [y, hx]
    rw [show v 1 1 = _ from ite_eq_left h1]
    positivity
  · have h (θ : ℝ × ℝ) : (starRingEnd ℂ) (alt rho θ) * alt x θ =
        ∑ τ : Equiv.Perm (Fin 3), ∑ σ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * mono (y σ τ) θ := by
      rw [conj_alt, alt_eq, sum_mul_sum]
      refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun σ _ ↦ ?_
      have h1 : mono (y σ τ) θ = mono (-(rho ∘ τ)) θ * mono (x ∘ σ) θ := by
        simp only [mono, y, Pi.add_apply, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ ↦ zpow_add₀ (eig_ne_zero j θ) _ _
      rw [h1]; ring
    have hi (σ τ : Equiv.Perm (Fin 3)) : IntegrableOn (fun θ ↦
        ((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * mono (y σ τ) θ) torus :=
      (continuous_const.mul (continuous_mono _)).continuousOn.integrableOn_compact isCompact_torus
    simp only [h]
    rw [integral_finsetSum _ fun τ _ ↦ integrable_finsetSum _ fun σ _ ↦ hi σ τ, Complex.ofReal_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [integral_finsetSum _ fun σ _ ↦ hi σ τ, Complex.ofReal_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul, hint, hv]

/-- Combinations with nonnegative coefficients of alternating sums with weakly decreasing
exponents. -/
inductive AltPos : (ℝ × ℝ → ℂ) → Prop
  | zero : AltPos fun _ ↦ 0
  | add {g : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) {x : Fin 3 → ℤ} (h01 : x 1 ≤ x 0) (h12 : x 2 ≤ x 1)
      (hg : AltPos g) : AltPos fun θ ↦ r * alt x θ + g θ

theorem AltPos.continuous {g : ℝ × ℝ → ℂ} (hg : AltPos g) : Continuous g := by
  induction hg with
  | zero => exact continuous_const
  | add _ _ _ _ ih => exact (continuous_const.mul (continuous_alt _)).add ih

theorem AltPos.integral {g : ℝ × ℝ → ℂ} (hg : AltPos g) :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ θ in torus, (starRingEnd ℂ) (alt rho θ) * g θ = r := by
  have hc : Continuous fun θ ↦ (starRingEnd ℂ) (alt rho θ) :=
    Complex.continuous_conj.comp (continuous_alt rho)
  induction hg with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | @add g r hr x h01 h12 hg ih =>
    obtain ⟨a, ha, h1⟩ := ih
    obtain ⟨b, hb, -, h2⟩ := integral_alt h01 h12
    refine ⟨r * b + a, by positivity, ?_⟩
    have h (θ : ℝ × ℝ) : (starRingEnd ℂ) (alt rho θ) * (r * alt x θ + g θ) =
        r * ((starRingEnd ℂ) (alt rho θ) * alt x θ) + (starRingEnd ℂ) (alt rho θ) * g θ := by ring
    have i1 : IntegrableOn (fun θ ↦ r * ((starRingEnd ℂ) (alt rho θ) * alt x θ)) torus :=
      (continuous_const.mul (hc.mul (continuous_alt x))).continuousOn.integrableOn_compact
        isCompact_torus
    have i2 : IntegrableOn (fun θ ↦ (starRingEnd ℂ) (alt rho θ) * g θ) torus :=
      (hc.mul hg.continuous).continuousOn.integrableOn_compact isCompact_torus
    simp only [h]
    rw [integral_add i1 i2, integral_const_mul, h1, h2]
    push_cast; rfl

/-- The product with `∏ (1 + t e_j)`. -/
theorem prod_mul_alt (t : ℝ) (x : Fin 3 → ℤ) (θ : ℝ × ℝ) :
    (∏ j, (1 + t * eig j θ)) * alt x θ = alt x θ + (t * alt (x + ![1, 0, 0]) θ +
      (t * alt (x + ![0, 1, 0]) θ + (t * alt (x + ![0, 0, 1]) θ +
      ((t ^ 2 : ℝ) * alt (x + ![1, 1, 0]) θ + ((t ^ 2 : ℝ) * alt (x + ![1, 0, 1]) θ +
      ((t ^ 2 : ℝ) * alt (x + ![0, 1, 1]) θ + ((t ^ 3 : ℝ) * alt (x + ![1, 1, 1]) θ + 0))))))) := by
  have h (j : Fin 3) (a : ℤ) : eig j θ ^ (a + 1) = eig j θ ^ a * eig j θ := zpow_add_one₀
    (eig_ne_zero j θ) a
  simp only [alt, Matrix.det_fin_three, Matrix.of_apply, Pi.add_apply, Matrix.cons_val, add_zero, h,
    Fin.prod_univ_three]
  push_cast
  ring

theorem AltPos.add_fun {f g : ℝ × ℝ → ℂ} (hf : AltPos f) (hg : AltPos g) :
    AltPos fun θ ↦ f θ + g θ := by
  induction hf with
  | zero => simpa using hg
  | add hr h01 h12 _ ih =>
    have h := AltPos.add hr h01 h12 ih
    simp only [← add_assoc] at h
    exact h

/-- The seven new terms of the product with `∏ (1 + t e_j)`. -/
theorem altPos_tail {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℤ} (h01 : x 1 < x 0) (h12 : x 2 < x 1) :
    AltPos fun θ ↦ t * alt (x + ![1, 0, 0]) θ +
      (t * alt (x + ![0, 1, 0]) θ + (t * alt (x + ![0, 0, 1]) θ +
      ((t ^ 2 : ℝ) * alt (x + ![1, 1, 0]) θ + ((t ^ 2 : ℝ) * alt (x + ![1, 0, 1]) θ +
      ((t ^ 2 : ℝ) * alt (x + ![0, 1, 1]) θ + ((t ^ 3 : ℝ) * alt (x + ![1, 1, 1]) θ + 0)))))) := by
  refine .add ht ?_ ?_ (.add ht ?_ ?_ (.add ht ?_ ?_ (.add (by positivity) ?_ ?_
    (.add (by positivity) ?_ ?_ (.add (by positivity) ?_ ?_ (.add (by positivity) ?_ ?_ .zero))))))
  all_goals simp
  all_goals omega

theorem AltPos.const_mul {f : ℝ × ℝ → ℂ} (hf : AltPos f) {c : ℝ} (hc : 0 ≤ c) :
    AltPos fun θ ↦ c * f θ := by
  induction hf with
  | zero => simpa using AltPos.zero
  | @add g r hr x h01 h12 _ ih =>
    convert AltPos.add (mul_nonneg hc hr) h01 h12 ih using 2
    push_cast; ring

theorem alt_eq_zero {x : Fin 3 → ℤ} {i j : Fin 3} (hij : i ≠ j) (h : x i = x j) : alt x = 0 := by
  funext θ
  exact Matrix.det_zero_of_row_eq hij (by funext k; simp [h])

theorem AltPos.mul_prod {t : ℝ} (ht : 0 ≤ t) {g : ℝ × ℝ → ℂ} (hg : AltPos g) :
    AltPos fun θ ↦ (∏ j, (1 + t * eig j θ)) * g θ := by
  induction hg with
  | zero => simpa using AltPos.zero
  | @add g r hr x h01 h12 _ ih =>
    by_cases h : x 1 < x 0 ∧ x 2 < x 1
    · have h1 := (AltPos.add zero_le_one h01 h12 (altPos_tail ht h.1 h.2))
      have h2 : AltPos fun θ ↦ r * ((∏ j, (1 + t * eig j θ)) * alt x θ) := by
        simp only [prod_mul_alt]
        simp only [Complex.ofReal_one, one_mul] at h1
        exact h1.const_mul hr
      convert h2.add_fun ih using 2
      ring
    · have h0 : alt x = 0 := by
        rcases h01.lt_or_eq with h1 | h1
        · exact alt_eq_zero (i := 2) (j := 1) (by decide) (by by_contra h2; exact h ⟨h1, by omega⟩)
        · exact alt_eq_zero (i := 1) (j := 0) (by decide) h1
      simpa [h0] using ih

/-- The Dirac determinant as a product of such factors. -/
theorem diracDet_eq (μc μ : ℝ) (θ : ℝ × ℝ) : diracDet μc μ θ = (Real.exp (-(3 * μ)) : ℝ) *
    ((∏ j, (1 + (Real.exp (μ + μc) : ℝ) * eig j θ)) *
      ∏ j, (1 + (Real.exp (μ - μc) : ℝ) * eig j θ)) := by
  have he : eig 0 θ * eig 1 θ * eig 2 θ = 1 := by
    rw [eig, eig, eig, ← Complex.exp_add, ← Complex.exp_add]
    simp only [Matrix.cons_val]
    rw [show (θ.1 * Complex.I + θ.2 * Complex.I + (-θ.1 - θ.2) * Complex.I : ℂ) = 0 by ring,
      Complex.exp_zero]
  have ha := exp_ne_zero' μc
  have hx := exp_ne_zero' μ
  have h (j : Fin 3) : factor μc μ j θ = (Real.exp μ * eig j θ)⁻¹ *
      ((1 + (Real.exp (μ + μc) : ℝ) * eig j θ) * (1 + (Real.exp (μ - μc) : ℝ) * eig j θ)) := by
    have hj := eig_ne_zero j θ
    rw [factor_eq, Real.exp_add, Real.exp_sub]
    push_cast
    field_simp
    ring
  have h3 : (Real.exp (-(3 * μ)) : ℂ) = ((Real.exp μ : ℂ) ^ 3)⁻¹ := by
    rw [Real.exp_neg, show (3 : ℝ) * μ = (3 : ℕ) * μ by norm_num, Real.exp_nat_mul]
    push_cast; rfl
  have h4 : ∏ j, (Real.exp μ * eig j θ)⁻¹ = ((Real.exp μ : ℂ) ^ 3)⁻¹ := by
    rw [prod_inv_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      Fin.prod_univ_three (fun j ↦ eig j θ), he, mul_one]
  rw [diracDet]
  simp only [h]
  rw [prod_mul_distrib, prod_mul_distrib, h4, h3]

theorem exists_altPos (Nf : ℕ) (μc μ : ℝ) : ∃ g, AltPos g ∧ ∀ θ,
    ((∏ j, (1 + (Real.exp (μ + μc) : ℝ) * eig j θ)) *
      ∏ j, (1 + (Real.exp (μ - μc) : ℝ) * eig j θ)) ^ Nf * alt rho θ = alt rho θ + g θ := by
  have step (t : ℝ) (ht : 0 ≤ t) (g : ℝ × ℝ → ℂ) (hg : AltPos g) : ∃ g', AltPos g' ∧
      ∀ θ, (∏ j, (1 + t * eig j θ)) * (alt rho θ + g θ) = alt rho θ + g' θ := by
    refine ⟨_, (altPos_tail ht (x := rho) (by decide) (by decide)).add_fun (hg.mul_prod ht),
      fun θ ↦ ?_⟩
    rw [mul_add, prod_mul_alt, add_assoc]
  induction Nf with
  | zero => exact ⟨_, .zero, fun θ ↦ by simp⟩
  | succ Nf ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨g₁, hg₁, h₁⟩ := step _ (Real.exp_pos (μ - μc)).le g hg
    obtain ⟨g₂, hg₂, h₂⟩ := step _ (Real.exp_pos (μ + μc)).le g₁ hg₁
    refine ⟨g₂, hg₂, fun θ ↦ ?_⟩
    rw [pow_succ', mul_assoc, h θ, mul_assoc, h₁ θ, h₂ θ]

/-- **The partition function is positive** for all real `μ` and `μ_c`. -/
theorem partitionFunction_pos (Nf : ℕ) (μc μ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ partitionFunction Nf μc μ = r := by
  obtain ⟨g, hg, h⟩ := exists_altPos Nf μc μ
  obtain ⟨a, ha, h1⟩ := hg.integral
  obtain ⟨b, -, hb, h2⟩ := integral_alt (x := rho) (by decide) (by decide)
  have hb := hb rfl
  have hc : Continuous fun θ ↦ (starRingEnd ℂ) (alt rho θ) :=
    Complex.continuous_conj.comp (continuous_alt rho)
  refine ⟨1 / (24 * Real.pi ^ 2) * Real.exp (-(3 * μ)) ^ Nf * (b + a), ?_, ?_⟩
  · have := Real.pi_pos
    have := Real.exp_pos (-(3 * μ))
    positivity
  · have h3 (θ : ℝ × ℝ) : (jacobian θ : ℂ) * diracDet μc μ θ ^ Nf =
        ((1 / (24 * Real.pi ^ 2) * Real.exp (-(3 * μ)) ^ Nf : ℝ) : ℂ) *
          ((starRingEnd ℂ) (alt rho θ) * alt rho θ + (starRingEnd ℂ) (alt rho θ) * g θ) := by
      rw [← mul_add, ← h θ, jacobian_eq_alt, diracDet_eq, mul_pow]
      push_cast
      ring
    have i1 : IntegrableOn (fun θ ↦ (starRingEnd ℂ) (alt rho θ) * alt rho θ) torus :=
      (hc.mul (continuous_alt _)).continuousOn.integrableOn_compact isCompact_torus
    have i2 : IntegrableOn (fun θ ↦ (starRingEnd ℂ) (alt rho θ) * g θ) torus :=
      (hc.mul hg.continuous).continuousOn.integrableOn_compact isCompact_torus
    rw [partitionFunction, haarAverage]
    simp only [h3]
    rw [integral_const_mul, integral_add i1 i2, h1, h2]
    push_cast; ring

/-! ### The derivative of the partition function -/

theorem hasDerivAt_factor (μc μ : ℝ) (j : Fin 3) (θ : ℝ × ℝ) : HasDerivAt
    (fun μ : ℝ ↦ factor μc μ j θ) (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹) μ := by
  have h1 : HasDerivAt (fun μ : ℝ ↦ (Real.exp μ : ℂ) * eig j θ) (Real.exp μ * eig j θ) μ :=
    (Real.hasDerivAt_exp μ).ofReal_comp.mul_const _
  have hne := mul_ne_zero (exp_ne_zero' μ) (eig_ne_zero j θ)
  have h2 := h1.inv hne
  have h3 := (h1.const_add (2 * Real.cosh μc : ℂ)).add h2
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_diracDet_pow (N : ℕ) (μc μ : ℝ) (θ : ℝ × ℝ) : HasDerivAt
    (fun μ : ℝ ↦ diracDet μc μ θ ^ (N + 1)) ((N + 1) * ∑ j, cofactor N μc μ j θ *
      (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹)) μ := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (x := μ)
    fun j (_ : j ∈ (univ : Finset (Fin 3))) ↦ (hasDerivAt_factor μc μ j θ).pow (N + 1)
  have h1 : (fun μ : ℝ ↦ diracDet μc μ θ ^ (N + 1)) =
      fun μ : ℝ ↦ ∏ j, factor μc μ j θ ^ (N + 1) := by
    funext μ; rw [diracDet, prod_pow]
  rw [h1]
  refine h.congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cofactor, smul_eq_mul, Nat.add_sub_cancel]
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_partitionFunction (N : ℕ) (μc μ : ℝ) :
    HasDerivAt (partitionFunction (N + 1) μc) ((N + 1) * densityNumerator N μc μ) μ := by
  let F' : ℝ → ℝ × ℝ → ℂ := fun μ θ ↦ (jacobian θ : ℂ) * ((N + 1) * ∑ j, cofactor N μc μ j θ *
    (Real.exp μ * eig j θ - (Real.exp μ * eig j θ)⁻¹))
  have hF' : Continuous fun x : ℝ × (ℝ × ℝ) ↦ F' x.1 x.2 := by
    have he (j : Fin 3) : Continuous fun x : ℝ × (ℝ × ℝ) ↦ (Real.exp x.1 : ℂ) * eig j x.2 :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
        ((continuous_eig j).comp continuous_snd)
    have hi (j : Fin 3) : Continuous fun x : ℝ × (ℝ × ℝ) ↦ ((Real.exp x.1 : ℂ) * eig j x.2)⁻¹ :=
      (he j).inv₀ fun x ↦ mul_ne_zero (exp_ne_zero' _) (eig_ne_zero j _)
    have hf (j : Fin 3) : Continuous fun x : ℝ × (ℝ × ℝ) ↦ factor μc x.1 j x.2 :=
      (continuous_const.add (he j)).add (hi j)
    refine (continuous_jacobian.comp continuous_snd).mul (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ((he j).sub (hi j))))
    exact ((hf j).pow N).mul (continuous_finsetProd _ fun i _ ↦ (hf i).pow (N + 1))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall μ 1).prod isCompact_torus).exists_bound_of_continuousOn
    hF'.continuousOn
  have hZ (μ : ℝ) : Continuous fun θ ↦ (jacobian θ : ℂ) * diracDet μc μ θ ^ (N + 1) :=
    continuous_jacobian.mul ((continuous_diracDet μc μ).pow _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict torus)
    (F := fun μ θ ↦ (jacobian θ : ℂ) * diracDet μc μ θ ^ (N + 1)) (F' := F') (x₀ := μ)
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds μ one_pos)
    (.of_forall fun μ ↦ (hZ μ).aestronglyMeasurable)
    ((hZ μ).continuousOn.integrableOn_compact isCompact_torus)
    (hF'.comp (by fun_prop : Continuous fun θ : ℝ × ℝ ↦ (μ, θ))).aestronglyMeasurable
    ((ae_restrict_of_forall_mem (isCompact_torus.measurableSet)) fun θ hθ x hx ↦
      hC (x, θ) ⟨Metric.ball_subset_closedBall hx, hθ⟩)
    (integrableOn_const (isCompact_torus.measure_lt_top.ne))
    (.of_forall fun θ x _ ↦ (hasDerivAt_diracDet_pow N μc x θ).const_mul _)).2
  refine h.congr_deriv ?_
  rw [densityNumerator, ← haarAverage_const_mul]
  rfl

/-! ### The theorem -/

theorem quarkDensity_eq (N : ℕ) (μc μ : ℝ) : quarkDensity (N + 1) μc μ =
    densityNumerator N μc μ / partitionFunction (N + 1) μc μ := by
  rw [quarkDensity, (hasDerivAt_partitionFunction N μc μ).deriv]
  have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast N.succ_ne_zero
  push_cast
  field_simp

/-- **The third sum** is the quark number density for all `μ`, not only for `μ > μ_c`. -/
theorem quarkDensity_eq_sumHigh {Nf : ℕ} (hNf : 1 ≤ Nf) (μc μ : ℝ) :
    quarkDensity Nf μc μ = sumHigh Nf μc μ := by
  obtain ⟨N, rfl⟩ : ∃ N, Nf = N + 1 := ⟨Nf - 1, by omega⟩
  obtain ⟨r, hr, hZ⟩ := partitionFunction_pos (N + 1) μc μ
  have hZ0 : partitionFunction (N + 1) μc μ ≠ 0 := by rw [hZ]; exact_mod_cast hr.ne'
  rw [quarkDensity_eq, ← highNumerator, sumHigh, add_div, mul_div_assoc, div_self hZ0, mul_one,
    mul_div_assoc, sum_div]
  simp only [mul_div_assoc]
  rfl

/-- **The first sum** is the quark number density for all `μ`, not only for `μ < - μ_c`. -/
theorem quarkDensity_eq_sumLow {Nf : ℕ} (hNf : 1 ≤ Nf) (μc μ : ℝ) :
    quarkDensity Nf μc μ = sumLow Nf μc μ := by
  obtain ⟨N, rfl⟩ : ∃ N, Nf = N + 1 := ⟨Nf - 1, by omega⟩
  obtain ⟨r, hr, hZ⟩ := partitionFunction_pos (N + 1) μc μ
  have hZ0 : partitionFunction (N + 1) μc μ ≠ 0 := by rw [hZ]; exact_mod_cast hr.ne'
  rw [quarkDensity_eq, ← lowNumerator, sumLow, sub_div, mul_div_assoc, div_self hZ0, mul_one,
    mul_div_assoc, sum_div]
  simp only [mul_div_assoc]
  rfl

/-- **The second sum** is the quark number density for all `μ`, not only for `- μ_c < μ < μ_c`. -/
theorem quarkDensity_eq_sumMiddle {Nf : ℕ} (hNf : 1 ≤ Nf) (μc μ : ℝ) :
    quarkDensity Nf μc μ = sumMiddle Nf μc μ := by
  obtain ⟨N, rfl⟩ : ∃ N, Nf = N + 1 := ⟨Nf - 1, by omega⟩
  rw [quarkDensity_eq, ← middleNumerator, sumMiddle, sum_div]
  simp only [mul_div_assoc, sub_div]
  rfl

/-- **The conjecture of arXiv:1307.1416, Appendix `app:nP`**: the three finite sums are identical
over the complete range of `μ`, for every number of flavors. -/
theorem sums_identical {Nf : ℕ} (hNf : 1 ≤ Nf) (μc μ : ℝ) :
    sumLow Nf μc μ = sumMiddle Nf μc μ ∧ sumMiddle Nf μc μ = sumHigh Nf μc μ := by
  rw [← quarkDensity_eq_sumLow hNf, ← quarkDensity_eq_sumMiddle hNf, ← quarkDensity_eq_sumHigh hNf]
  exact ⟨rfl, rfl⟩

/-- The symmetric form of the density, the last equation but one of Appendix `app:nP`. -/
theorem quarkDensity_eq_symmetric {Nf : ℕ} (hNf : 1 ≤ Nf) (μc μ : ℝ) : quarkDensity Nf μc μ =
    ∑ ω ∈ Icc 1 (2 * Nf + 3), (-1) ^ ω * Real.cosh (ω * μc) *
      (Real.exp (-(ω * μ)) * loopAverage Nf μc μ (-ω) -
        Real.exp (ω * μ) * loopAverage Nf μc μ ω) := by
  have h1 := quarkDensity_eq_sumLow hNf μc μ
  have h2 := quarkDensity_eq_sumHigh hNf μc μ
  rw [sumLow] at h1
  rw [sumHigh] at h2
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc]
  linear_combination (h1 + h2) / 2

end LGT.Euclidean.WindingSums
