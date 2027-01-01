/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PauliLie
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Variance
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The variance of the derivative of a cost function for circuits of Pauli rotations

A circuit is a sequence of rotations `exp (-i θ P / 2)` with Pauli strings `P` and independent
angles `θ`, uniformly distributed on `[0, 2 π]` (`ManyBody.pauliRot_eq_exp`,
`ManyBody.anglesMeasure`). For a state `ψ` and an observable `H`, a real
combination of Pauli strings, the cost is `⟨U ψ, H U ψ⟩`.

The conjugation of an operator with one rotation is `A₀ + cos θ A₁ + sin θ A₂`
(`ManyBody.conj_pauliRot`). So the cost is a combination of products of the functions `1`, `cos`,
`sin` of the angles, which are orthogonal, and the variance of a derivative is a sum of squares
(`ManyBody.integral_sq_trig`). One of these squares gives the lower bound
`ManyBody.variance_deriv_cost_ge`:

`Var (∂ₖ cost) ≥ 2 ^ (-a) * (∑ hᵢ ⟨ψ, Qᵢ ψ⟩) ^ 2`

for every string `Q` that anticommutes with the generator of the gate `k`. Here `a` is the number of
gates that anticommute with `Q`, and the sum is over the strings `Qᵢ` of `H` that commute with the
same gates as `Q`.

The expansion in Pauli paths and their orthogonality for uniform angles are known: see
arXiv:2511.13408v3 (`SM/SM.tex`, line 344), where the variance of the derivative is given as a sum
over the paths. The file mentions no gauge theory and is to be moved to QICLean.
-/

open Matrix ManyBody.PauliVector MeasureTheory ProbabilityTheory

noncomputable section

namespace ManyBody

/-! ### Trigonometric polynomials -/

/-- The uniform distribution of an angle on `[0, 2 π]`. -/
def angleMeasure : Measure ℝ := volume[|Set.Ioc 0 (2 * Real.pi)]

theorem volume_Ioc_two_pi : volume (Set.Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Ioc, sub_zero]

instance : IsProbabilityMeasure angleMeasure :=
  cond_isProbabilityMeasure_of_finite
    (by rw [volume_Ioc_two_pi, Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.two_pi_pos)
    (by rw [volume_Ioc_two_pi]; exact ENNReal.ofReal_ne_top)

theorem integral_angleMeasure (f : ℝ → ℝ) :
    ∫ t, f t ∂angleMeasure = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [angleMeasure, ProbabilityTheory.cond, integral_smul_measure, volume_Ioc_two_pi,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

/-- The functions `1`, `cos`, `sin`. -/
def trig (β : Fin 3) (t : ℝ) : ℝ := ![1, Real.cos t, Real.sin t] β

/-- Their derivatives. -/
def trig' (β : Fin 3) (t : ℝ) : ℝ := ![0, -Real.sin t, Real.cos t] β

/-- The mean of the squares. -/
def trigNorm (β : Fin 3) : ℝ := ![1, 1 / 2, 1 / 2] β

/-- The mean of the squares of the derivatives. -/
def trigNorm' (β : Fin 3) : ℝ := ![0, 1 / 2, 1 / 2] β

theorem hasDerivAt_trig (β : Fin 3) (t : ℝ) : HasDerivAt (trig β) (trig' β t) t := by
  fin_cases β
  · exact hasDerivAt_const t (1 : ℝ)
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

theorem continuous_trig (β : Fin 3) : Continuous (trig β) := by
  fin_cases β
  · exact continuous_const
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem continuous_trig' (β : Fin 3) : Continuous (trig' β) := by
  fin_cases β
  · exact continuous_const
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

theorem integral_trig_mul (β γ : Fin 3) :
    ∫ t, trig β t * trig γ t ∂angleMeasure = if β = γ then trigNorm β else 0 := by
  have hpi := Real.pi_ne_zero
  rw [integral_angleMeasure]
  fin_cases β <;> fin_cases γ <;> simp [trig, trigNorm, ← pow_two] <;> field_simp;
    simp [mul_comm (Real.cos _)]

theorem integral_trig'_mul (β γ : Fin 3) :
    ∫ t, trig' β t * trig' γ t ∂angleMeasure = if β = γ then trigNorm' β else 0 := by
  have hpi := Real.pi_ne_zero
  rw [integral_angleMeasure]
  fin_cases β <;> fin_cases γ <;> simp [trig', trigNorm', ← pow_two] <;> field_simp;
    simp [mul_comm (Real.cos _)]

theorem integral_trig' (β : Fin 3) : ∫ t, trig' β t ∂angleMeasure = 0 := by
  rw [integral_angleMeasure]
  fin_cases β <;> simp [trig']

/-- The distribution of `K` independent uniform angles. -/
abbrev anglesMeasure (K : ℕ) : Measure (Fin K → ℝ) := Measure.pi fun _ ↦ angleMeasure

theorem ae_mem_Ioc : ∀ᵐ t ∂angleMeasure, t ∈ Set.Ioc 0 (2 * Real.pi) :=
  ae_cond_mem measurableSet_Ioc

theorem integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Integrable f angleMeasure := by
  rw [angleMeasure, ProbabilityTheory.cond]
  refine Integrable.smul_measure ?_ ?_
  · exact (hf.integrableOn_Icc (a := 0) (b := 2 * Real.pi)).mono_set Set.Ioc_subset_Icc_self
  · rw [volume_Ioc_two_pi, Ne, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    exact Real.two_pi_pos

/-- **Parseval**: products of orthogonal functions of independent angles are orthogonal. -/
theorem integral_sq_sum {K : ℕ} (w : Fin K → Fin 3 → ℝ → ℝ) (N : Fin K → Fin 3 → ℝ)
    (hw : ∀ j β, Continuous (w j β))
    (hN : ∀ j β γ, ∫ t, w j β t * w j γ t ∂angleMeasure = if β = γ then N j β else 0)
    (a : (Fin K → Fin 3) → ℝ) :
    ∫ θ, (∑ e, a e * ∏ j, w j (e j) (θ j)) ^ 2 ∂anglesMeasure K =
      ∑ e, a e ^ 2 * ∏ j, N j (e j) := by
  have h1 : ∀ θ : Fin K → ℝ, (∑ e, a e * ∏ j, w j (e j) (θ j)) ^ 2 =
      ∑ e, ∑ e', a e * a e' * ∏ j, (w j (e j) (θ j) * w j (e' j) (θ j)) := by
    intro θ
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finset.prod_mul_distrib]; ring
  have hi : ∀ e e' : Fin K → Fin 3, Integrable
      (fun θ : Fin K → ℝ ↦ a e * a e' * ∏ j, (w j (e j) (θ j) * w j (e' j) (θ j)))
      (anglesMeasure K) := fun e e' ↦
    (Integrable.fintype_prod (f := fun j t ↦ w j (e j) t * w j (e' j) t) fun j ↦
      integrable_of_continuous ((hw j (e j)).mul (hw j (e' j)))).const_mul _
  simp only [h1]
  rw [integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun e' _ ↦ hi e e']
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum _ fun e' _ ↦ hi e e', Finset.sum_eq_single e]
  · rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun j t ↦ w j (e j) t * w j (e j) t)]
    simp only [hN, ite_true]
    ring
  · intro e' _ hne
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun j t ↦ w j (e j) t * w j (e' j) t)]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [hN, ite_eq_right hj]
  · simp

/-- The derivative of a trigonometric polynomial. -/
theorem hasDerivAt_trigSum {K : ℕ} (a : (Fin K → Fin 3) → ℝ) (k : Fin K) (θ : Fin K → ℝ) :
    HasDerivAt (fun t ↦ ∑ e, a e * ∏ j, trig (e j) (Function.update θ k t j))
      (∑ e, a e * ∏ j, (if j = k then trig' (e j) (θ j) else trig (e j) (θ j))) (θ k) := by
  refine HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.const_mul _ ?_
  have h1 : ∀ t, ∏ j, trig (e j) (Function.update θ k t j) =
      trig (e k) t * ∏ j ∈ Finset.univ.erase k, trig (e j) (θ j) := by
    intro t
    refine (Finset.mul_prod_erase Finset.univ (fun j ↦ trig (e j) (Function.update θ k t j))
      (Finset.mem_univ k)).symm.trans ?_
    simp only [Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∏ j, (if j = k then trig' (e j) (θ j) else trig (e j) (θ j)) =
      trig' (e k) (θ k) * ∏ j ∈ Finset.univ.erase k, trig (e j) (θ j) := by
    refine (Finset.mul_prod_erase Finset.univ
      (fun j ↦ if j = k then trig' (e j) (θ j) else trig (e j) (θ j))
      (Finset.mem_univ k)).symm.trans ?_
    simp only [ite_true]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj))
  simp only [h1, h2]
  exact (hasDerivAt_trig (e k) (θ k)).mul_const _

/-- **The variance of a derivative of a trigonometric polynomial** in independent uniform angles is
a sum of squares. -/
theorem integral_sq_trig {K : ℕ} (a : (Fin K → Fin 3) → ℝ) (k : Fin K) :
    Var[fun θ ↦ deriv (fun t ↦ ∑ e, a e * ∏ j, trig (e j) (Function.update θ k t j)) (θ k);
      anglesMeasure K] =
      ∑ e, a e ^ 2 * ∏ j, (if j = k then trigNorm' (e j) else trigNorm (e j)) := by
  let w : Fin K → Fin 3 → ℝ → ℝ := fun j ↦ if j = k then trig' else trig
  have hw : ∀ j β, Continuous (w j β) := by
    intro j β
    by_cases h : j = k
    · simp only [w, h, ite_true]; exact continuous_trig' β
    · simp only [w, h, ite_false]; exact continuous_trig β
  have hd : (fun θ : Fin K → ℝ ↦
      deriv (fun t ↦ ∑ e, a e * ∏ j, trig (e j) (Function.update θ k t j)) (θ k)) =
      fun θ ↦ ∑ e, a e * ∏ j, w j (e j) (θ j) := by
    funext θ
    rw [(hasDerivAt_trigSum a k θ).deriv]
    refine Finset.sum_congr rfl fun e _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    by_cases h : j = k <;> simp [w, h]
  have hc : Continuous fun θ : Fin K → ℝ ↦ ∑ e, a e * ∏ j, w j (e j) (θ j) :=
    continuous_finsetSum _ fun e _ ↦ continuous_const.mul
      (show Continuous fun θ : Fin K → ℝ ↦ ∏ j, w j (e j) (θ j) from
        continuous_finsetProd _ fun j _ ↦ (hw j (e j)).comp (continuous_apply j))
  rw [hd, variance_of_integral_eq_zero hc.measurable.aemeasurable]
  · rw [integral_sq_sum w (fun j β ↦ if j = k then trigNorm' β else trigNorm β) hw]
    intro j β γ
    by_cases h : j = k
    · simp only [w, h, ite_true]; exact integral_trig'_mul β γ
    · simp only [w, h, ite_false]; exact integral_trig_mul β γ
  · rw [integral_finsetSum _ fun e _ ↦ (Integrable.fintype_prod (f := fun j t ↦ w j (e j) t)
      fun j ↦ integrable_of_continuous (hw j (e j))).const_mul _]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun j t ↦ w j (e j) t),
      Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    simp only [w, ite_true]
    exact integral_trig' _

/-! ### Circuits -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The rotation** `exp (-i t P / 2) = cos (t / 2) - i sin (t / 2) P` around the Pauli string `P`
of `v`. -/
def pauliRot (v : PauliVector J) (t : ℝ) : Matrix (J → ZMod 2) (J → ZMod 2) ℂ :=
  (Real.cos (t / 2) : ℂ) • (1 : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) -
    (Complex.I * (Real.sin (t / 2) : ℂ)) • pauliString v

open scoped Matrix.Norms.Operator in
/-- The rotation is the exponential `exp (-i t P / 2)`. -/
theorem pauliRot_eq_exp (v : PauliVector J) (t : ℝ) :
    pauliRot v t = NormedSpace.exp (t • ((-Complex.I / 2) • pauliString v)) := by
  set A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ := (-Complex.I / 2) • pauliString v with hA
  have hR : ∀ s : ℝ, HasDerivAt (pauliRot v) (A * pauliRot v s) s := by
    intro s
    have hid : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
    have hc : HasDerivAt (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ))
        ((-Real.sin (s / 2) * (1 / 2) : ℝ) : ℂ) s := hid.cos.ofReal_comp
    have hs : HasDerivAt (fun x : ℝ ↦ (Real.sin (x / 2) : ℂ))
        ((Real.cos (s / 2) * (1 / 2) : ℝ) : ℂ) s := hid.sin.ofReal_comp
    have h := (hc.smul_const (1 : Matrix (J → ZMod 2) (J → ZMod 2) ℂ)).sub
      ((hs.const_mul Complex.I).smul_const (pauliString v))
    refine h.congr_deriv ?_
    rw [hA, pauliRot, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, pauliString_mul_self]
    push_cast
    have hI : Complex.I * Complex.sin (s / 2 : ℂ) * (-Complex.I / 2) =
        Complex.sin (s / 2 : ℂ) / 2 := by
      linear_combination (-Complex.sin (s / 2 : ℂ) / 2) * Complex.I_mul_I
    rw [smul_smul _ (-Complex.I / 2) (1 : Matrix (J → ZMod 2) (J → ZMod 2) ℂ), hI]
    module
  have hE : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • (-A)) * pauliRot v x) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s).mul (hR s)
    refine h.congr_deriv ?_
    rw [← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0
  have h0 : pauliRot v 0 = 1 := by simp [pauliRot]
  simp only [zero_smul, NormedSpace.exp_zero, h0, mul_one] at h1
  have h2 : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [smul_neg]
    refine (NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (t • A)))).symm.trans ?_
    rw [add_neg_cancel, NormedSpace.exp_zero]
  calc pauliRot v t = NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) * pauliRot v t := by
        rw [h2, Matrix.one_mul]
    _ = NormedSpace.exp (t • A) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- The operators `A₀, A₁, A₂` in the conjugation `A₀ + cos t A₁ + sin t A₂` of `A` with a
rotation. -/
def rotCoef (v : PauliVector J) (β : Fin 3) :
    Matrix (J → ZMod 2) (J → ZMod 2) ℂ →ₗ[ℂ] Matrix (J → ZMod 2) (J → ZMod 2) ℂ where
  toFun A := ![(1 / 2 : ℂ) • (A + pauliString v * A * pauliString v),
    (1 / 2 : ℂ) • (A - pauliString v * A * pauliString v),
    (Complex.I / 2) • (pauliString v * A - A * pauliString v)] β
  map_add' A B := by
    fin_cases β <;> simp [Matrix.mul_add, Matrix.add_mul] <;> module
  map_smul' c A := by
    fin_cases β <;> simp <;> module

theorem conj_pauliRot (v : PauliVector J) (t : ℝ) (A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    (pauliRot v t)ᴴ * A * pauliRot v t = ∑ β, (trig β t : ℂ) • rotCoef v β A := by
  have h1 : (pauliRot v t)ᴴ = (Real.cos (t / 2) : ℂ) • (1 : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) +
      (Complex.I * (Real.sin (t / 2) : ℂ)) • pauliString v := by
    rw [pauliRot, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      conjTranspose_pauliString, Matrix.conjTranspose_one]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    module
  have hc : (Real.cos t : ℂ) = 2 * (Real.cos (t / 2) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero] at h
    rw [h]; push_cast; ring
  have hs : (Real.sin t : ℂ) = 2 * (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) := by
    have h := Real.sin_two_mul (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero] at h
    rw [h]; push_cast; ring
  have hsc : (Real.sin (t / 2) : ℂ) ^ 2 = 1 - (Real.cos (t / 2) : ℂ) ^ 2 := by
    have h := Real.sin_sq (t / 2)
    exact_mod_cast h
  rw [h1, pauliRot, Fin.sum_univ_three]
  simp only [trig, rotCoef, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hc, hs, Complex.ofReal_one]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_add, smul_smul]
  have h2 : Complex.I * (Real.sin (t / 2) : ℂ) * (Complex.I * (Real.sin (t / 2) : ℂ)) =
      (Real.cos (t / 2) : ℂ) ^ 2 - 1 := by
    linear_combination (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_mul_I - hsc
  rw [h2]
  module

/-- **The unitary of a circuit**: the product of the rotations, the gate `0` acting first. -/
def circuitUnitary : ∀ {K : ℕ}, (Fin K → PauliVector J) → (Fin K → ℝ) →
    Matrix (J → ZMod 2) (J → ZMod 2) ℂ
  | 0, _, _ => 1
  | _ + 1, g, θ => circuitUnitary (Fin.tail g) (Fin.tail θ) * pauliRot (g 0) (θ 0)

/-- The coefficient of a product of the functions `1`, `cos`, `sin` in the conjugation. -/
def circuitCoef : ∀ {K : ℕ}, (Fin K → PauliVector J) → (Fin K → Fin 3) →
    (Matrix (J → ZMod 2) (J → ZMod 2) ℂ →ₗ[ℂ] Matrix (J → ZMod 2) (J → ZMod 2) ℂ)
  | 0, _, _ => LinearMap.id
  | _ + 1, g, e => rotCoef (g 0) (e 0) ∘ₗ circuitCoef (Fin.tail g) (Fin.tail e)

theorem conj_circuitUnitary {K : ℕ} (g : Fin K → PauliVector J) (θ : Fin K → ℝ)
    (A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    (circuitUnitary g θ)ᴴ * A * circuitUnitary g θ =
      ∑ e, ((∏ j, trig (e j) (θ j) : ℝ) : ℂ) • circuitCoef g e A := by
  induction K with
  | zero => simp [circuitUnitary, circuitCoef]
  | succ K ih =>
    have h1 : (circuitUnitary g θ)ᴴ * A * circuitUnitary g θ =
        (pauliRot (g 0) (θ 0))ᴴ * ((circuitUnitary (Fin.tail g) (Fin.tail θ))ᴴ * A *
          circuitUnitary (Fin.tail g) (Fin.tail θ)) * pauliRot (g 0) (θ 0) := by
      rw [circuitUnitary, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, ih, conj_pauliRot, ← (Fin.consEquiv fun _ ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_smul, Fin.prod_univ_succ]
    simp [circuitCoef, Fin.consEquiv, Fin.tail_def]

/-- **The cost** `⟨U ψ, H U ψ⟩` of a circuit. -/
def cost (ψ : (J → ZMod 2) → ℂ) (H : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) {K : ℕ}
    (g : Fin K → PauliVector J) (θ : Fin K → ℝ) : ℝ :=
  (star (circuitUnitary g θ *ᵥ ψ) ⬝ᵥ (H *ᵥ (circuitUnitary g θ *ᵥ ψ))).re

/-- The expectation value of an operator. -/
def expect (ψ : (J → ZMod 2) → ℂ) (A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) : ℝ :=
  (star ψ ⬝ᵥ (A *ᵥ ψ)).re

theorem expect_sum (ψ : (J → ZMod 2) → ℂ) {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (A : ι → Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    expect ψ (∑ i ∈ S, (c i : ℂ) • A i) = ∑ i ∈ S, c i * expect ψ (A i) := by
  simp only [expect]
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem cost_eq_sum (ψ : (J → ZMod 2) → ℂ) (H : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) {K : ℕ}
    (g : Fin K → PauliVector J) (θ : Fin K → ℝ) :
    cost ψ H g θ = ∑ e, expect ψ (circuitCoef g e H) * ∏ j, trig (e j) (θ j) := by
  have h1 : cost ψ H g θ =
      expect ψ ((circuitUnitary g θ)ᴴ * H * circuitUnitary g θ) := by
    rw [cost, expect, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, conj_circuitUnitary, expect_sum]
  exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-! ### One path -/

/-- The path on which the string `q` never changes: `cos` for the gates that anticommute with `q`,
and `1` for the others. -/
def stayPath {K : ℕ} (g : Fin K → PauliVector J) (q : PauliVector J) (j : Fin K) : Fin 3 :=
  if (form J).B q (g j) = 1 then 1 else 0

theorem rotCoef_pauliString (v q p : PauliVector J) :
    rotCoef v (if (form J).B q v = 1 then 1 else 0) (pauliString p) =
      if (form J).B p v = (form J).B q v then pauliString p else 0 := by
  have h : pauliString v * pauliString p * pauliString v =
      sign ((form J).B p v) • pauliString p := by
    rw [pauliString_comm p v, Matrix.smul_mul, Matrix.mul_assoc, pauliString_mul_self,
      Matrix.mul_one]
  rcases Hypercube.zmod_two_eq_zero_or_one ((form J).B q v) with h1 | h1 <;>
    rcases Hypercube.zmod_two_eq_zero_or_one ((form J).B p v) with h2 | h2 <;>
      simp [rotCoef, h, h1, h2, sign_zero, sign_one] <;> module

theorem circuitCoef_stayPath {K : ℕ} (g : Fin K → PauliVector J) (q p : PauliVector J) :
    circuitCoef g (stayPath g q) (pauliString p) =
      if ∀ j, (form J).B p (g j) = (form J).B q (g j) then pauliString p else 0 := by
  induction K with
  | zero => simp [circuitCoef]
  | succ K ih =>
    have h1 : Fin.tail (stayPath g q) = stayPath (Fin.tail g) q := rfl
    rw [circuitCoef, LinearMap.comp_apply, h1, ih, stayPath]
    simp only [Fin.forall_fin_succ]
    by_cases h2 : ∀ j, (form J).B p (Fin.tail g j) = (form J).B q (Fin.tail g j)
    · rw [ite_eq_left h2, rotCoef_pauliString]
      have h3 : ∀ j : Fin K, (form J).B p (g j.succ) = (form J).B q (g j.succ) := h2
      simp only [h3, implies_true, and_true]
    · rw [ite_eq_right h2, map_zero, ite_eq_right fun h ↦ h2 h.2]

/-- **The lower bound from one path.** For a circuit of rotations around Pauli strings with
independent uniform angles, an observable `∑ hᵢ Pᵢ` and a string `q` that anticommutes with the
generator of the gate `k`, the variance of the derivative of the cost with respect to the angle `k`
is at least `(1 / 2) ^ a * (∑ hᵢ ⟨Pᵢ⟩) ^ 2`, where `a` is the number of gates that anticommute with
`q` and the sum is over the strings that anticommute with the same gates as `q`. -/
theorem variance_deriv_cost_ge (ψ : (J → ZMod 2) → ℂ) {ι : Type*} [Fintype ι] (h : ι → ℝ)
    (p : ι → PauliVector J) {K : ℕ} (g : Fin K → PauliVector J) (k : Fin K) (q : PauliVector J)
    (hq : (form J).B q (g k) = 1) :
    (1 / 2 : ℝ) ^ (Finset.univ.filter fun j ↦ (form J).B q (g j) = 1).card *
        (∑ i, if ∀ j, (form J).B (p i) (g j) = (form J).B q (g j)
          then h i * expect ψ (pauliString (p i)) else 0) ^ 2 ≤
      Var[fun θ ↦ deriv (fun t ↦ cost ψ (∑ i, (h i : ℂ) • pauliString (p i)) g
        (Function.update θ k t)) (θ k); anglesMeasure K] := by
  simp only [cost_eq_sum]
  rw [integral_sq_trig]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e ↦
    expect ψ (circuitCoef g e (∑ i, (h i : ℂ) • pauliString (p i))) ^ 2 *
      ∏ j, (if j = k then trigNorm' (e j) else trigNorm (e j))) (fun e _ ↦ ?_)
    (Finset.mem_univ (stayPath g q)))
  · have h1 : expect ψ (circuitCoef g (stayPath g q) (∑ i, (h i : ℂ) • pauliString (p i))) =
        ∑ i, if ∀ j, (form J).B (p i) (g j) = (form J).B q (g j)
          then h i * expect ψ (pauliString (p i)) else 0 := by
      rw [map_sum]
      simp only [map_smul, circuitCoef_stayPath]
      rw [expect_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rfl
      · simp [expect]
    have h2 : ∏ j, (if j = k then trigNorm' (stayPath g q j) else trigNorm (stayPath g q j)) =
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun j ↦ (form J).B q (g j) = 1).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : (form J).B q (g j) = 1
      · simp [stayPath, hj, trigNorm, trigNorm']
      · have hjk : j ≠ k := by rintro rfl; exact hj hq
        simp [stayPath, hj, hjk, trigNorm]
    rw [h1, h2, mul_comm]
  · refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
    have h3 : ∀ β, 0 ≤ trigNorm β ∧ 0 ≤ trigNorm' β := by
      intro β; fin_cases β <;> simp [trigNorm, trigNorm']
    split_ifs
    exacts [(h3 _).2, (h3 _).1]

/-! ### Layers -/

omit [Fintype J] [DecidableEq J] in
theorem card_filter_get {G : Type*} (l : List G) (P : G → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin l.length ↦ P (l.get j)).card = l.countP (fun x ↦ P x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    refine (Fin.card_filter_univ_succ fun j : Fin (l.length + 1) ↦ P ((a :: l).get j)).trans ?_
    rw [List.countP_cons]
    have h : (Finset.univ.filter fun j : Fin l.length ↦ P ((a :: l).get j.succ)).card =
        l.countP (fun x ↦ P x) := ih
    rw [h, List.get_cons_zero]
    by_cases ha : P a <;> simp [ha]

/-- **The lower bound for a circuit of layers.** Every layer contains each gate of `G` once, in any
order, and different layers may have different orders. The string `q` is a term of the observable
that is distinguished from the other terms by its commutation with the gates, and anticommutes with
`n` gates of a layer. -/
theorem variance_layers_ge (ψ : (J → ZMod 2) → ℂ) {ι : Type*} [Fintype ι] (h : ι → ℝ)
    (p : ι → PauliVector J) {G : Type*} [Fintype G] (gen : G → PauliVector J)
    (layers : List (List G)) (hl : ∀ l ∈ layers, l.Nodup ∧ ∀ x, x ∈ l)
    (k : Fin layers.flatten.length) (i₀ : ι)
    (hq : (form J).B (p i₀) (gen (layers.flatten.get k)) = 1)
    (hi : ∀ i ≠ i₀, ∃ x, (form J).B (p i) (gen x) ≠ (form J).B (p i₀) (gen x)) {n : ℕ}
    (hn : (Finset.univ.filter fun x ↦ (form J).B (p i₀) (gen x) = 1).card = n) :
    (1 / 2 : ℝ) ^ (n * layers.length) * (h i₀ * expect ψ (pauliString (p i₀))) ^ 2 ≤
      Var[fun θ ↦ deriv (fun t ↦ cost ψ (∑ i, (h i : ℂ) • pauliString (p i))
        (fun j ↦ gen (layers.flatten.get j)) (Function.update θ k t)) (θ k);
        anglesMeasure layers.flatten.length] := by
  classical
  refine le_trans (le_of_eq ?_) (variance_deriv_cost_ge ψ h p
    (fun j ↦ gen (layers.flatten.get j)) k (p i₀) hq)
  have hmem : ∀ x, x ∈ layers.flatten := by
    intro x
    obtain ⟨l, hl1, -⟩ := List.mem_flatten.1 (List.get_mem layers.flatten k)
    exact List.mem_flatten.2 ⟨l, hl1, (hl l hl1).2 x⟩
  have hcount : ∀ ls : List (List G), (∀ l ∈ ls, l.Nodup ∧ ∀ x, x ∈ l) →
      ls.flatten.countP (fun x ↦ (form J).B (p i₀) (gen x) = 1) = n * ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      intro hls
      have h1 := hls l List.mem_cons_self
      have h2 : l.countP (fun x ↦ (form J).B (p i₀) (gen x) = 1) = n := by
        rw [← hn, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (h1.1.filter _)]
        congr 1
        ext x
        simp [h1.2 x]
      rw [List.flatten_cons, List.countP_append, h2,
        ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'), List.length_cons]
      ring
  rw [card_filter_get layers.flatten fun x ↦ (form J).B (p i₀) (gen x) = 1, hcount layers hl]
  congr 2
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne
    obtain ⟨x, hx⟩ := hi i hne
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hmem x)
    refine (ite_eq_right fun h' ↦ hx ?_).symm ▸ rfl
    have h3 := h' j
    rwa [hj] at h3
  · simp

/-! ### The initial state -/

section Initial

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The initial state**: the state `|σ⟩` on the qubits `V` and the eigenstate `|+⟩` of `X` with
eigenvalue `1` on each of the qubits `E`. -/
def plusState (E : Type*) [Fintype E] (σ : V → ZMod 2) : (V ⊕ E → ZMod 2) → ℂ := fun s ↦
  if (fun v ↦ s (Sum.inl v)) = σ then ((Real.sqrt (2 ^ Fintype.card E))⁻¹ : ℝ) else 0

theorem plusState_norm (σ : V → ZMod 2) : star (plusState E σ) ⬝ᵥ plusState E σ = 1 := by
  have h1 : ∀ s : V ⊕ E → ZMod 2, star (plusState E σ s) * plusState E σ s =
      if (fun v ↦ s (Sum.inl v)) = σ then ((2 : ℂ) ^ Fintype.card E)⁻¹ else 0 := by
    intro s
    rw [plusState]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    · simp
  rw [dotProduct]
  simp only [Pi.star_apply, h1]
  rw [← (Equiv.sumArrowEquivProdArrow V E (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [hτ]) (by simp)]
  simp [ZMod.card]

theorem pauliString_single_pX_mulVec {J : Type*} [Fintype J] [DecidableEq J] (j : J)
    (ψ : (J → ZMod 2) → ℂ) (s : J → ZMod 2) :
    (pauliString (Pi.single j pX) *ᵥ ψ) s = ψ (s + Pi.single j 1) := by
  have h1 : ∀ a b : ZMod 2, a ≠ b + 1 → pauliInt pX a b = 0 := by decide
  have h2 : ∀ a : ZMod 2, pauliInt pX a (a + 1) = 1 := by decide
  have h3 : ∀ a b : ZMod 2, a ≠ b → pauliInt 0 a b = 0 := by decide
  have h4 : ∀ a : ZMod 2, pauliInt 0 a a = 1 := by decide
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (s + Pi.single j 1)]
  · rw [pauliString, Finset.prod_eq_one, one_mul]
    intro i _
    by_cases hi : i = j
    · subst hi
      rw [Pi.single_eq_same, Pi.add_apply, Pi.single_eq_same, pauliMatrix, h2, map_one]
    · rw [Pi.single_eq_of_ne hi, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, pauliMatrix, h4,
        map_one]
  · intro t _ ht
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    rw [pauliString, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, pauliMatrix, h1, map_zero]
      rintro h
      apply hi
      rw [Pi.add_apply, Pi.single_eq_same, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [Pi.single_eq_of_ne hij, pauliMatrix, h3, map_zero]
      rintro h
      apply hi
      rw [Pi.add_apply, Pi.single_eq_of_ne hij, h, add_zero]
  · simp

/-- In the initial state `X` has the value `1` on the qubits of `E`. -/
theorem expect_plusState (σ : V → ZMod 2) (e : E) :
    expect (plusState E σ) (pauliString (Pi.single (Sum.inr e) pX)) = 1 := by
  have h : pauliString (Pi.single (Sum.inr e) pX) *ᵥ plusState E σ = plusState E σ := by
    funext s
    rw [pauliString_single_pX_mulVec, plusState, plusState]
    simp
  rw [expect, h, plusState_norm, Complex.one_re]

end Initial

end ManyBody
