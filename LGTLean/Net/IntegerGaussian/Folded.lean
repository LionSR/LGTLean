/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Fourier

/-!
# The image of a squared Fourier series under doubling on the torus

Let `T = (ℝ/ℤ)^ι` be the torus with probability Haar measure, `ι` finite, let `c : ℤ^ι → ℂ` be
absolutely summable, and let `v = amplitude c = ∑_k c_k exp (2πi k·x)`. We consider the image of
the measure `|v(x)|² dx` under the map `x ↦ 2x`. Its Fourier coefficients are

`∫ exp (2πi l·(2x)) |v(x)|² dx = ∑_k c_{k-2l} conj c_k`.

If for every `l` the right side equals `t a_l`, with a real `t` and real absolutely summable
numbers `a_l`, then the image measure has the density `t p`, where `p = ∑_l a_l exp (2πi l·x)`.
This property of `v`, `p` and `t` is called `HasDoubledDensity v p t`. If it holds, the image of
`|v(x + y)|² dx` under doubling has the density `t p(x + 2y)`.

## Main definitions

* `ManyBody.IntegerGaussian.doubled`: integration of `F(2x)` against `|v(x)|²`.
* `ManyBody.IntegerGaussian.HasDoubledDensity`: the image measure has density `t p`.

## Main results

* `ManyBody.IntegerGaussian.hasDensity_of_even`: the criterion by Fourier coefficients.
* `ManyBody.IntegerGaussian.HasDoubledDensity.translate`: the effect of a translation.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The functional `F ↦ ∫ F(2x) |v(x)|² dx` on the continuous functions on the torus. -/
def doubled (v : C(UnitAddTorus ι, ℂ)) : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
  let D : C(UnitAddTorus ι, UnitAddTorus ι) := ⟨fun x ↦ x + x, by fun_prop⟩
  (pairing v).comp ((ContinuousLinearMap.mul ℂ _ v).comp (ContinuousMap.compCLM ℂ ℂ D))

theorem doubled_apply (v F : C(UnitAddTorus ι, ℂ)) :
    doubled v F = ∫ x, F (x + x) * (‖v x‖ ^ 2 : ℝ) ∂torusMeasure ι := by
  change pairing v (v * F.comp ⟨fun x ↦ x + x, _⟩) = _
  rw [pairing_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

variable {c : (ι → ℤ) → ℂ}

/-- For absolutely summable `c`, the integral of `exp (2πi l·(2x))` against `|amplitude c|²` is
`∑_k c_{k-2l} conj c_k`. -/
theorem doubled_char (hc : Summable c) (l : ι → ℤ) :
    doubled (amplitude c) (mFourier l) =
      ∑' k, c (k - (l + l)) * conj (c k) := by
  rw [← pairing_char_weight hc]
  have h : (mFourier l).comp
      (⟨fun x ↦ x + x, by fun_prop⟩ : C(UnitAddTorus ι, UnitAddTorus ι)) =
      mFourier (l + l) := by
    ext x
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, char_add, mFourier_add]
  simp only [doubled, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  change pairing _ (_ * (mFourier l).comp _) = _
  rw [h, mul_comm]

/-- If `∑_k c_{k-2l} conj c_k = t a_l` for every `l`, the functional `doubled (amplitude c)` is
`t` times the integration against the Fourier series with coefficients `a`. -/
theorem doubled_of_even {t : ℝ} {a : (ι → ℤ) → ℝ}
    (hc : Summable c) (ha : Summable a)
    (he : ∀ l, ∑' k, c (k - (l + l)) * conj (c k) = (t : ℂ) * (a l : ℂ)) :
    doubled (amplitude c) = (t : ℂ) • pairing (amplitude fun k ↦ (a k : ℂ)) := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top)
  rintro _ ⟨l, rfl⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, doubled_char hc, he,
    pairing_right_char, pairing_amplitude_char (Complex.summable_ofReal.mpr ha),
    Complex.conj_ofReal]

/-- The image of the measure `|v(x)|² dx` under `x ↦ 2x` has the density `t p`:
`∫ F(2x) |v(x)|² dx = t ∫ F p` for every continuous real function `F`. -/
def HasDoubledDensity (v : C(UnitAddTorus ι, ℂ)) (p : UnitAddTorus ι → ℝ) (t : ℝ) : Prop :=
  ∀ F : UnitAddTorus ι → ℝ, Continuous F →
    (∫ x, F (x + x) * ‖v x‖ ^ 2 ∂torusMeasure ι) =
      t * ∫ x, F x * p x ∂torusMeasure ι

/-- Let `c` and `a` be absolutely summable with `∑_k c_{k-2l} conj c_k = t a_l` for every `l`, and
let the Fourier series with coefficients `a` be a real function `p`. Then the image of
`|amplitude c|²` under doubling has the density `t p`. -/
theorem hasDensity_of_even {t : ℝ} {a : (ι → ℤ) → ℝ}
    (hc : Summable c) (ha : Summable a)
    (he : ∀ l, ∑' k, c (k - (l + l)) * conj (c k) = (t : ℂ) * (a l : ℂ))
    {p : UnitAddTorus ι → ℝ}
    (hp : ∀ x, amplitude (fun k ↦ (a k : ℂ)) x = (p x : ℂ)) :
    HasDoubledDensity (amplitude c) p t := by
  intro F hF
  let G : C(UnitAddTorus ι, ℂ) := ⟨fun x ↦ (F x : ℂ), by fun_prop⟩
  have h := DFunLike.congr_fun (doubled_of_even hc ha he) G
  simp only [doubled_apply, smul_apply, smul_eq_mul, pairing_apply, hp,
    Complex.conj_ofReal, G, ContinuousMap.coe_mk, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_inj] at h
  exact h

/-- If the image of `|v|²` under doubling has the density `t p`, the image of `|v(· + y)|²` has
the density `t p(· + 2y)`. -/
theorem HasDoubledDensity.translate {v : C(UnitAddTorus ι, ℂ)} {p : UnitAddTorus ι → ℝ}
    {t : ℝ} (h : HasDoubledDensity v p t) (y : UnitAddTorus ι)
    (F : UnitAddTorus ι → ℝ) (hF : Continuous F) :
    (∫ x, F (x + x) * ‖v (x + y)‖ ^ 2 ∂torusMeasure ι) =
      t * ∫ x, F x * p (x + (y + y)) ∂torusMeasure ι := by
  have hh := h (fun x ↦ F (x - (y + y))) (by fun_prop)
  rw [← integral_add_right_eq_self (μ := torusMeasure ι) _ y,
    ← integral_add_right_eq_self (μ := torusMeasure ι) (fun x ↦ F (x - (y + y)) * p x)
      (y + y)] at hh
  simpa only [add_sub_cancel_right, show ∀ x : UnitAddTorus ι,
    x + y + (x + y) - (y + y) = x + x from fun x ↦ by abel] using hh

end ManyBody.IntegerGaussian
