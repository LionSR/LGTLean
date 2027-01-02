/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Fourier

/-!
# Doubling a Fourier observation

The pushforward by multiplication by two depends only on the even
correlations of the sequence of amplitudes. This gives a variational
bound on the overlap of a Fourier amplitude with its translate.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Integration at the doubled argument against the squared amplitude. -/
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

/-- The density of the image of the squared amplitude under doubling. -/
def HasDoubledDensity (v : C(UnitAddTorus ι, ℂ)) (p : UnitAddTorus ι → ℝ) (t : ℝ) : Prop :=
  ∀ F : UnitAddTorus ι → ℝ, Continuous F →
    (∫ x, F (x + x) * ‖v x‖ ^ 2 ∂torusMeasure ι) =
      t * ∫ x, F x * p x ∂torusMeasure ι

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
