/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Duality
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier amplitudes for integer heights

All coordinates of the torus have period one. The amplitude of a summable
sequence is its Fourier series. Translating the observation multiplies
each coefficient by a character. A product of two amplitudes therefore
has a correlation of sequences as its mean.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate
noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Probability Haar measure on the product of unit circles. -/
abbrev torusMeasure (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ : ι ↦ AddCircle.haarAddCircle)

/-- Reduction modulo one in each coordinate. -/
def reduce (v : ι → ℝ) : UnitAddTorus ι := fun i ↦ (v i : UnitAddCircle)

theorem char_reduce (k : ι → ℤ) (v : ι → ℝ) :
    mFourier k (reduce v) =
       Complex.exp (2 * π * Complex.I * ↑(embed k ⬝ᵥ v)) := by
  simp only [mFourier, ContinuousMap.coe_mk, reduce, AddCircle.fourier_coe_apply,
    Complex.ofReal_one, div_one, dotProduct, Complex.ofReal_sum, Finset.mul_sum,
    Complex.ofReal_mul, embed, Complex.ofReal_intCast, Complex.exp_sum, mul_assoc]

theorem char_add (k : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply,
    Pi.add_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

@[simp] theorem char_norm (k : ι → ℤ) (x : UnitAddTorus ι) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

/-- Pairing with a continuous function against probability Haar measure. -/
def pairing (v : C(UnitAddTorus ι, ℂ)) : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (ContinuousMap.toLp 2 (torusMeasure ι) ℂ v)).comp
    (ContinuousMap.toLp 2 (torusMeasure ι) ℂ)

theorem pairing_apply (v w : C(UnitAddTorus ι, ℂ)) :
    pairing v w = ∫ x, w x * conj (v x) ∂torusMeasure ι :=
  MeasureTheory.ContinuousMap.inner_toLp _ _ _

open scoped Classical in
theorem pairing_char (k l : ι → ℤ) :
    pairing (mFourier k) (mFourier l) = if k = l then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι)) k l

/-- Fourier series with absolutely summable coefficients. -/
def amplitude (c : (ι → ℤ) → ℂ) : C(UnitAddTorus ι, ℂ) :=
  ∑' k, c k • mFourier k

variable {c d : (ι → ℤ) → ℂ}

theorem summable_amplitude (hc : Summable c) :
    Summable fun k ↦ c k • mFourier k := by
  apply Summable.of_norm
  simpa only [norm_smul, mFourier_norm, mul_one] using hc.norm

theorem amplitude_apply (hc : Summable c) (x : UnitAddTorus ι) :
    amplitude c x = ∑' k, c k * mFourier k x := by
  rw [amplitude, tsum_apply (summable_amplitude hc)]
  simp only [smul_apply, smul_eq_mul]

theorem pairing_amplitude_char (hc : Summable c) (k : ι → ℤ) :
    pairing (mFourier k) (amplitude c) = c k := by
  classical
  rw [amplitude, (pairing _).map_tsum (summable_amplitude hc)]
  simp [pairing_char, smul_eq_mul]

theorem pairing_right_char (v : C(UnitAddTorus ι, ℂ)) (k : ι → ℤ) :
    pairing v (mFourier k) = conj (pairing (mFourier k) v) := by
  exact (inner_conj_symm (𝕜 := ℂ)
    (ContinuousMap.toLp 2 (torusMeasure ι) ℂ v)
    (ContinuousMap.toLp 2 (torusMeasure ι) ℂ (mFourier k))).symm

theorem integral_translate_amplitude (hc : Summable c) (y : UnitAddTorus ι) :
    (∫ x, amplitude c (x + y) * conj (amplitude c x) ∂torusMeasure ι) =
        ∑' k, c k * mFourier k y * conj (c k) := by
  let d := fun k ↦ c k * mFourier k y
  have hd : Summable d := Summable.of_norm (by simp [d, hc.norm])
  have he (x : UnitAddTorus ι) : amplitude c (x + y) = amplitude d x := by
    rw [amplitude_apply hc, amplitude_apply hd]
    exact tsum_congr fun k ↦ by rw [char_add]; dsimp [d]; ring
  simp_rw [he]
  rw [← pairing_apply, amplitude.eq_def d, (pairing _).map_tsum (summable_amplitude hd)]
  exact tsum_congr fun k ↦ by
    rw [map_smul, smul_eq_mul, pairing_right_char, pairing_amplitude_char hc]

theorem char_amplitude (hc : Summable c) (l : ι → ℤ) :
    mFourier l * amplitude c =
      amplitude (fun k ↦ c (k - l)) := by
  have hs : Summable fun k ↦ c (k - l) := (Equiv.subRight l).summable_iff.mpr hc
  ext x
  rw [mul_apply, amplitude_apply hc, amplitude_apply hs, ← tsum_mul_left,
    ← (Equiv.addRight l).tsum_eq (fun k ↦ c (k - l) * mFourier k x)]
  exact tsum_congr fun k ↦ by
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mFourier_add]
    ring

theorem pairing_char_weight (hc : Summable c) (l : ι → ℤ) :
    pairing (amplitude c) (mFourier l * amplitude c) =
      ∑' k, c (k - l) * conj (c k) := by
  have hs : Summable fun k ↦ c (k - l) := (Equiv.subRight l).summable_iff.mpr hc
  rw [char_amplitude hc, amplitude.eq_def (fun k ↦ c (k - l)),
    (pairing _).map_tsum (summable_amplitude hs)]
  exact tsum_congr fun k ↦ by
    rw [map_smul, smul_eq_mul, pairing_right_char, pairing_amplitude_char hc]

end ManyBody.IntegerGaussian
