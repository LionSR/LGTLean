/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Fourier
import LGTLean.Net.IntegerGaussian.Translations

/-!
# Poisson summation for a displaced Gaussian with a character

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite. For real vectors `f` (the
displacement) and `α` (the angle) put, for `k ∈ ℤ^ι`,

`offset A f k = exp (-π (k-f)·A(k-f))`, `mode α k = exp (2πi k·α)`.

The Poisson summation formula takes the form

`∑_k offset A f k · mode α k = (det A)^{-1/2} exp (2πi α·f) ∑_k offset A⁻¹ (-α) k · mode f k`:

the inverse matrix appears, and displacement and angle are exchanged. It is obtained from the
formula for the complex weights `ManyBody.GaussianSum.wave` by completing the square with the
complex source `α - i A f`. At `f = 0` the right side is a sum of positive terms. Consequently the
function `wrapped A`, the Fourier series with coefficients `exp (-π k·Ak)`, is continuous and
positive; it is the density of the real Gaussian with covariance `A/(2π)`, taken modulo `ℤ^ι`.

## Main definitions

* `ManyBody.IntegerGaussian.offset`, `ManyBody.IntegerGaussian.mode`: the displaced weight and the
  character.
* `ManyBody.IntegerGaussian.wrapped`: the real Gaussian modulo `ℤ^ι`.

## Main results

* `ManyBody.IntegerGaussian.poisson_mode`: the summation formula.
* `ManyBody.IntegerGaussian.poisson_center`: the case of zero displacement.
* `ManyBody.IntegerGaussian.wrapped_pos`: positivity of `wrapped A`.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The Gaussian weight `exp (-π (k-f)·A(k-f))` of the integer vector `k`, centred at the real
vector `f`. -/
def offset (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) : ℝ :=
  Real.exp (-π * ((embed k - f) ⬝ᵥ A *ᵥ (embed k - f)))

theorem offset_pos (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) :
    0 < offset A f k := Real.exp_pos _

@[simp] theorem offset_zero (A : Matrix ι ι ℝ) : offset A 0 = wt A := by
  ext k
  simp [offset, wt]

/-- The character `k ↦ exp (2πi k·α)` of `ℤ^ι` for a real vector `α`. -/
def mode (α : ι → ℝ) (k : ι → ℤ) : ℂ := mFourier k (reduce α)

/-- The complex vector `α - i A f`. With it, `offset A f k · mode α k` is a multiple of
`exp (-π k·Ak + 2πi k·(α - i A f))`. -/
def source (A : Matrix ι ι ℝ) (f α : ι → ℝ) : ι → ℂ :=
  fun i ↦ ↑(α i) - Complex.I * ↑((A *ᵥ f) i)

theorem dot_source (A : Matrix ι ι ℝ) (f α : ι → ℝ) (k : ι → ℤ) :
    intVec k ⬝ᵥ source A f α =
      ↑(embed k ⬝ᵥ α) - Complex.I * ↑(embed k ⬝ᵥ A *ᵥ f) := by
  simp only [dotProduct, source, intVec, embed, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Completion of the square: `offset A f k · mode α k` is `exp (-π f·Af)` times the complex
weight `wave A (α - i A f) k`. -/
theorem offset_mode (hA : A.PosDef) (f α : ι → ℝ) (k : ι → ℤ) :
    (offset A f k : ℂ) * mode α k =
      ↑(Real.exp (-π * (f ⬝ᵥ A *ᵥ f))) *
        wave (A.map ((↑) : ℝ → ℂ)) (source A f α) k := by
  have he : intVec k ⬝ᵥ A.map ((↑) : ℝ → ℂ) *ᵥ intVec k =
      ↑(embed k ⬝ᵥ A *ᵥ embed k) := by
    simp [dotProduct, mulVec, intVec, embed]
  rw [offset, mode, char_reduce, wave, he, dot_source, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    swap hA f (embed k)]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- For positive definite `A` the displaced weight is summable. -/
theorem summable_offset (hA : A.PosDef) (f : ι → ℝ) : Summable (offset A f) := by
  have h := ((IsGaussian.of_posDef hA).summable_wave (source A f 0)).mul_left
    (↑(Real.exp (-π * (f ⬝ᵥ A *ᵥ f))) : ℂ)
  have he : ∀ k, mode (0 : ι → ℝ) k = 1 := fun k ↦ by
    simp [mode, char_reduce]
  rw [summable_congr (fun k ↦ (offset_mode hA f 0 k).symm)] at h
  simpa only [he, mul_one, Complex.summable_ofReal] using h

/-- A real vector, regarded as a complex vector. -/
def complexVec (u : ι → ℝ) : ι → ℂ := fun i ↦ (u i : ℂ)

theorem mixed_complex (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    complexVec u ⬝ᵥ A.map ((↑) : ℝ → ℂ) *ᵥ complexVec v =
      ↑(u ⬝ᵥ A *ᵥ v) := by
  simp [complexVec, dotProduct, mulVec]

variable [DecidableEq ι]

/-- The terms of the dual sum of the Poisson formula at the source `α - i A f`, multiplied by
`exp (-π f·Af)`, are `exp (2πi α·f) · offset A⁻¹ (-α) k · mode f k`. -/
theorem dual_mode (hA : A.PosDef) (f α : ι → ℝ) (k : ι → ℤ) :
    ↑(Real.exp (-π * (f ⬝ᵥ A *ᵥ f))) *
      dual (A.map ((↑) : ℝ → ℂ)) (source A f α) k =
     Complex.exp (2 * π * Complex.I * ↑(α ⬝ᵥ f)) *
       (↑(offset A⁻¹ (-α) k) * mode f k) := by
  have he : source A f α + intVec k =
      complexVec (embed k + α) - Complex.I • complexVec (A *ᵥ f) := by
    ext i
    simp [source, intVec, complexVec, embed]
    ring
  have hi : A⁻¹ *ᵥ A *ᵥ f = f := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hA.det_pos.ne'.isUnit, one_mulVec]
  rw [dual, map_inv hA, he, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul]
  simp only [mixed_complex, swap hA.inv (A *ᵥ f) (embed k + α), hi, offset,
    sub_neg_eq_add, mode, char_reduce, add_dotProduct, dotProduct_comm (A *ᵥ f) f,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- **Poisson summation with a displacement and a character.** For positive definite `A` and real
vectors `f`, `α`, the sum `∑_k offset A f k · mode α k` equals
`(det A)^{-1/2} exp (2πi α·f) ∑_k offset A⁻¹ (-α) k · mode f k`. -/
theorem poisson_mode (hA : A.PosDef) (f α : ι → ℝ) :
    (∑' k, (offset A f k : ℂ) * mode α k) =
       (↑((√A.det)⁻¹) : ℂ) * (Complex.exp (2 * π * Complex.I * ↑(α ⬝ᵥ f)) *
          ∑' k, (offset A⁻¹ (-α) k : ℂ) * mode f k) := by
  simp_rw [offset_mode hA]
  rw [tsum_mul_left, tsum_eq_of_posDef hA, mul_left_comm, ← tsum_mul_left]
  simp_rw [dual_mode hA]
  rw [tsum_mul_left]

omit [DecidableEq ι] in
@[simp] theorem mode_zero (k : ι → ℤ) : mode (0 : ι → ℝ) k = 1 := by
  simp [mode, char_reduce]

/-- At zero displacement, `∑_k wt A k · mode α k = (det A)^{-1/2} ∑_k offset A⁻¹ (-α) k`, a sum of
positive terms. -/
theorem poisson_center (hA : A.PosDef) (α : ι → ℝ) :
    (∑' k, (wt A k : ℂ) * mode α k) =
        ↑((√A.det)⁻¹ * ∑' k, offset A⁻¹ (-α) k) := by
  simpa only [offset_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mode_zero, mul_one, Complex.ofReal_tsum, Complex.ofReal_mul]
    using poisson_mode hA 0 α

omit [DecidableEq ι] in
theorem offset_mass_pos (hA : A.PosDef) (f : ι → ℝ) : 0 < ∑' k, offset A f k :=
  (summable_offset hA f).tsum_pos (fun _ ↦ (offset_pos _ _ _).le) 0 (offset_pos _ _ _)

/-- The Fourier series `∑_k exp (-π k·Ak) exp (2πi k·x)` on the torus. For positive definite `A`
it is the density of the real Gaussian of covariance `A/(2π)`, taken modulo `ℤ^ι`. -/
def wrapped (A : Matrix ι ι ℝ) (x : UnitAddTorus ι) : ℝ :=
  (amplitude (fun k ↦ (wt A k : ℂ)) x).re

omit [DecidableEq ι] in
theorem wrapped_continuous (A : Matrix ι ι ℝ) : Continuous (wrapped A) :=
  Complex.continuous_re.comp (amplitude _).continuous

/-- At the class of a real vector `α` the Fourier series with coefficients `exp (-π k·Ak)` is
`(det A)^{-1/2} ∑_k exp (-π (k+α)·A⁻¹(k+α))`. -/
theorem amplitude_wrapped (hA : A.PosDef) (α : ι → ℝ) :
    amplitude (fun k ↦ (wt A k : ℂ)) (reduce α) =
        ↑((√A.det)⁻¹ * ∑' k, offset A⁻¹ (-α) k) := by
  rw [amplitude_apply (Complex.summable_ofReal.mpr (summable_wt hA))]
  exact poisson_center hA α

omit [DecidableEq ι] [Fintype ι] in
theorem reduce_surjective : Function.Surjective (reduce (ι := ι)) := by
  intro x
  exact ⟨fun i ↦ (AddCircle.equivIco 1 0 (x i)).val, funext fun _ ↦ AddCircle.coe_equivIco⟩

omit [DecidableEq ι] in
/-- The Fourier series with coefficients `exp (-π k·Ak)` takes real values. -/
theorem wrapped_real (hA : A.PosDef) (x : UnitAddTorus ι) :
    amplitude (fun k ↦ (wt A k : ℂ)) x = (wrapped A x : ℂ) := by
  classical
  obtain ⟨α, rfl⟩ := reduce_surjective x
  simp only [wrapped, amplitude_wrapped hA, Complex.ofReal_re]

omit [DecidableEq ι] in
/-- For positive definite `A` the function `wrapped A` is positive everywhere. -/
theorem wrapped_pos (hA : A.PosDef) (x : UnitAddTorus ι) : 0 < wrapped A x := by
  classical
  obtain ⟨α, rfl⟩ := reduce_surjective x
  simp only [wrapped, amplitude_wrapped hA, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)) (offset_mass_pos hA.inv _)

end ManyBody.IntegerGaussian
