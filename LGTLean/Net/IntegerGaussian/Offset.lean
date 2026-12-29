/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Fourier

/-!
# Integer Gaussian sums off the lattice

We keep both a real displacement and a Fourier character in the
Poisson formula. The precision convention is exp(−π xᵀ A x).
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Gaussian weight centered at a real vector. -/
def offset (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) : ℝ :=
  Real.exp (-π * ((embed k - f) ⬝ᵥ A *ᵥ (embed k - f)))

theorem offset_pos (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) :
    0 < offset A f k := Real.exp_pos _

@[simp] theorem offset_zero (A : Matrix ι ι ℝ) : offset A 0 = wt A := by
  ext k
  simp [offset, wt]

/-- Fourier multiplier on the integer lattice for a real angle vector. -/
def mode (α : ι → ℝ) (k : ι → ℤ) : ℂ := mFourier k (reduce α)

/-- The complex linear source for displacement f and angle α. -/
def source (A : Matrix ι ι ℝ) (f α : ι → ℝ) : ι → ℂ :=
  fun i ↦ ↑(α i) - Complex.I * ↑((A *ᵥ f) i)

theorem mixed_comm (hA : A.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [show Aᵀ = A by simpa using hA.isHermitian.eq]
  exact dotProduct_comm _ _

theorem dot_source (A : Matrix ι ι ℝ) (f α : ι → ℝ) (k : ι → ℤ) :
    intVec k ⬝ᵥ source A f α =
      ↑(embed k ⬝ᵥ α) - Complex.I * ↑(embed k ⬝ᵥ A *ᵥ f) := by
  simp only [dotProduct, source, intVec, embed, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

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
    mixed_comm hA f (embed k)]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem summable_offset (hA : A.PosDef) (f : ι → ℝ) : Summable (offset A f) := by
  have h := ((IsGaussian.of_posDef hA).summable_wave (source A f 0)).mul_left
    (↑(Real.exp (-π * (f ⬝ᵥ A *ᵥ f))) : ℂ)
  have he : ∀ k, mode (0 : ι → ℝ) k = 1 := fun k ↦ by
    simp [mode, char_reduce]
  rw [summable_congr (fun k ↦ (offset_mode hA f 0 k).symm)] at h
  simpa only [he, mul_one, Complex.summable_ofReal] using h

/-- Embedding real vectors in complex vectors. -/
def complexVec (u : ι → ℝ) : ι → ℂ := fun i ↦ (u i : ℂ)

theorem mixed_complex (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    complexVec u ⬝ᵥ A.map ((↑) : ℝ → ℂ) *ᵥ complexVec v =
      ↑(u ⬝ᵥ A *ᵥ v) := by
  simp [complexVec, dotProduct, mulVec]

variable [DecidableEq ι]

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
  simp only [mixed_complex, mixed_comm hA.inv (A *ᵥ f) (embed k + α), hi, offset,
    sub_neg_eq_add, mode, char_reduce, add_dotProduct, dotProduct_comm (A *ᵥ f) f,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Poisson summation retaining the displacement and the character. -/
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

/-- At zero displacement the Poisson formula has a positive right side. -/
theorem poisson_center (hA : A.PosDef) (α : ι → ℝ) :
    (∑' k, (wt A k : ℂ) * mode α k) =
        ↑((√A.det)⁻¹ * ∑' k, offset A⁻¹ (-α) k) := by
  simpa only [offset_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mode_zero, mul_one, Complex.ofReal_tsum, Complex.ofReal_mul]
    using poisson_mode hA 0 α

omit [DecidableEq ι] in
theorem offset_mass_pos (hA : A.PosDef) (f : ι → ℝ) : 0 < ∑' k, offset A f k :=
  (summable_offset hA f).tsum_pos (fun _ ↦ (offset_pos _ _ _).le) 0 (offset_pos _ _ _)

/-- The density of the real Gaussian of covariance A/(2π) modulo one. -/
def wrapped (A : Matrix ι ι ℝ) (x : UnitAddTorus ι) : ℝ :=
  (amplitude (fun k ↦ (wt A k : ℂ)) x).re

omit [DecidableEq ι] in
theorem wrapped_continuous (A : Matrix ι ι ℝ) : Continuous (wrapped A) :=
  Complex.continuous_re.comp (amplitude _).continuous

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
theorem wrapped_real (hA : A.PosDef) (x : UnitAddTorus ι) :
    amplitude (fun k ↦ (wt A k : ℂ)) x = (wrapped A x : ℂ) := by
  classical
  obtain ⟨α, rfl⟩ := reduce_surjective x
  simp only [wrapped, amplitude_wrapped hA, Complex.ofReal_re]

omit [DecidableEq ι] in
theorem wrapped_pos (hA : A.PosDef) (x : UnitAddTorus ι) : 0 < wrapped A x := by
  classical
  obtain ⟨α, rfl⟩ := reduce_surjective x
  simp only [wrapped, amplitude_wrapped hA, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)) (offset_mass_pos hA.inv _)

end ManyBody.IntegerGaussian
