/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochMultiplier
import LGTLean.Net.MatrixMultiplier

/-!
# Gram matrices of translates in Fourier space

Let `T` be a change of basis with matrix `C(t)` in momentum space. The scalar products
of its translates with a family of vectors are the Fourier coefficients of the
columns obtained by applying `C(t)ᴴ` to that family. In particular the Gram matrix of
the translates has symbol `C(t)ᴴ C(t)`.
-/

open Filter Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.BlochSpace

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Matrix Fourier series with the positive sign in the exponential. -/
def series (s : Q → Q → (Fin D → ℤ) → ℂ) (t : UnitAddTorus (Fin D)) : Matrix Q Q ℂ :=
  Matrix.of fun i j ↦ ∑' n, mFourier n t * s i j n

/-- A change of basis taking each character to the same character times a fixed
column acts by matrix multiplication on arbitrary vectors. -/
theorem multiplier_of_wave (T : BlochSpace D Q →L[ℂ] BlochSpace D Q) (v : Q → BlochSpace D Q)
    (hT : ∀ x q, ∀ᵐ t ∂momentumMeasure D, T (wave (x, q)) t = mFourier (-x) t • v q t) :
    IsMatrixMultiplier (LinearIsometryEquiv.refl ℂ _) T (columns v) := by
  refine ae_mulVec_of_basis basis (ContinuousLinearMap.id ℂ _) T
    (fun p ↦ basis_apply p) v ?_
  simpa only [basis_apply] using hT

/-- **Fourier series of the scalar products.** The vector with the indicated
coefficients is simply the image under the adjoint of the change of basis. -/
theorem series_eq_gram (T : BlochSpace D Q →L[ℂ] BlochSpace D Q)
    {C : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
    (hT : IsMatrixMultiplier (LinearIsometryEquiv.refl ℂ _) T C)
    (v : Q → BlochSpace D Q) {s : Q → Q → (Fin D → ℤ) → ℂ}
    (hs : ∀ i j, Summable (s i j))
    (hc : ∀ i j n, ⟪T (wave (-n, i)), v j⟫_ℂ = s i j n) :
    ∀ᵐ t ∂momentumMeasure D, series s t = (C t)ᴴ * columns v t := by
  have hadj := hT.dual (B := ContinuousLinearMap.adjoint T)
    fun x y ↦ (T.adjoint_inner_right x y).symm
  have he : ∀ᵐ t ∂momentumMeasure D, ∀ i j,
      series s t i j = ((C t)ᴴ *ᵥ (v j t).ofLp) i := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    have h₁ := ae_eq_tsum (ContinuousLinearMap.adjoint T (v j)) i (hs i j) fun n ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, hc]
    filter_upwards [h₁, hadj (v j)] with t h₁ h₂
    exact h₁.symm.trans (congrFun h₂ i)
  exact he.mono fun _ ht ↦ Matrix.ext ht

/-- **Cancellation of the Gram factor.** If the change of basis is onto and an
equation holds between the Fourier transforms of the two tables of scalar products,
the corresponding matrices are similar almost everywhere. -/
theorem intertwine_of_series {T : BlochSpace D Q ≃L[ℂ] BlochSpace D Q}
    {v w : Q → BlochSpace D Q}
    (hT : IsMatrixMultiplier (LinearIsometryEquiv.refl ℂ _) T (columns v))
    {S F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
    (hS : ∀ j, ∀ᵐ t ∂momentumMeasure D, (w j t).ofLp = S t *ᵥ (v j t).ofLp)
    {s h : Q → Q → (Fin D → ℤ) → ℂ}
    (hs : ∀ i j, Summable (s i j)) (hh : ∀ i j, Summable (h i j))
    (h₁ : ∀ i j n, ⟪T (wave (-n, i)), v j⟫_ℂ = s i j n)
    (h₂ : ∀ i j n, ⟪T (wave (-n, i)), w j⟫_ℂ = h i j n)
    (hF : ∀ t, series s t * F t = series h t) :
    ∀ᵐ t ∂momentumMeasure D, IsUnit (columns v t).det ∧
      S t * columns v t = columns v t * F t := by
  filter_upwards [series_eq_gram T.toContinuousLinearMap hT v hs h₁,
    series_eq_gram T.toContinuousLinearMap hT w hh h₂, hT.isUnit_det T.surjective,
    ae_all_iff.2 hS] with t h₃ h₄ hd h₅
  have he : columns w t = S t * columns v t :=
    Matrix.ext fun i j ↦ congrFun (h₅ j) i
  have h₆ := hF t
  rw [h₃, h₄, he, Matrix.mul_assoc] at h₆
  have hu : IsUnit (columns v t)ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact hd.star
  exact ⟨hd, hu.mul_left_cancel h₆.symm⟩

end ManyBody.BlochSpace

end
