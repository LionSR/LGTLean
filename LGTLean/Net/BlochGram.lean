/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochMultiplier
import LGTLean.Net.MatrixMultiplier

/-!
# Gram matrices of lattice translates in Fourier space

Let `ManyBody.BlochSpace D Q` be the space of the square-integrable functions on the torus `(ℝ/ℤ)^D`
with values in `ℂ^Q`. The translate by `x ∈ ℤ^D` of the basis vector `q` is the function
`ManyBody.BlochSpace.wave (x, q) = e^{-2π i x·t} e_q`. Let `T` be a bounded operator that commutes
with translations. It acts as the multiplication by a matrix function `C(t)`
(`ManyBody.IsMatrixMultiplier`). For a family `v_j` of vectors let `v(t)` be the matrix with the
columns `v_j(t)` (`ManyBody.BlochSpace.columns`). Then

`∑_n e^{2π i n·t} ⟨T (wave (-n, i)), v_j⟩ = (C(t)ᴴ v(t))_{i j}` for almost every `t`,

if the series converge absolutely. For `v_j = T (wave (0, j))` the right side is the Gram matrix
`C(t)ᴴ C(t)`.

## Main definitions

* `ManyBody.BlochSpace.series s`: the matrix function `∑_n e^{2π i n·t} s i j n`.

## Main results

* `ManyBody.BlochSpace.multiplier_of_wave`: the operator `T` is the multiplication by the matrix
  with the columns `T (wave (0, q))`.
* `ManyBody.BlochSpace.series_eq_gram`: the formula above.
* `ManyBody.BlochSpace.intertwine_of_series`: for an invertible `T`, a relation between two such
  series gives a similarity of matrices for almost every `t`.
-/

open Filter Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.BlochSpace

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- The matrix function `t ↦ ∑_n e^{2π i n·t} s i j n`, for a family `s i j` of functions on
`ℤ^D`. -/
def series (s : Q → Q → (Fin D → ℤ) → ℂ) (t : UnitAddTorus (Fin D)) : Matrix Q Q ℂ :=
  Matrix.of fun i j ↦ ∑' n, mFourier n t * s i j n

/-- If `T` maps `wave (x, q)` to `e^{-2π i x·t} v_q(t)`, for all `x` and `q`, then `T` is the
multiplication by the matrix with the columns `v_q(t)`. -/
theorem multiplier_of_wave (T : BlochSpace D Q →L[ℂ] BlochSpace D Q) (v : Q → BlochSpace D Q)
    (hT : ∀ x q, ∀ᵐ t ∂momentumMeasure D, T (wave (x, q)) t = mFourier (-x) t • v q t) :
    IsMatrixMultiplier (LinearIsometryEquiv.refl ℂ _) T (columns v) := by
  refine ae_mulVec_of_basis basis (ContinuousLinearMap.id ℂ _) T
    (fun p ↦ basis_apply p) v ?_
  simpa only [basis_apply] using hT

/-- **The Fourier series of the inner products of the translates with a family of vectors.** If `T`
is the multiplication by `C(t)` and the inner products `s i j n = ⟨T (wave (-n, i)), v_j⟩` are
absolutely summable in `n`, then their Fourier series is `C(t)ᴴ v(t)` for almost every `t`, where
`v(t)` has the columns `v_j(t)`. -/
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

/-- Let `T` be invertible and the multiplication by the matrix `v(t)` with the columns `v_j(t)`, and
let `w_j(t) = S(t) v_j(t)`. Let `s` and `h` be the inner products of the `T (wave (-n, i))` with
`v_j` and with `w_j`, absolutely summable in `n`, and let their Fourier series satisfy
`series s t * F t = series h t`. Then, for almost every `t`, `v(t)` is invertible and
`S(t) v(t) = v(t) F(t)`. -/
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
