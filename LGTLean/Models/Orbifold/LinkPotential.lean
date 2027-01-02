/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LaplaceProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The mass potential of an orbifold link

The orbifold lattice of arXiv:2506.00755v4 replaces a unitary link by a complex `N × N` matrix `Z`
with the potential of `eq:deltaS_orbifold`. In units where the zero set consists of unitary matrices
this is

  `V(Z) = V₁(Z) + κ V₂(Z)`,  `V₁(Z) = ‖Z Zᴴ - 1‖²`,  `V₂(Z) = |det Z - 1|²`,

with the Frobenius norm. For `κ > 0` its zero set is `SU(N)`, and for `κ = 0` it is `U(N)`. This
file introduces the real inner product `⟨A, B⟩ = Re Tr (Aᴴ B)` of matrices, for which
`⟨A, A⟩ = ‖A‖²`, and computes the derivatives of the two terms:

  `DV₁(Z)[Y] = 4 ⟨(Z Zᴴ - 1) Z, Y⟩`,  `DV₂(Z)[Y] = 2 Re ((det Z - 1)‾ · D det(Z)[Y])`.

The derivative of the determinant satisfies `D det(Z)[Z Y] = det Z · Tr Y`, and `D det(Z)[Y]`
differs from `Tr (Zᴴ Y)` by at most `(|det Z - 1| ‖Z‖ + ‖D det(Z)‖ ‖Z Zᴴ - 1‖) ‖Y‖`.

## Main definitions

* `LGT.Orbifold.inn`: the real inner product of matrices.
* `LGT.Orbifold.sharp`: the matrix that represents a real linear functional.
* `LGT.Orbifold.defect`: the matrix `Z Zᴴ - 1`.
* `LGT.Orbifold.linkPotential`: the potential `V`.

## Main results

* `LGT.Orbifold.fderiv_norm_defect_sq`, `LGT.Orbifold.fderiv_norm_det_sub_one_sq`: the derivatives
  of `V₁` and `V₂`.
* `LGT.Orbifold.norm_fderiv_det_sub_le`: the derivative of the determinant near the unitary group.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

-- The topology of the Frobenius norm is the entrywise topology only after unfolding.

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The real inner product of matrices -/

/-- The real inner product `Re Tr (Aᴴ B)`. -/
def inn (A B : Matrix n n ℂ) : ℝ := (trace (Aᴴ * B)).re

omit [DecidableEq n] in
theorem inn_add_right (A B C : Matrix n n ℂ) : inn A (B + C) = inn A B + inn A C := by
  simp [inn, Matrix.mul_add]

omit [DecidableEq n] in
theorem inn_smul_right (A B : Matrix n n ℂ) (r : ℝ) : inn A (r • B) = r * inn A B := by
  simp [inn]

omit [DecidableEq n] in
theorem inn_comm (A B : Matrix n n ℂ) : inn A B = inn B A := by
  have : trace (Aᴴ * B) = star (trace (Bᴴ * A)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  simp [inn, this]

/-- The real inner product induces the Frobenius norm. -/
theorem inn_self (A : Matrix n n ℂ) : inn A A = ‖A‖ ^ 2 := by
  have h := frobenius_norm_sq_eq_trace A
  rw [trace_mul_comm] at h
  rw [inn, ← h]
  norm_cast

/-- The Cauchy–Schwarz inequality for the real inner product of matrices. -/
theorem abs_inn_le (A B : Matrix n n ℂ) : |inn A B| ≤ ‖A‖ * ‖B‖ :=
  (Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_frobenius_norm _ _).trans_eq (by rw [frobenius_norm_conjTranspose]))

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem norm_unitary_mul {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inn_self, ← inn_self, inn, inn,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem norm_mul_unitary {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (A : Matrix n n ℂ) :
    ‖A * U‖ = ‖A‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul, norm_unitary_mul (by simpa using hU),
    frobenius_norm_conjTranspose]

/-- The matrix `φ♯` with `Re Tr ((φ♯)ᴴ Y) = φ(Y)` for a real linear functional `φ` on the complex
matrices, as a continuous linear function of `φ`. -/
def sharp : (Matrix n n ℂ →L[ℝ] ℝ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ Matrix.of fun i j ↦
        (φ (single i j 1) : ℂ) + (φ (single i j Complex.I) : ℂ) * Complex.I
      map_add' := fun φ ψ ↦ by ext i j; simp; ring
      map_smul' := fun r φ ↦ by ext i j; simp; ring }

/-- The defining property `Re Tr ((φ♯)ᴴ Y) = φ(Y)` of the matrix `φ♯ = sharp φ`. -/
theorem inn_sharp (φ : Matrix n n ℂ →L[ℝ] ℝ) (Y : Matrix n n ℂ) : inn (sharp φ) Y = φ Y := by
  have h1 : ∀ i j, single i j (Y i j) =
      (Y i j).re • single i j (1 : ℂ) + (Y i j).im • single i j Complex.I := by
    intro i j
    rw [smul_single, smul_single, ← single_add]
    congr 1
    simp
  have h2 : φ Y = ∑ i, ∑ j,
      ((Y i j).re * φ (single i j 1) + (Y i j).im * φ (single i j Complex.I)) := by
    conv_lhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum, h1, map_add, map_smul, smul_eq_mul]
  rw [h2, Finset.sum_comm]
  simp only [inn, trace, diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (∑ i, (sharp φ)ᴴ j i * Y i j).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sharp, LinearMap.toContinuousLinearMap]
  ring

/-! ### Smoothness -/

/-- Conjugate transposition as a continuous real linear map. -/
def starL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by simp }

/-- The real part of the trace as a continuous real linear map. -/
def reTraceL : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (trace A).re
      map_add' := fun A B ↦ by simp
      map_smul' := fun r A ↦ by simp }

/-- The entry `A ↦ A i j` as a continuous real linear map. -/
def entryL (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞}

omit [DecidableEq n] in
theorem contDiff_conjTranspose {f : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m fun x ↦ (f x)ᴴ := (starL (n := n)).contDiff.comp hf

omit [DecidableEq n] in
theorem contDiff_reTrace {f : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m fun x ↦ (trace (f x)).re := (reTraceL (n := n)).contDiff.comp hf

omit [DecidableEq n] in
theorem contDiff_inn {f g : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun x ↦ inn (f x) (g x) := by
  classical
  exact contDiff_reTrace ((contDiff_conjTranspose hf).mul hg)

theorem contDiff_det {f : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m fun x ↦ (f x).det := by
  simp only [det_apply]
  refine ContDiff.sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ ↦ (entryL (σ i) i).contDiff.comp hf)

theorem contDiff_norm_sq_matrix {f : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m fun x ↦ ‖f x‖ ^ 2 := by
  simp_rw [← inn_self]
  exact contDiff_inn hf hf

theorem contDiff_matrix_det : ContDiff ℝ m (det : Matrix n n ℂ → ℂ) := contDiff_det contDiff_id

/-! ### The two terms of the potential -/

/-- The defect `Z Zᴴ - 1` of unitarity. -/
def defect (Z : Matrix n n ℂ) : Matrix n n ℂ := Z * Zᴴ - 1

/-- The potential `‖Z Zᴴ - 1‖² + κ |det Z - 1|²` of one link in units where its zero set consists
of unitary matrices: `eq:deltaS_orbifold` of arXiv:2506.00755v4 without the linear term. -/
def linkPotential (κ : ℝ) (Z : Matrix n n ℂ) : ℝ :=
  ‖defect Z‖ ^ 2 + κ * ‖Z.det - 1‖ ^ 2

theorem linkPotential_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (Z : Matrix n n ℂ) :
    0 ≤ linkPotential κ Z := by unfold linkPotential; positivity

theorem contDiff_defect : ContDiff ℝ m (defect (n := n)) :=
  (contDiff_id.mul (contDiff_conjTranspose contDiff_id)).sub contDiff_const

theorem contDiff_norm_defect_sq : ContDiff ℝ m fun Z : Matrix n n ℂ ↦ ‖defect Z‖ ^ 2 :=
  contDiff_norm_sq_matrix contDiff_defect

theorem contDiff_linkPotential (κ : ℝ) : ContDiff ℝ m (linkPotential (n := n) κ) :=
  contDiff_norm_defect_sq.add (contDiff_const.mul
    (((contDiff_det contDiff_id).sub contDiff_const).norm_sq ℝ))

theorem defect_conjTranspose (Z : Matrix n n ℂ) : (defect Z)ᴴ = defect Z := by
  simp [defect, conjTranspose_sub, conjTranspose_mul]

/-- If `f` is `C¹` and `s ↦ f(x + s y)` has the derivative `c` at `s = 0`, then `Df(x)[y] = c`. -/
theorem fderiv_eq_of_hasDerivAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : ContDiff ℝ 1 f) {x y : E} {c : G}
    (h : HasDerivAt (fun s : ℝ ↦ f (x + s • y)) c 0) : fderiv ℝ f x y = c :=
  ((hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt y).unique h

/-- The derivative of `‖Z Zᴴ - 1‖²` in the direction `Y` is `4 Re Tr (((Z Zᴴ - 1) Z)ᴴ Y)`. -/
theorem fderiv_norm_defect_sq (Z Y : Matrix n n ℂ) :
    fderiv ℝ (fun Z : Matrix n n ℂ ↦ ‖defect Z‖ ^ 2) Z Y = 4 * inn (defect Z * Z) Y := by
  refine fderiv_eq_of_hasDerivAt contDiff_norm_defect_sq ?_
  set P := defect Z with hP
  set B := Y * Zᴴ + Z * Yᴴ
  set D := Y * Yᴴ
  have h1 : ∀ s : ℝ, defect (Z + s • Y) = P + (s • B + s ^ 2 • D) := by
    intro s
    simp only [hP, defect, conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, B, D, smul_add, pow_two]
    abel
  have h2 : ∀ s : ℝ, ‖defect (Z + s • Y)‖ ^ 2 =
      inn P P + s * (2 * inn P B) + s ^ 2 * (2 * inn P D + ‖B + s • D‖ ^ 2) := by
    intro s
    have h3 : s • B + s ^ 2 • D = s • (B + s • D) := by rw [smul_add s B, smul_smul, pow_two]
    have h4 : inn (s • (B + s • D)) (s • (B + s • D)) = s ^ 2 * ‖B + s • D‖ ^ 2 := by
      rw [inn_self, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← inn_self, h1, h3, inn_add_right, inn_comm _ P, inn_comm _ (s • (B + s • D)),
      inn_add_right, inn_add_right, h4, inn_comm (s • (B + s • D)) P, inn_smul_right,
      inn_add_right, inn_smul_right]
    ring
  have h5 : 2 * inn P B = 4 * inn (P * Z) Y := by
    have e1 : inn P (Y * Zᴴ) = inn (P * Z) Y := by
      simp only [inn]
      rw [conjTranspose_mul, defect_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm,
        Matrix.mul_assoc]
    have e2 : inn P (Z * Yᴴ) = inn (P * Z) Y := by
      rw [← e1, inn, inn, defect_conjTranspose]
      have : trace (P * (Z * Yᴴ)) = star (trace (P * (Y * Zᴴ))) := by
        rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_conjTranspose, defect_conjTranspose, trace_mul_comm]
      rw [this]
      exact Complex.conj_re _
    rw [inn_add_right, e1, e2]; ring
  rw [← h5]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall h2)
  have hc : ContDiff ℝ 1 fun s : ℝ ↦ 2 * inn P D + ‖B + s • D‖ ^ 2 := by
    have hl : ContDiff ℝ 1 fun s : ℝ ↦ B + s • D :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact contDiff_const.add (contDiff_norm_sq_matrix hl)
  have hc' := (hc.differentiable one_ne_zero 0).hasDerivAt
  have := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * inn P B)).const_add (inn P P)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul hc')
  convert! this using 1
  simp

/-- The derivative of the determinant at `Z` in the direction `Z Y` is `det Z Tr Y`. -/
theorem fderiv_det_mul (Z Y : Matrix n n ℂ) :
    fderiv ℝ (det : Matrix n n ℂ → ℂ) Z (Z * Y) = Z.det * trace Y := by
  refine fderiv_eq_of_hasDerivAt (contDiff_det contDiff_id) ?_
  set p := (det (1 + (Polynomial.X : Polynomial ℂ) • Y.map Polynomial.C)).divX.divX
  have h1 : ∀ s : ℝ, det (Z + s • (Z * Y)) =
      Z.det * (1 + trace Y * (s : ℂ) + p.eval (s : ℂ) * (s : ℂ) ^ 2) := by
    intro s
    rw [← det_one_add_smul, ← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall h1)
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ p.eval (s : ℂ)) (p.derivative.eval ((0 : ℝ) : ℂ)) 0 := by
    have h := (p.hasDerivAt ((0 : ℝ) : ℂ)).comp (0 : ℝ) hs
    rw [mul_one] at h
    exact h
  have := (((hs.const_mul (trace Y)).const_add 1).add (hp.mul (hs.pow 2))).const_mul Z.det
  convert! this using 1
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the determinant differs from `Y ↦ Tr (Zᴴ Y)` by at most
`(|det Z - 1| ‖Z‖ + ‖D det(Z)‖ ‖Z Zᴴ - 1‖) ‖Y‖`. On the special unitary group the two are equal. -/
theorem norm_fderiv_det_sub_le (Z Y : Matrix n n ℂ) :
    ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y - trace (Zᴴ * Y)‖ ≤
      (‖Z.det - 1‖ * ‖Z‖ + ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ * ‖defect Z‖) * ‖Y‖ := by
  have h1 : Y = Z * (Zᴴ * Y) - defect Z * Y := by
    simp [defect, Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y - trace (Zᴴ * Y) =
      (Z.det - 1) * trace (Zᴴ * Y) - fderiv ℝ (det : Matrix n n ℂ → ℂ) Z (defect Z * Y) := by
    conv_lhs => rw [h1, map_sub, fderiv_det_mul, ← h1]
    ring
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖trace (Zᴴ * Y)‖ ≤ ‖Z‖ * ‖Y‖ :=
    (norm_trace_mul_le_frobenius_norm _ _).trans_eq (by rw [frobenius_norm_conjTranspose])
  have h4 : ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z (defect Z * Y)‖ ≤
      ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ * (‖defect Z‖ * ‖Y‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_mul_le _ _)
  rw [norm_mul]
  calc _ ≤ ‖Z.det - 1‖ * (‖Z‖ * ‖Y‖) + _ := add_le_add (by gcongr) h4
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of `|det Z - 1|²` in the direction `Y` is `2 Re ((det Z - 1)‾ · D det(Z)[Y])`. -/
theorem fderiv_norm_det_sub_one_sq (Z Y : Matrix n n ℂ) :
    fderiv ℝ (fun Z : Matrix n n ℂ ↦ ‖Z.det - 1‖ ^ 2) Z Y =
      2 * (star (Z.det - 1) * fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y).re := by
  have hd : HasFDerivAt (det : Matrix n n ℂ → ℂ) (fderiv ℝ det Z) Z :=
    (((contDiff_det contDiff_id : ContDiff ℝ 1 fun Z : Matrix n n ℂ ↦ Z.det).differentiable
      one_ne_zero) Z).hasFDerivAt
  have h := (hd.sub_const (1 : ℂ)).norm_sq
  rw [h.fderiv]
  simp [Complex.inner]
  ring

end LGT.Orbifold
