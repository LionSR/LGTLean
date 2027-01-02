/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroundScaling

/-!
# Extending a function on the group without a normal derivative

A field on finitely many links `l ∈ L` with complex `N × N` matrices `Y_l` has the real gradient
`grad φ`, a family of matrices, and the squared norm `sqF X = ∑_l ‖X_l‖²` (Frobenius norm,
`HamiltonianForm.lean`). At a family `u` of elements of `SU(N)` (`coeLinks u` as matrices) the
electric energy density of `φ` is `sqF (groupGrad φ u)`, where `groupGrad φ u` has the components
`q(∇_l φ(u) u_lᴴ)` and `q = lieProj` is the orthogonal projection onto the traceless skew-Hermitian
matrices (`GroupGradient.lean`). In general `sqF (grad φ u)` is larger, because `φ` may vary in the
directions normal to the group.

The function `φ` is therefore replaced by `b · (φ ∘ P)`, where `P(Z) = Z - displacement Z` acts on
every link and `b` is a compactly supported cutoff. Here
`displacement Z = ½ (Z Zᴴ - 1) Z + (Im det Z / N) i Z` approximates the displacement of `Z` from
`SU(N)` (`PolarEstimate.lean`). The map `P` fixes `SU(N)`, and its derivative at `U ∈ SU(N)` is the
projection `X ↦ q(X Uᴴ) U` onto the tangent space. Hence, if `φ` is `C¹` and `b = 1` near `u`, then

  `sqF (grad (b · (φ ∘ P)) u) = sqF (groupGrad φ u)`.

## Main definitions

* `LGT.Orbifold.towards`: the map `P`.
* `LGT.Orbifold.extension`: the function `b · (φ ∘ P)`.

## Main results

* `LGT.Orbifold.fderiv_towards`: the derivative of `P` at a special unitary matrix.
* `LGT.Orbifold.sqF_grad_extension`: the squared gradient of the extension on the group.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-- The inner product `Re Tr (Aᴴ T)` with a traceless skew-Hermitian matrix `T` depends only on the
projection of `A` onto the traceless skew-Hermitian matrices. -/
theorem inn_lie [Nonempty n] (A T : Matrix n n ℂ) (hT : Tᴴ = -T) (ht : trace T = 0) :
    inn A T = inn (lieProj A) T := by
  have h1 : inn Aᴴ T = -inn A T := by
    have e : trace (Aᴴᴴ * T) = -star (trace (Aᴴ * T)) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hT, Matrix.neg_mul, trace_neg, neg_neg,
        trace_mul_comm]
    rw [inn, inn, e]
    simp
  have h2 : inn ((((trace A).im / Fintype.card n : ℝ) : ℂ) • (Complex.I • (1 : Matrix n n ℂ))) T =
      0 := by
    rw [inn, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul, ht]
    simp
  have h3 : lieProj A = (1 / 2 : ℝ) • (A + (-1 : ℝ) • Aᴴ) + (-1 : ℝ) •
      ((((trace A).im / Fintype.card n : ℝ) : ℂ) • (Complex.I • (1 : Matrix n n ℂ))) := by
    rw [lieProj, smul_smul]
    module
  rw [inn_comm (lieProj A), h3, inn_add_right, inn_smul_right, inn_add_right, inn_smul_right,
    inn_smul_right, inn_comm T, inn_comm T, inn_comm T, h1, h2]
  ring

/-- The projection `lieProj` onto the Lie algebra of `SU(N)` is symmetric for the real inner product
`Re Tr (Aᴴ B)`. -/
theorem inn_lieProj_comm [Nonempty n] (A B : Matrix n n ℂ) :
    inn A (lieProj B) = inn (lieProj A) B := by
  rw [inn_lie A _ (conjTranspose_lieProj B) (trace_lieProj B), inn_comm (lieProj A) B,
    inn_lie B _ (conjTranspose_lieProj A) (trace_lieProj A), inn_comm]

/-- The map `P(Z) = Z - ½ (Z Zᴴ - 1) Z - (Im det Z / N) i Z`, which fixes the special unitary
matrices and, to first order, projects nearby matrices onto them. -/
def towards (Z : Matrix n n ℂ) : Matrix n n ℂ := Z - displacement Z

theorem contDiff_towards : ContDiff ℝ 1 (towards (n := n)) :=
  contDiff_id.sub contDiff_displacement

/-- The map `towards` fixes every special unitary matrix. -/
theorem towards_eq {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hd : U.det = 1) : towards U = U := by
  have h1 : defect U = 0 := by rw [defect, hU, sub_self]
  rw [towards, displacement, h1, hd]
  simp

/-- At a special unitary matrix `U` the derivative of `towards` is `X ↦ q(X Uᴴ) U`. -/
theorem fderiv_towards {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hd : U.det = 1)
    (X : Matrix n n ℂ) : fderiv ℝ towards U X = lieProj (X * Uᴴ) * U := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  refine fderiv_eq_of_hasDerivAt contDiff_towards ?_
  have hline : HasDerivAt (fun s : ℝ ↦ U + s • X) X 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add U
    rwa [one_smul] at this
  -- the derivative of the defect
  have hdef : HasDerivAt (fun s : ℝ ↦ defect (U + s • X)) (X * Uᴴ + U * Xᴴ) 0 := by
    have h1 : ∀ s : ℝ, defect (U + s • X) = s • (X * Uᴴ + U * Xᴴ) + s ^ 2 • (X * Xᴴ) := by
      intro s
      rw [defect, conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_add, hU, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul]
      module
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (X * Uᴴ + U * Xᴴ)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (X * Xᴴ))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall h1)
    simp
  have hdz : defect (U + (0 : ℝ) • X) = 0 := by rw [zero_smul, add_zero, defect, hU, sub_self]
  -- the derivative of the determinant
  have hdet : HasDerivAt (fun s : ℝ ↦ (U + s • X).det.im) (trace (X * Uᴴ)).im 0 := by
    have hF : HasFDerivAt (det : Matrix n n ℂ → ℂ) (fderiv ℝ det U) (U + (0 : ℝ) • X) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_matrix_det (n := n) (m := 1)).differentiable one_ne_zero U).hasFDerivAt
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.comp_hasDerivAt (0 : ℝ) hline)
    have h2 : fderiv ℝ (det : Matrix n n ℂ → ℂ) U X = trace (X * Uᴴ) := by
      have h3 := fderiv_det_mul U (Uᴴ * X)
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul, hd, one_mul, trace_mul_comm] at h3
      exact h3
    rw [h2] at h1
    exact h1
  have hdi : (U + (0 : ℝ) • X).det.im = 0 := by rw [zero_smul, add_zero, hd, Complex.one_im]
  have h1 := (hdef.mul hline).const_smul (1 / 2 : ℝ)
  have h2 := (hdet.div_const (Fintype.card n : ℝ)).smul (hline.const_smul Complex.I)
  have h3 := hline.sub (h1.add h2)
  refine h3.congr_deriv ?_
  rw [hdz, hdi]
  simp only [zero_smul, add_zero, zero_mul, zero_div, zero_add]
  rw [lieProj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc X, hU',
    Matrix.mul_one]
  have e : (((trace (X * Uᴴ)).im / Fintype.card n : ℝ) • (Complex.I • U)) =
      ((((trace (X * Uᴴ)).im / Fintype.card n : ℝ) : ℂ) * Complex.I) • U := by
    rw [mul_smul]; rfl
  have e0 : (Complex.I • fun s : ℝ ↦ U + s • X) 0 = Complex.I • U := by simp
  rw [e0, e]
  module

theorem coeLinks_right (u : L → specialUnitaryGroup n ℂ) (l : L) :
    coeLinks u l * (coeLinks u l)ᴴ = 1 := unitary_right (u l)

theorem det_coeLinks (u : L → specialUnitaryGroup n ℂ) (l : L) : (coeLinks u l).det = 1 :=
  (mem_specialUnitaryGroup_iff.1 (u l).property).2

/-! ### The extension -/

/-- The function `Y ↦ b(Y) φ(P(Y_l)_l)` of the links, for the map `P = towards` on every link and a
cutoff function `b`. -/
def extension (b φ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  b Y * φ fun l ↦ towards (Y l)

theorem contDiff_towardsF : ContDiff ℝ 1 fun (Y : L → Matrix n n ℂ) l ↦ towards (Y l) :=
  contDiff_pi.2 fun l ↦ contDiff_towards.comp (Laplace.contDiff_factor l)

/-- If `b` is a compactly supported `C¹` function and `φ` is `C¹`, then the extension is a compactly
supported `C¹` function. -/
theorem isTest_extension {b φ : (L → Matrix n n ℂ) → ℝ} (hb : IsTest b) (hφ : ContDiff ℝ 1 φ) :
    IsTest (extension b φ) where
  contDiff := hb.contDiff.mul (hφ.comp contDiff_towardsF)
  hasCompactSupport := hb.hasCompactSupport.mul_right

theorem extension_coeLinks {b φ : (L → Matrix n n ℂ) → ℝ}
    {u : L → specialUnitaryGroup n ℂ} (hb : b (coeLinks u) = 1) :
    extension b φ (coeLinks u) = φ (coeLinks u) := by
  rw [extension, hb, one_mul]
  congr 1
  funext l
  exact towards_eq (unitary_right (u l)) (mem_specialUnitaryGroup_iff.1 (u l).property).2

/-- At special unitary links `u` the derivative of `Y ↦ (P(Y_l))_l` in the direction `X` is the
family `q(X_l u_lᴴ) u_l`, for the projection `q = lieProj`. -/
theorem fderiv_towardsF (u : L → specialUnitaryGroup n ℂ) (X : L → Matrix n n ℂ) :
    fderiv ℝ (fun (Y : L → Matrix n n ℂ) l ↦ towards (Y l)) (coeLinks u) X =
      fun l ↦ lieProj (X l * (coeLinks u l)ᴴ) * coeLinks u l := by
  refine fderiv_eq_of_hasDerivAt contDiff_towardsF (hasDerivAt_pi.2 fun l ↦ ?_)
  have h1 : HasDerivAt (fun s : ℝ ↦ coeLinks u l + s • X l) (X l) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (X l)).const_add (coeLinks u l)
    rwa [one_smul] at this
  have h2 : HasFDerivAt towards (fderiv ℝ towards (coeLinks u l))
      (coeLinks u l + (0 : ℝ) • X l) := by
    rw [zero_smul, add_zero]
    exact (contDiff_towards.differentiable one_ne_zero _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  rw [fderiv_towards (coeLinks_right u l) (det_coeLinks u l)] at h3
  exact h3

/-- **On the group the squared gradient of the extension is the electric energy density**: if `φ` is
`C¹` and `b = 1` near the special unitary links `u`, then
`∑_l ‖∇_l (b · (φ ∘ P))(u)‖² = ∑_l ‖q(∇_l φ(u) u_lᴴ)‖²`. -/
theorem sqF_grad_extension [Nonempty n] {b φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u : L → specialUnitaryGroup n ℂ} (hb : ∀ᶠ Y in 𝓝 (coeLinks u), b Y = 1) :
    sqF (grad (extension b φ) (coeLinks u)) = sqF (groupGrad φ (coeLinks u)) := by
  set U := coeLinks u with hU
  set P : (L → Matrix n n ℂ) → (L → Matrix n n ℂ) := fun Y l ↦ towards (Y l) with hP
  have hPU : P U = U := funext fun l ↦
    towards_eq (unitary_right (u l)) (mem_specialUnitaryGroup_iff.1 (u l).property).2
  have he : extension b φ =ᶠ[𝓝 U] fun Y ↦ φ (P Y) := by
    filter_upwards [hb] with Y hY
    rw [extension, hY, one_mul]
  have hd : ∀ X, fderiv ℝ (extension b φ) U X =
      fderiv ℝ φ U (fun l ↦ lieProj (X l * (U l)ᴴ) * U l) := by
    intro X
    have h1 : HasFDerivAt φ (fderiv ℝ φ U) (P U) := by
      rw [hPU]; exact (hφ.differentiable one_ne_zero U).hasFDerivAt
    have h2 := (h1.comp U (contDiff_towardsF.differentiable one_ne_zero U).hasFDerivAt).fderiv
    have h3 : fderiv ℝ (fun Y ↦ φ (P Y)) U = (fderiv ℝ φ U).comp (fderiv ℝ P U) := h2
    rw [he.fderiv_eq, h3, ContinuousLinearMap.comp_apply]
    exact congrArg _ (fderiv_towardsF u X)
  have hg : ∀ l, grad (extension b φ) U l = groupGrad φ U l * U l := by
    intro l
    refine eq_of_inn_eq fun X ↦ ?_
    rw [grad, inn_sharp, Laplace.restrictFactor_apply, hd]
    have h1 : (fun k ↦ lieProj ((Pi.single l X : L → Matrix n n ℂ) k * (U k)ᴴ) * U k) =
        Pi.single l (lieProj (X * (U l)ᴴ) * U l) := by
      funext k
      by_cases hk : k = l
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk, lieProj]
    have h2 : fderiv ℝ φ U (Pi.single l (lieProj (X * (U l)ᴴ) * U l)) =
        inn (grad φ U l) (lieProj (X * (U l)ᴴ) * U l) := by
      rw [grad, inn_sharp, Laplace.restrictFactor_apply]
    have h3 : inn (grad φ U l) (lieProj (X * (U l)ᴴ) * U l) =
        inn (grad φ U l * (U l)ᴴ) (lieProj (X * (U l)ᴴ)) := by
      rw [inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        trace_mul_comm, Matrix.mul_assoc]
    have h4 : inn (groupGrad φ U l * U l) X = inn (groupGrad φ U l) (X * (U l)ᴴ) := by
      rw [inn, inn, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [h1, h2, h3, inn_lieProj_comm, h4, groupGrad]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hg, norm_mul_unitary (coeLinks_right u l)]

end LGT.Orbifold
