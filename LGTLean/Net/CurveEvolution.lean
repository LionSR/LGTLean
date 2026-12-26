/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.OperatorFlow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Solutions of the Schrödinger equation in a finite-dimensional space of algebraic states

A curve `χ` of algebraic states solves the Schrödinger equation of `K` if
`HasCurveDeriv χ (-i K χ)`, without a norm on the space (`LGT.IsSchroedingerCurve`). If it stays in
the span of finitely many orthonormal states `f x`, its coefficients are those of the exponential of
the matrix of `K` (`LGT.IsSchroedingerCurve.basisInner_eq`), and such a curve exists if the span is
invariant (`LGT.exists_isSchroedingerCurve`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Matrix ManyBody NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {X κ M : Type*} [Fintype X] [DecidableEq X] [AddCommGroup M] [Module ℂ M]
  {b : Module.Basis κ ℂ M}

/-- **A solution of the Schrödinger equation** `d/dt χ = -i K χ` in a space without a topology. -/
def IsSchroedingerCurve (K : Module.End ℂ M) (χ : ℝ → M) : Prop :=
  HasCurveDeriv χ fun t ↦ -Complex.I • K (χ t)

/-- The solution of a linear differential equation with constant coefficients. -/
theorem eq_exp_mulVec {A : Matrix X X ℂ} {c : ℝ → X → ℂ}
    (hc : ∀ t, HasDerivAt c (A *ᵥ c t) t) (t : ℝ) : c t = exp (t • A) *ᵥ c 0 := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ exp (s • -A)) (exp (t • -A) * -A) t := fun t ↦
    hasDerivAt_exp_smul_const (-A) t
  let L : Matrix X X ℂ →L[ℝ] (X → ℂ) →L[ℝ] (X → ℂ) :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := X → ℂ) (F' := X → ℂ)).toLinearMap ∘ₗ
        { toFun := fun B ↦ (Matrix.mulVecLin B).restrictScalars ℝ
          map_add' := fun B B' ↦ by ext; simp
          map_smul' := fun r B ↦ by ext; simp })
  have hL : ∀ B v, L B v = B *ᵥ v := fun B v ↦ rfl
  have hd : ∀ t, HasDerivAt (fun s ↦ L (exp (s • -A)) (c s)) 0 t := fun t ↦ by
    have h1 := ((L.hasFDerivAt.comp_hasDerivAt t (hexp t)).clm_apply (hc t))
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, hL]
    rw [← mulVec_mulVec, neg_mulVec, mulVec_neg, neg_add_cancel]
  have h1 := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0
  simp only [hL, zero_smul, exp_zero, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl A).neg_right.smul_right t).smul_left t), smul_neg, add_neg_cancel, exp_zero,
    one_mulVec]

section

variable {f : X → M} (hf : ∀ x y, basisInner b (f x) (f y) = if x = y then 1 else 0)
  {K : Module.End ℂ M}
include hf

/-- The expansion in an orthonormal family. -/
theorem eq_sum_basisInner {ψ : M} (hψ : ψ ∈ Submodule.span ℂ (Set.range f)) :
    ψ = ∑ x, basisInner b (f x) ψ • f x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hψ
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  simp [hf]

/-- **The coefficients of a solution** are those of the exponential of the matrix. -/
theorem IsSchroedingerCurve.basisInner_eq {χ : ℝ → M} (hχ : IsSchroedingerCurve K χ)
    (hspan : ∀ t, χ t ∈ Submodule.span ℂ (Set.range f)) (t : ℝ) (x : X) :
    basisInner b (f x) (χ t) =
      (exp (t • (-Complex.I • Matrix.of fun x y ↦ basisInner b (f x) (K (f y)))) *ᵥ
        fun y ↦ basisInner b (f y) (χ 0)) x := by
  refine congrFun (eq_exp_mulVec (c := fun t y ↦ basisInner b (f y) (χ t)) (fun t ↦ ?_) t) x
  refine hasDerivAt_pi.2 fun y ↦ ?_
  refine (((hχ.map (basisInner b (f y))).hasDerivAt t).congr_deriv ?_)
  rw [map_smul]
  conv_lhs => rw [eq_sum_basisInner hf (hspan t)]
  rw [smul_mulVec, Pi.smul_apply]
  refine congrArg (-Complex.I • ·) ?_
  rw [map_sum, map_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm, of_apply]

/-- **A solution exists** if the span is invariant. -/
theorem exists_isSchroedingerCurve (hK : ∀ x, K (f x) ∈ Submodule.span ℂ (Set.range f)) (S : X) :
    ∃ χ : ℝ → M, IsSchroedingerCurve K χ ∧ χ 0 = f S ∧
      ∀ t, χ t ∈ Submodule.span ℂ (Set.range f) := by
  set A : Matrix X X ℂ := Matrix.of fun x y ↦ basisInner b (f x) (K (f y)) with hA
  set U : ℝ → Matrix X X ℂ := fun t ↦ exp (t • (-Complex.I • A)) with hU
  have hU' : ∀ t, HasDerivAt U ((-Complex.I • A) * U t) t := fun t ↦
    hasDerivAt_exp_smul_const' (-Complex.I • A) t
  refine ⟨fun t ↦ ∑ x, U t x S • f x, ?_, ?_, fun t ↦ Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)⟩
  · have h1 : ∀ x t, HasDerivAt (fun t ↦ U t x S) (((-Complex.I • A) * U t) x S) t := fun x t ↦ by
      let ℓ : Matrix X X ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ B x S, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact ℓ.hasFDerivAt.comp_hasDerivAt t (hU' t)
    have h2 := HasCurveDeriv.sum Finset.univ fun x _ ↦ HasCurveDeriv.smul_const (h1 x) (f x)
    have h3 : (fun t ↦ ∑ x, ((-Complex.I • A) * U t) x S • f x) =
        fun t ↦ -Complex.I • K (∑ x, U t x S • f x) := funext fun t ↦ by
      have h4 : ∀ y, K (f y) = ∑ x, A x y • f x := fun y ↦ eq_sum_basisInner hf (hK y)
      simp only [map_sum, map_smul, h4, Finset.smul_sum, smul_smul, Matrix.mul_apply,
        Finset.sum_smul, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by congr 1; ring
    rw [IsSchroedingerCurve, ← h3]
    exact h2
  · simp [hU, Matrix.one_apply]

/-- **The transition amplitude** for an operator whose matrix is real up to a multiple of the
identity. -/
theorem IsSchroedingerCurve.norm_basisInner_eq {χ : ℝ → M} (hχ : IsSchroedingerCurve K χ)
    (hspan : ∀ t, χ t ∈ Submodule.span ℂ (Set.range f)) {H : Matrix X X ℝ} {C : ℝ}
    (hH : ∀ x y, basisInner b (f x) (K (f y)) = H x y + if x = y then (C : ℂ) else 0) {S : X}
    (hS : χ 0 = f S) (t : ℝ) (x : X) : ‖basisInner b (f x) (χ t)‖ =
      ‖exp ((t : ℂ) • (-Complex.I • H.map Complex.ofReal)) x S‖ := by
  have h1 : (fun y ↦ basisInner b (f y) (χ 0)) = Pi.single S 1 := funext fun y ↦ by
    rw [hS, hf, Pi.single_apply]
  have h2 : (Matrix.of fun x y ↦ basisInner b (f x) (K (f y))) =
      H.map Complex.ofReal + (C : ℂ) • 1 := by
    ext x y
    simp [hH, Matrix.one_apply]
  have h3 : t • (-Complex.I • (H.map Complex.ofReal + (C : ℂ) • (1 : Matrix X X ℂ))) =
      (t : ℂ) • (-Complex.I • H.map Complex.ofReal) +
        algebraMap ℂ (Matrix X X ℂ) (-(t * C : ℝ) * Complex.I) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_add, smul_add, ← Complex.coe_smul t,
      ← Complex.coe_smul t, smul_smul (-Complex.I), smul_smul (t : ℂ) (-Complex.I * C)]
    congr 2
    push_cast
    ring
  have h5 : exp ((t : ℂ) • (-Complex.I • H.map Complex.ofReal) +
      algebraMap ℂ (Matrix X X ℂ) (-(t * C : ℝ) * Complex.I)) =
        exp (-((t * C : ℝ) : ℂ) * Complex.I) •
          exp ((t : ℂ) • (-Complex.I • H.map Complex.ofReal)) := by
    rw [Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
      ← algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [hχ.basisInner_eq hf hspan, h1, h2, h3, h5, mulVec_single_one, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul, norm_mul]
  have h4 : ‖exp (-((t * C : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [h4, one_mul]

end

end LGT

end
