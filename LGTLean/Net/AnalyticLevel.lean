/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticImplicit
import LGTLean.Net.MatrixRayleigh
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analyticity of a simple real eigenvalue

Let `A(y)` be a complex square matrix whose entries are real analytic functions of a parameter `y`
in a real Banach space, and let `E(y)` be a real eigenvalue of `A(y)` that is continuous at `x` and
defined near `x`. If `E(x)` is a simple root of the characteristic polynomial of `A(x)`, then `E` is
real analytic at `x`. The matrices need not be Hermitian.

The complex equation `χ_{A(y)}(E) = 0` is divided by the nonzero derivative `χ'_{A(x)}(E(x))`; its
real part is then a real equation whose derivative with respect to `E` is one, and the analytic
implicit function theorem applies.

## Main results

* `LGT.analyticAt_simple_eigenvalue`: the statement above.
-/

open Filter Matrix Polynomial Finset

noncomputable section

namespace LGT

open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem analyticAt_det_entries {A : V → Matrix I I ℂ} {x : V}
    (h : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ h (σ i) i)

/-- **Analyticity of a simple eigenvalue.** Let the entries of `A(y)` be real analytic at `x`, let
the real function `E` be continuous at `x`, and suppose that `E(y)` is an eigenvalue of `A(y)` for
all `y` near `x` and that `E(x)` is a simple root of the characteristic polynomial of `A(x)`. Then
`E` is real analytic at `x`. -/
theorem analyticAt_simple_eigenvalue [CompleteSpace V] {A : V → Matrix I I ℂ} {x : V}
    (h : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) {E : V → ℝ} (hc : ContinuousAt E x)
    (he : ∀ᶠ y in 𝓝 x, (E y : ℂ) ∈ spectrum ℂ (A y))
    (hs : (A x).charpoly.rootMultiplicity (E x : ℂ) = 1) : AnalyticAt ℝ E x := by
  let P := (A x).charpoly
  let d := (derivative P).eval (E x : ℂ)
  have hd : d ≠ 0 := by
    intro hd
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp he.self_of_nhds
    have h₁ := (one_lt_rootMultiplicity_iff_isRoot (A x).charpoly_monic.ne_zero).mpr ⟨hr, hd⟩
    exact lt_irrefl 1 (hs ▸ h₁)
  let g (p : V × ℝ) := (starRingEnd ℂ d * (A p.1).charpoly.eval (p.2 : ℂ)).re
  have hg : AnalyticAt ℝ g (x, E x) := by
    have hdet : AnalyticAt ℝ (fun p : V × ℝ ↦ (A p.1).charpoly.eval (p.2 : ℂ)) (x, E x) := by
      simp_rw [Matrix.eval_charpoly]
      refine analyticAt_det_entries fun i j ↦ ?_
      simp only [Matrix.sub_apply, Matrix.scalar_apply]
      have hat : AnalyticAt ℝ (fun p : V × ℝ ↦ A p.1 i j) (x, E x) :=
        AnalyticAt.comp (g := fun y ↦ A y i j) (f := Prod.fst) (x := (x, E x))
          (h i j) analyticAt_fst
      by_cases hij : i = j
      · subst j
        simp only [diagonal_apply_eq]
        exact ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd).sub
          hat
      · simp only [diagonal_apply_ne _ hij]
        exact analyticAt_const.sub hat
    exact (Complex.reCLM.analyticAt _).comp
      ((analyticAt_const (v := starRingEnd ℂ d)).mul hdet)
  have h₁ : HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ d * P.eval z) (starRingEnd ℂ d * d)
      (E x : ℂ) := (P.hasDerivAt _).const_mul _
  refine analyticAt_of_implicit hg ?_ h₁.real_of_complex hc ?_
  · rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  · filter_upwards [he] with y hy
    have h₀ : (A y).charpoly.eval (E y : ℂ) = 0 := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hy
    simp [g, h₀]

end LGT

end
