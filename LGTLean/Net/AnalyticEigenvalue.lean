/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# A simple root of a characteristic polynomial depends analytically on the matrix

We take the entries of the matrix as independent complex variables. The implicit
function theorem gives both a branch of the spectrum and local uniqueness among
all nearby roots. No normality assumption on the matrix is needed.
-/

open Filter Matrix Topology
open scoped ContDiff

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Evaluating the characteristic polynomial is analytic in the
matrix entries and in the spectral parameter jointly. -/
theorem contDiff_eval_charpoly :
    ContDiff ℂ ω (fun p : (Q → Q → ℂ) × ℂ ↦ (Matrix.of p.1).charpoly.eval p.2) := by
  simp only [Matrix.eval_charpoly, Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  refine contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply]
  split <;> fun_prop

private theorem invertible_of_one_ne_zero (T : ℂ →L[ℂ] ℂ) (h : T 1 ≠ 0) :
    T.IsInvertible := by
  have he : ∀ z, T z = z * T 1 := fun z ↦ by
    simpa using T.map_smul z (1 : ℂ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (T 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    change T ((T 1)⁻¹ * z) = z
    rw [he]
    field_simp
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    change (T 1)⁻¹ * T z = z
    rw [he z]
    field_simp

/-- Near a simple eigenvalue `z` of `A` the spectral equation is exactly the graph
of an analytic function of the entries. -/
theorem exists_analytic_eigenvalue {A : Matrix Q Q ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ A) (hs : Polynomial.rootMultiplicity z A.charpoly = 1) :
    ∃ f : (Q → Q → ℂ) → ℂ, AnalyticAt ℂ f A ∧ f A = z ∧
      (∀ᶠ B in 𝓝 (A : Q → Q → ℂ), f B ∈ spectrum ℂ (Matrix.of B)) ∧
      ∀ᶠ p in 𝓝 ((fun i j ↦ A i j), z), p.2 ∈ spectrum ℂ (Matrix.of p.1) ↔ f p.1 = p.2 := by
  let F := fun p : (Q → Q → ℂ) × ℂ ↦ (Matrix.of p.1).charpoly.eval p.2
  let a : (Q → Q → ℂ) × ℂ := (A, z)
  have hc : ContDiffAt ℂ ω F a := contDiff_eval_charpoly.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have h0 := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz
  have hF : F a = 0 := h0
  have hd : (Polynomial.derivative A.charpoly).eval z ≠ 0 := by
    intro h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot A.charpoly_monic.ne_zero).2
      ⟨h0, h⟩
    exact this.ne hs.symm
  have hi : (fderiv ℂ F a ∘L .inr ℂ (Q → Q → ℂ) ℂ).IsInvertible := by
    apply invertible_of_one_ne_zero
    have h1 := (hasDerivAt_const (F := Q → Q → ℂ) z A).prodMk (hasDerivAt_id' z)
    have h2 := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt z h1
    have h3 := h2.unique (A.charpoly.hasDerivAt z)
    exact h3 ▸ hd
  refine ⟨hc.implicitFunction hn hi, (hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi, ?_, ?_⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with B hB
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hB.trans hF
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with p hp
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    rw [hF] at hp
    exact hp

end LGT
