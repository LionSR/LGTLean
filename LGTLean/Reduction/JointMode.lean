/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.RelativeMatching
import LGTLean.Net.GramTrial

/-!
# Following symmetry sectors through crossings

A simple test for a pair of energies to obey *every* linear form
comparison is that their linear combinations occur in the corresponding
matrix pencils. Polynomial factorizations verify this without a common
choice of eigenvectors. This file belongs in QICLean.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

variable {I : Type*} [Fintype I] [DecidableEq I] {A S : Matrix I I ℂ} {x y m r δ η : ℝ}

/-- A labelled energy of two operators, specified by their matrix pencil. -/
def IsJointMode (A S : Matrix I I ℂ) (x y : ℝ) : Prop :=
  ∀ a b : ℝ, ((a * x + b * y : ℝ) : ℂ) ∈ spectrum ℂ ((a : ℂ) • A + (b : ℂ) • S)

omit [DecidableEq I] in
theorem formRe_smul_real (A : Matrix I I ℂ) (v : I → ℂ) (a : ℝ) :
    formRe ((a : ℂ) • A) v = a * formRe A v := by
  rw [formRe, formRe, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem IsJointMode.lower (h : IsJointMode A S x y) (a b c : ℝ)
    (h₁ : ∀ v, c * normSqSum v ≤ a * formRe A v + b * formRe S v) :
    c ≤ a * x + b * y := by
  have he := le_re_spectrum_form (c := c) (fun v ↦ by
    rw [formRe_add, formRe_smul_real, formRe_smul_real]
    exact h₁ v) (h a b)
  exact he

/-- Both errors follow the label itself, including through crossings.
No positivity or smallness condition on the errors is required here. -/
theorem IsJointMode.compare (h : IsJointMode A S x y) (hc : IsFormComparison A S m r δ η) :
    |x - y| ≤ δ ∧ |(x - m) - (y - r)| ≤ η * (y - r) := by
  rw [abs_le, abs_le]
  have h1 := h.lower 1 (-1) (-δ) (fun v ↦ by linarith [(abs_le.mp (hc.absolute v)).1])
  have h2 := h.lower (-1) 1 (-δ) (fun v ↦ by linarith [(abs_le.mp (hc.absolute v)).2])
  have h3 := h.lower 1 (η - 1) (m + (η - 1) * r)
    (fun v ↦ by linarith [(abs_le.mp (hc.relative v)).1])
  have h4 := h.lower (-1) (1 + η) ((1 + η) * r - m)
    (fun v ↦ by linarith [(abs_le.mp (hc.relative v)).2])
  constructor <;> constructor <;> linarith

end LGT

end
