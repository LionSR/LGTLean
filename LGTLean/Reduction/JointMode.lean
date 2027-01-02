/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.RelativeMatching
import LGTLean.Net.GramTrial

/-!
# Pairs of eigenvalues of two matrices in all linear combinations

Let `A`, `S` be complex matrices. The pair `(x, y)` is a joint mode, `IsJointMode A S x y`, if
`a x + b y` is an eigenvalue of `a A + b S` for all real `a`, `b`; a common eigenvector gives such a
pair, but the condition can be checked on characteristic polynomials alone. Every lower bound of the
form `a Re ⟪v, A v⟫ + b Re ⟪v, S v⟫ ≥ c ‖v‖²` then gives `a x + b y ≥ c`. In particular a comparison
of the forms of `A` and `S` (`IsFormComparison A S m r δ η`,
`LGTLean/Reduction/RelativeMatching.lean`) gives

    |x - y| ≤ δ,    |(x - m) - (y - r)| ≤ η (y - r).

## Main definitions

* `LGT.IsJointMode`.

## Main results

* `LGT.IsJointMode.lower`, `LGT.IsJointMode.compare`.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

variable {I : Type*} [Fintype I] [DecidableEq I] {A S : Matrix I I ℂ} {x y m r δ η : ℝ}

/-- For all real `a`, `b` the number `a x + b y` is an eigenvalue of `a A + b S`. -/
def IsJointMode (A S : Matrix I I ℂ) (x y : ℝ) : Prop :=
  ∀ a b : ℝ, ((a * x + b * y : ℝ) : ℂ) ∈ spectrum ℂ ((a : ℂ) • A + (b : ℂ) • S)

omit [DecidableEq I] in
/-- A real factor of the matrix is a factor of the real part of its form. -/
theorem formRe_smul_real (A : Matrix I I ℂ) (v : I → ℂ) (a : ℝ) :
    formRe ((a : ℂ) • A) v = a * formRe A v := by
  rw [formRe, formRe, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- A lower bound `c` of the form of `a A + b S` is a lower bound of `a x + b y`. -/
theorem IsJointMode.lower (h : IsJointMode A S x y) (a b c : ℝ)
    (h₁ : ∀ v, c * normSqSum v ≤ a * formRe A v + b * formRe S v) :
    c ≤ a * x + b * y := by
  have he := le_re_spectrum_form (c := c) (fun v ↦ by
    rw [formRe_add, formRe_smul_real, formRe_smul_real]
    exact h₁ v) (h a b)
  exact he

/-- If the forms of `A` and `S` differ by at most `δ ‖v‖²`, and relative to the energies `m` and `r`
by at most the relative error `η`, then the same bounds hold for the numbers `x` and `y` of a joint
mode. No condition on the sign or the size of `δ` and `η` is needed. -/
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
