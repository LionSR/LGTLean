/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CenterSubsets.Counterexample

/-!
# The weight of a center subset without spatial hopping

Setting: staggered fermions with the gauge group `SU(3)` on the lattice with `4` time slices and
spatial extents `2 × 2`, at mass zero and chemical potential `μ`. The weight of a *center subset*
is the mean of the fermion determinant over the independent multiplication of all temporal links
by the centre `{1, ω, ω²}`, `ω = e^{2πi/3}`. If all links are `1`, then on the directions of
extent two the two hopping terms between neighbours cancel, and only the hopping in time remains.

The file proves that the weight of this configuration is `(20 + X + X⁻¹)⁴` with `X = e^{12 μ}`,
which is positive. The determinant over the three colours is the cube of the determinant of the
matrix `scalarDirac` on the `16` sites. The sum over the `3^16` choices of central elements is
done with the Laurent polynomials of `LGTLean/Models/CenterSubsets/PhasePolynomial.lean`, by
evaluation in the kernel. It is the weight of the additional planes in
`LGTLean/Models/CenterSubsets/AllLattices.lean`.

## Main definitions

* `LGT.CenterSubsets.freeReal`

## Main results

* `LGT.CenterSubsets.sum_det_scalarDirac_zero`, `LGT.CenterSubsets.freeReal_pos`
-/

open Finset Matrix

namespace LGT.CenterSubsets

/-- The expansion of `(20 + X + X⁻¹)⁴`, `X = q^12`, as a list of monomials in `q = e^μ`. -/
def freePoly : PPoly :=
  [⟨1, 0, -48, []⟩, ⟨80, 0, -36, []⟩, ⟨2404, 0, -24, []⟩, ⟨32240, 0, -12, []⟩,
    ⟨164806, 0, 0, []⟩, ⟨32240, 0, 12, []⟩, ⟨2404, 0, 24, []⟩, ⟨80, 0, 36, []⟩, ⟨1, 0, 48, []⟩]

/-- For spatial links equal to one, the part of the cubed determinant that survives the sum over
the central elements is `freePoly`. The first two statements say that all monomials have `16`
exponents, one for each temporal link. Proved by evaluation in the kernel. -/
theorem neutralPart_cube_zero :
    (∀ m ∈ cube (evenPoly fun _ _ ↦ 0), m.e.length = 16) ∧
      (∀ m ∈ cube (oddPoly fun _ _ ↦ 0), m.e.length = 16) ∧
      PPoly.collect (PPoly.neutralPart (cube (evenPoly fun _ _ ↦ 0))
        (cube (oddPoly fun _ _ ↦ 0)) ++ PPoly.smul (-1) freePoly) = [] := by
  decide +kernel

/-- The weight `(20 + e^{12 μ} + e^{-12 μ})⁴` without spatial hopping. -/
noncomputable def freeReal (μ : ℝ) : ℝ := (20 + Real.exp (12 * μ) + Real.exp (-(12 * μ))) ^ 4

theorem freeReal_pos (μ : ℝ) : 0 < freeReal μ := by unfold freeReal; positivity

/-- **The weight without spatial hopping**: the sum over the central factors `k` of the `16`
temporal links of `det(scalarDirac)³`, with spatial links equal to one, is
`3^16 (20 + e^{12 μ} + e^{-12 μ})⁴`. -/
theorem sum_det_scalarDirac_zero (μ : ℝ) :
    ∑ k : S422 → Fin 3, (scalarDirac (fun _ _ ↦ 0) μ k).det ^ 3 =
      3 ^ 16 * (freeReal μ : ℂ) := by
  have hx := Complex.exp_ne_zero μ
  have h1 : Complex.exp (12 * μ) = Complex.exp μ ^ (12 : ℕ) := by
    rw [← Complex.exp_natCast_mul]; norm_num
  have h2 : Complex.exp (-(12 * μ)) = (Complex.exp μ ^ (12 : ℕ))⁻¹ := by rw [Complex.exp_neg, h1]
  have hn (n : ℕ) : Complex.exp μ ^ (-(n : ℤ)) = (Complex.exp μ ^ n)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  have hp (n : ℕ) : Complex.exp μ ^ (n : ℤ) = Complex.exp μ ^ n := zpow_natCast _ _
  have e1 := hn 48
  have e2 := hn 36
  have e3 := hn 24
  have e4 := hn 12
  have e5 := hp 12
  have e6 := hp 24
  have e7 := hp 36
  have e8 := hp 48
  push_cast at e1 e2 e3 e4 e5 e6 e7 e8
  rw [sum_det_scalarDirac _ _ neutralPart_cube_zero, freeReal]
  simp only [freePoly, PPoly.eval_cons, PPoly.eval_nil, Mono.eval, phase, e1, e2, e3, e4, e5, e6,
    e7, e8, zpow_zero]
  push_cast
  rw [h1, h2]
  field_simp
  ring

end LGT.CenterSubsets
