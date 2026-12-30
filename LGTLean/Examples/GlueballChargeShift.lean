/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballBoundary
import LGTLean.Examples.GlueballHoppingThree

/-!
# The two charge thresholds through second order

For three colours the opposite orientation of the same plaquette is
reached at first order. On removing this term the remaining quadratic
matrix has the same incidence formula as at four or more colours. In
particular, the two sectors can be treated together even if their order
in energy changes.

At three colours the alternating pair is already in the electric level
being studied. Its denominator in `parallelReturn` vanishes and its
contribution to the reduced resolvent is zero. The identity below is
checked against the separate three-colour calculation of
`IsLinkBasis.resolventForm_self_three` through `glueballMatrixThree`.
-/

open Matrix LGT.CompactGroup LGT.FluxTail LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N L D : ℕ} [NeZero L]

/-- First-order shift in one charge sector at uniform coupling `-x`. -/
def parityLinear (N : ℕ) (x : ℝ) (r : Bool) : ℝ :=
  if N = 3 then -bandSign r * x else 0

/-- Shift of the least energy in the sector, through order two. -/
def parityThreshold (N D : ℕ) (a x : ℝ) (r : Bool) : ℝ :=
  parityLinear N x r + parityMinimum N D r * (x ^ 2 / a)

theorem orientedCorrection_flip (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (p : PlaquetteIndex L D) (s : Bool) (q : PlaquetteIndex L D) (s' : Bool) :
    orientedCorrection N a (fun _ ↦ -(x : ℂ)) (p, !s) (q, !s') =
      orientedCorrection N a (fun _ ↦ -(x : ℂ)) (p, s) (q, s') := by
  rw [orientedCorrection]
  split
  · exact glueballMatrixThree_flipLoop hL a x (p, s) (q, s')
  · exact glueballMatrix_flip hL N a x p s q s'

private theorem glueballMatrixThree_eq (hL : 3 ≤ L) (a x : ℝ)
    (i j : PlaquetteIndex L D × Bool) :
    glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j =
      (if i = flipLoop j then -(x : ℂ) else 0) +
        glueballMatrix 3 a (fun _ ↦ -(x : ℂ)) i j := by
  have h₁ : singleSquareShift 3 = 23 / 80 := by
    norm_num [singleSquareShift, parallelReturn, neutralReturn, fundamentalCasimir,
      antisymmetricCasimir]
  have h₂ : parallelExchange 3 + oppositeExchange 3 = 11 / 612 := by
    norm_num [parallelExchange, oppositeExchange, fundamentalCasimir]
  have h₃ : orientationShift 3 = 3 / 80 := by
    norm_num [orientationShift, neutralReturn, fundamentalCasimir]
  rw [glueballMatrixThree_const_neg hL, glueballMatrix_const_neg hL, h₁, h₂, h₃]
  obtain ⟨p, s⟩ := i
  obtain ⟨q, t⟩ := j
  by_cases hp : p = q
  · subst q
    cases s <;> cases t <;> simp [flipLoop]
  · simp [hp, sharedCorrection, flipLoop]

/-- Removing the linear scalar leaves the corresponding block of the
same quadratic matrix for every colour. -/
theorem parityMatrix_orientedCorrection (hL : 3 ≤ L) (N : ℕ) (a x : ℝ) (r : Bool) :
    parityMatrix (orientedCorrection (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) r =
      (parityLinear N x r : ℂ) • 1 +
        parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r := by
  by_cases h : N = 3
  · subst N
    ext p q
    simp only [orientedCorrection, ↓reduceIte, parityMatrix, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, glueballMatrixThree_eq hL, flipLoop,
      parityLinear]
    by_cases hp : p = q <;> simp [hp]
    ring
  · simp [orientedCorrection, parityLinear, h]

/-- The eigenvalue shifts within a charge sector, with multiplicity. -/
def chargeShifts (hL : 3 ≤ L) (N D : ℕ) (a x : ℝ) (r : Bool) : PlaquetteIndex L D → ℝ :=
  (isHermitian_parityMatrix (isHermitian_orientedCorrection N a (fun _ ↦ -(x : ℂ)))
    (orientedCorrection_flip hL N a x) r).eigenvalues

/-- **The lowest predicted energy in either charge sector.** No ordering
of the two thresholds is needed. -/
theorem isLeast_chargeShifts (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (x : ℝ) (r : Bool) :
    IsLeast (Set.range (chargeShifts hL N D a x r)) (parityThreshold N D a x r) := by
  let A := parityMatrix (orientedCorrection (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) r
  let B := parityMatrix (glueballMatrix (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) r
  have ha' : A.IsHermitian := isHermitian_parityMatrix (isHermitian_orientedCorrection _ _ _)
    (orientedCorrection_flip hL N a x) r
  have hb : B.IsHermitian := isHermitian_parityMatrix (isHermitian_glueballMatrix _ _ _)
    (glueballMatrix_flip hL N a x) r
  let b := parityLinear N x r
  have he : A = algebraMap ℂ _ (b : ℂ) + B := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact parityMatrix_orientedCorrection hL N a x r
  have hmem {P : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ}
      (hP : P.IsHermitian) (y : ℝ) :
      y ∈ Set.range hP.eigenvalues ↔ (y : ℂ) ∈ spectrum ℂ P := by
    rw [hP.spectrum_eq_image_range]
    exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨_, h, e⟩ ↦ Complex.ofReal_injective e ▸ h⟩
  have hs (y : ℝ) : b + y ∈ Set.range ha'.eigenvalues ↔ y ∈ Set.range hb.eigenvalues := by
    rw [hmem, hmem, he, Complex.ofReal_add, add_comm (b : ℂ), spectrum.add_mem_add_iff]
  have hm := isLeast_parityMatrix hN hD hL ha x r
  constructor
  · exact (hs _).2 hm.1
  · intro y hy
    have hh := hm.2 ((hs (y - b)).1 (by rwa [add_sub_cancel]))
    change b + _ ≤ y
    linarith

theorem parityThreshold_three_even (D : ℕ) (a x : ℝ) :
    parityThreshold 3 D a x false = -x + massCoefficientThree D * (x ^ 2 / a) := by
  norm_num [parityThreshold, parityLinear, parityMinimum, parityLower, parityDiagonal,
    parityHopping, bandSign, singleSquareShift, parallelReturn, neutralReturn, fundamentalCasimir,
    antisymmetricCasimir, orientationShift, parallelExchange, oppositeExchange,
    massCoefficientThree]
  left
  ring

theorem parityThreshold_three_odd (D : ℕ) (a x : ℝ) :
    parityThreshold 3 D a x true = x + (11 * (25 - 8 * D) / 612) * (x ^ 2 / a) := by
  norm_num [parityThreshold, parityLinear, parityMinimum, parityDiagonal, parityHopping,
    bandSign, singleSquareShift, parallelReturn, neutralReturn, fundamentalCasimir,
    antisymmetricCasimir, orientationShift, parallelExchange, oppositeExchange]
  left
  ring

end LGT.YangMills
