/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ModesThree
import LGTLean.Models.YangMills.RelativeThree
import LGTLean.Net.PairModes

/-!
# Five explicit second-order energies on the momentum diagonal

The two Gram factors have constant amplitudes here. In particular
each predicted energy is affine in the common cosine.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open PairMode

theorem affineGram_pair_constant (s : ℂ) (x y : ℝ) (z : ℂ) :
    affineGram x y (pairFactor s (fun _ : Fin D ↦ z)) =
      affineGram x (y * ‖z‖ ^ 2) (pairFactor s (fun _ ↦ 1)) := by
  have h : pairFactor s (fun _ : Fin D ↦ z) = z • pairFactor s (fun _ ↦ 1) := by
    ext p i
    simp only [pairFactor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h, affineGram, affineGram, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, Complex.star_def, Complex.mul_conj',
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- The five coefficients of the second-order model on the diagonal. -/
def diagonalModelThree (D : ℕ) (a β t : ℝ) : PairCoefficients :=
  ⟨evenCenter D a β, evenHopping a β * (2 + 2 * Real.cos t), 0,
    oddCenter D a β, oddHopping a β * (2 - 2 * Real.cos t)⟩

theorem blochThree_diagonal (D : ℕ) (a β t : ℝ) :
    blochThree a β (fun _ : Fin D ↦ (t : ℂ)) =
      pairOperator (Fin D) (diagonalModelThree D a β t) := by
  have hp : ‖1 + Complex.exp (Complex.I * t)‖ ^ 2 = 2 + 2 * Real.cos t :=
    norm_sq_plusWave (fun _ : Fin 1 ↦ t) 0
  have hm : ‖1 - Complex.exp (Complex.I * t)‖ ^ 2 = 2 - 2 * Real.cos t :=
    norm_sq_minusWave (fun _ : Fin 1 ↦ t) 0
  rw [blochThree, evenThree_factor a β (fun _ ↦ t), oddThree_factor a β (fun _ ↦ t)]
  unfold plusWave minusWave
  rw [affineGram_pair_constant _ _ _ (1 + Complex.exp (Complex.I * t)),
    affineGram_pair_constant _ _ _ (1 - Complex.exp (Complex.I * t)), hp, hm]
  simp only [pairOperator, pairEven,
    diagonalModelThree, pairIncidence, pairOdd, Complex.ofReal_zero]
  rw [show (Matrix.of (fun _ _ ↦ (0 : ℂ)) : Matrix (Directions D) (Directions D) ℂ) = 0 from rfl,
    add_zero]

/-- Rate of increase per unit of `1 - cos(t)`, in model units. -/
def diagonalSlope (D : ℕ) : PairMode → ℝ
  | .evenUniform => 4 * (D - 1)
  | .evenStandard => 2 * (D - 2)
  | .evenResidual => 0
  | .oddStandard => 5 / 11 * D
  | .oddResidual => 0

theorem diagonalModelThree_sub (D : ℕ) (a β x y : ℝ) (j : PairMode) :
    energy D (diagonalModelThree D a β x) j - energy D (diagonalModelThree D a β y) j =
      diagonalSlope D j * weightThree a β * (Real.cos y - Real.cos x) := by
  cases j <;>
    simp only [energy, diagonalSlope, diagonalModelThree, evenHopping, oddHopping, weightThree] <;>
    ring

theorem diagonalModelThree_rest (hD : 2 ≤ D) (a β : ℝ) (j : PairMode) :
    energy D (diagonalModelThree D a β 0) j - evenThreshold D a β =
      match j with
      | .evenUniform => 0
      | .evenStandard => 4 * D * weightThree a β
      | .evenResidual => 8 * (D - 1) * weightThree a β
      | .oddStandard | .oddResidual => oddCenter D a β - evenThreshold D a β := by
  have hd : 1 ≤ D := by omega
  cases j <;> simp only [energy, diagonalModelThree, Real.cos_zero, evenThreshold_eq hd,
    Nat.cast_sub hd, Nat.cast_one, evenHopping, weightThree] <;> ring

end LGT.YangMills

end
