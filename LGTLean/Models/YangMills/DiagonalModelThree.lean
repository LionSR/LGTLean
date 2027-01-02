/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ModesThree
import LGTLean.Models.YangMills.RelativeThree
import LGTLean.Net.PairModes

/-!
# The second-order one-glueball energies of `SU(3)` at momenta `(t, …, t)`

Setting: `blochThree a β k` is the matrix of the one-glueball Hamiltonian of the `SU(3)` lattice
gauge theory in `D` dimensions at the momentum `k`, to second order in the coupling `β` of the
plaquettes, with `a` the coefficient of the electric energy. Its rows are indexed by a pair of
directions and an orientation. At `k = (t, …, t)` it commutes with the permutations of the axes,
and its eigenspaces are found from the representation theory of the symmetric group: `PairMode`
lists five families of eigenvectors. Those that are even under the reversal of the orientation are
the constant vector (`evenUniform`), a copy of the standard representation (`evenStandard`) and
the rest (`evenResidual`); the odd ones are the standard representation (`oddStandard`) and the
rest (`oddResidual`).

Such a matrix is given by five numbers (`PairCoefficients`, `pairOperator`), and
`PairMode.energy D c j` is the eigenvalue of the family `j`. This file computes the numbers for
`blochThree`, and shows that every eigenvalue is an affine function of `cos t`. With
`w = (11/612) β² / a` (`weightThree`),

`energy_j(t) - energy_j(t') = s_j w (cos t' - cos t)`,

with the slopes `s_j = 4 (D - 1), 2 (D - 2), 0, 5 D / 11, 0`.

## Main definitions

* `LGT.YangMills.diagonalModelThree`, `LGT.YangMills.diagonalSlope`

## Main results

* `LGT.YangMills.blochThree_diagonal`, `LGT.YangMills.diagonalModelThree_sub`,
  `LGT.YangMills.diagonalModelThree_rest`
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open PairMode

/-- Let `B_z` be the matrix `pairFactor s` with all amplitudes equal to `z`. Then
`x + y B_z B_z† = x + y |z|² B_1 B_1†`. -/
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

/-- The five coefficients of the second-order matrix at the momentum `(t, …, t)`: the diagonal and
the hopping `evenHopping a β * (2 + 2 cos t)` in the even sector, zero for disjoint pairs of
directions, and the diagonal and the hopping `oddHopping a β * (2 - 2 cos t)` in the odd sector.
-/
def diagonalModelThree (D : ℕ) (a β t : ℝ) : PairCoefficients :=
  ⟨evenCenter D a β, evenHopping a β * (2 + 2 * Real.cos t), 0,
    oddCenter D a β, oddHopping a β * (2 - 2 * Real.cos t)⟩

/-- At the momentum `(t, …, t)` the second-order matrix is the permutation-invariant matrix with
the coefficients `diagonalModelThree D a β t`. -/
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
  rw [show (Matrix.of (fun _ _ ↦ (0 : ℂ)) : Matrix (Plane D) (Plane D) ℂ) = 0 from rfl,
    add_zero]

/-- The slopes `s_j` of the five energies as functions of `-cos t`, in units of
`weightThree a β = (11/612) β² / a`. -/
def diagonalSlope (D : ℕ) : PairMode → ℝ
  | .evenUniform => 4 * (D - 1)
  | .evenStandard => 2 * (D - 2)
  | .evenResidual => 0
  | .oddStandard => 5 / 11 * D
  | .oddResidual => 0

/-- The energies at the momenta `(x, …, x)` and `(y, …, y)` differ by
`s_j weightThree(a, β) (cos y - cos x)`, with `s_j = diagonalSlope D j`. -/
theorem diagonalModelThree_sub (D : ℕ) (a β x y : ℝ) (j : PairMode) :
    energy D (diagonalModelThree D a β x) j - energy D (diagonalModelThree D a β y) j =
      diagonalSlope D j * weightThree a β * (Real.cos y - Real.cos x) := by
  cases j <;>
    simp only [energy, diagonalSlope, diagonalModelThree, evenHopping, oddHopping, weightThree] <;>
    ring

/-- The five energies at zero momentum, measured from the lowest even energy
`evenThreshold D a β`, for `D ≥ 2`. -/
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
