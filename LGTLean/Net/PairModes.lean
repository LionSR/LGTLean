/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairDual

/-!
# The five spectral factors of oriented pairs

Every matrix in the five-parameter family has the same labelled
multiplicities. A zero exponent omits a representation in small
dimension. Coincident energies contribute with the sum of their
multiplicities. All formulas include dimension two.
This file belongs in QICLean.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

/-- The natural, standard and residual subspaces in the two parities. -/
inductive PairMode
  | evenUniform
  | evenStandard
  | evenResidual
  | oddStandard
  | oddResidual
  deriving DecidableEq, Fintype

namespace PairMode

/-- Dimension of the labelled space. -/
def multiplicity (d : ℕ) : PairMode → ℕ
  | .evenUniform => 1
  | .evenStandard => min d (d.choose 2) - 1
  | .evenResidual => d.choose 2 - d
  | .oddStandard => d - 1
  | .oddResidual => d.choose 2 - (d - 1)

/-- Evaluation of a mode requires a constant number of arithmetic operations. -/
def energy (d : ℕ) (c : PairCoefficients) : PairMode → ℝ
  | .evenUniform => c.x + 2 * (d - 1) * c.y + d * (d - 1) / 2 * c.z
  | .evenStandard => c.x + (d - 2) * c.y
  | .evenResidual => c.x
  | .oddStandard => c.u + c.v * d
  | .oddResidual => c.u

theorem count_le (d : ℕ) (hd : 2 ≤ d) : d - 1 ≤ d.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_right (d - 1) hd
  omega

theorem count_ge (d : ℕ) (hd : 3 ≤ d) : d ≤ d.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_left d (show 2 ≤ d - 1 by omega)
  omega

theorem standard_dim {d : ℕ} (hd : 3 ≤ d) : multiplicity d .evenStandard = d - 1 := by
  rw [multiplicity, min_eq_left (count_ge _ hd)]

/-- An individual factor, with multiplicity. -/
def factor (d : ℕ) (c : PairCoefficients) (j : PairMode) : ℂ[X] :=
  (X - C (energy d c j : ℂ)) ^ multiplicity d j

/-- The product keeps parity visible even when the roots coincide. -/
def polynomial (d : ℕ) (c : PairCoefficients) : ℂ[X] :=
  (factor d c .evenResidual * (factor d c .evenUniform * factor d c .evenStandard)) *
    (factor d c .oddResidual * factor d c .oddStandard)

theorem isRoot {d : ℕ} (c : PairCoefficients) {j : PairMode} (hj : 0 < multiplicity d j) :
    (polynomial d c).IsRoot (energy d c j : ℂ) := by
  have he : (factor d c j).eval (energy d c j : ℂ) = 0 := by
    simp [factor, zero_pow hj.ne']
  rw [Polynomial.IsRoot, polynomial]
  cases j <;> simp only [eval_mul, he, zero_mul, mul_zero]

end PairMode

variable {I : Type*} [LinearOrder I] [Fintype I]

theorem charpoly_pairEven (h : 2 ≤ Fintype.card I) (x y z : ℝ) :
    let d := Fintype.card I
    (pairEven I x y z).charpoly =
      (X - C (x : ℂ)) ^ (d.choose 2 - d) *
        ((X - C ((x + 2 * (d - 1) * y + d * (d - 1) / 2 * z : ℝ) : ℂ)) *
          (X - C ((x + (d - 2) * y : ℝ) : ℂ)) ^ (min d (d.choose 2) - 1)) := by
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I) (X_sub_C_ne_zero (x : ℂ)))
  rw [charpoly_pairEven_dual x y z (by omega)]
  rcases h.eq_or_lt with he | he
  · rw [← he]
    norm_num
    ring
  · have h1 := PairMode.count_ge (Fintype.card I) he
    conv_rhs => rw [min_eq_left h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]

theorem charpoly_pairOdd (h : 2 ≤ Fintype.card I) (u v : ℝ) :
    let d := Fintype.card I
    (pairOdd I u v).charpoly =
      (X - C (u : ℂ)) ^ (d.choose 2 - (d - 1)) *
        (X - C ((u + v * d : ℝ) : ℂ)) ^ (d - 1) := by
  have h1 : Fintype.card I - 1 ≤ Fintype.card (PairIndex I) :=
    (PairMode.count_le _ h).trans_eq (card_pairIndex I).symm
  dsimp only
  rw [pairOdd, charpoly_pair_difference _ _ _ (by omega) h1, card_pairIndex]
  simp [normSqSum]

/-- **Exact factorization in all dimensions**. No discriminant
condition, numerical root ordering or choice of eigenbasis. -/
theorem charpoly_pairOperator (h : 2 ≤ Fintype.card I) (c : PairCoefficients) :
    (pairOperator I c).charpoly = PairMode.polynomial (Fintype.card I) c := by
  rw [pairOperator, charpoly_parityLift, charpoly_pairEven h, charpoly_pairOdd h]
  simp only [PairMode.polynomial, PairMode.factor, PairMode.energy, PairMode.multiplicity, pow_one]

theorem mem_spectrum_pairOperator (h : 2 ≤ Fintype.card I) (c : PairCoefficients)
    {j : PairMode} (hj : 0 < PairMode.multiplicity (Fintype.card I) j) :
    (PairMode.energy (Fintype.card I) c j : ℂ) ∈ spectrum ℂ (pairOperator I c) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_pairOperator h]
  exact PairMode.isRoot c hj

end ManyBody

end
