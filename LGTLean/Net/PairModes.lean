/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairDual

/-!
# The spectrum of permutation-invariant matrices on ordered pairs

Let `I` be a finite ordered set with `d ≥ 2` elements. The Hermitian matrices on the ordered pairs
of distinct elements that are invariant under the permutations of `I` and under the reversal of all
pairs are the matrices `pairOperator I c` with five real parameters `c = (x, y, z, u, v)`; see
`LGTLean/Net/PairCommutant.lean`. They have an even and an odd block, for the functions that are
symmetric or antisymmetric under the reversal of a pair. This file gives the eigenvalues, which are
independent of the choice of `c` in their multiplicities:

* even, constant functions: `x + 2 (d - 1) y + d (d - 1) z / 2`, once;
* even, `g a + g b` with `∑ g = 0`: `x + (d - 2) y`, with multiplicity `d - 1` (for `d ≥ 3`);
* the other even functions: `x`, with multiplicity `d (d - 1) / 2 - d` (zero for `d = 2`);
* odd, `g a - g b`: `u + d v`, with multiplicity `d - 1`;
* the other odd functions: `u`, with multiplicity `d (d - 1) / 2 - (d - 1)`.

Coinciding eigenvalues have the sum of the multiplicities. The result is stated as a factorization
of the characteristic polynomial. For `d = 2` the second kind does not occur, and the formulas with
subtraction in `ℕ` remain valid.

## Main definitions

* `ManyBody.PairMode`: the five kinds of functions, with `PairMode.multiplicity`, `PairMode.energy`
  and the product `PairMode.polynomial`.

## Main results

* `ManyBody.charpoly_pairOperator`: the characteristic polynomial.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

/-- The five kinds of eigenfunctions of an invariant matrix on ordered pairs `(a, b)`: for the even
ones the constants (`evenUniform`), the functions `g a + g b` with `∑ g = 0` (`evenStandard`) and
their orthogonal complement (`evenResidual`); for the odd ones the functions `g a - g b`
(`oddStandard`) and their orthogonal complement (`oddResidual`). -/
inductive PairMode
  | evenUniform
  | evenStandard
  | evenResidual
  | oddStandard
  | oddResidual
  deriving DecidableEq, Fintype

namespace PairMode

/-- The dimension of the space of functions of each kind, for a set with `d ≥ 2` elements. -/
def multiplicity (d : ℕ) : PairMode → ℕ
  | .evenUniform => 1
  | .evenStandard => min d (d.choose 2) - 1
  | .evenResidual => d.choose 2 - d
  | .oddStandard => d - 1
  | .oddResidual => d.choose 2 - (d - 1)

/-- The eigenvalue of `pairOperator I c` on the functions of each kind, for a set with `d` elements.
-/
def energy (d : ℕ) (c : PairCoefficients) : PairMode → ℝ
  | .evenUniform => c.x + 2 * (d - 1) * c.y + d * (d - 1) / 2 * c.z
  | .evenStandard => c.x + (d - 2) * c.y
  | .evenResidual => c.x
  | .oddStandard => c.u + c.v * d
  | .oddResidual => c.u

/-- `d - 1 ≤ d (d - 1) / 2` for `d ≥ 2`. -/
theorem count_le (d : ℕ) (hd : 2 ≤ d) : d - 1 ≤ d.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_right (d - 1) hd
  omega

/-- `d ≤ d (d - 1) / 2` for `d ≥ 3`. -/
theorem count_ge (d : ℕ) (hd : 3 ≤ d) : d ≤ d.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_left d (show 2 ≤ d - 1 by omega)
  omega

/-- For `d ≥ 3` the even functions `g a + g b` with `∑ g = 0` have dimension `d - 1`. -/
theorem standard_dim {d : ℕ} (hd : 3 ≤ d) : multiplicity d .evenStandard = d - 1 := by
  rw [multiplicity, min_eq_left (count_ge _ hd)]

/-- The factor `(X - energy) ^ multiplicity` of one kind. -/
def factor (d : ℕ) (c : PairCoefficients) (j : PairMode) : ℂ[X] :=
  (X - C (energy d c j : ℂ)) ^ multiplicity d j

/-- The product of the factors of the five kinds. -/
def polynomial (d : ℕ) (c : PairCoefficients) : ℂ[X] :=
  (factor d c .evenResidual * (factor d c .evenUniform * factor d c .evenStandard)) *
    (factor d c .oddResidual * factor d c .oddStandard)

/-- The eigenvalue of a kind with positive multiplicity is a root of the product polynomial. -/
theorem isRoot {d : ℕ} (c : PairCoefficients) {j : PairMode} (hj : 0 < multiplicity d j) :
    (polynomial d c).IsRoot (energy d c j : ℂ) := by
  have he : (factor d c j).eval (energy d c j : ℂ) = 0 := by
    simp [factor, zero_pow hj.ne']
  rw [Polynomial.IsRoot, polynomial]
  cases j <;> simp only [eval_mul, he, zero_mul, mul_zero]

end PairMode

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- For `d = |I| ≥ 2`, the characteristic polynomial of the even block is `(X - x) ^ (d(d-1)/2 - d)
(X - (x + 2 (d - 1) y + d (d - 1) z / 2)) (X - (x + (d - 2) y)) ^ m` with `m = min d (d(d-1)/2) -
1`. -/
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

/-- For `d = |I| ≥ 2`, the characteristic polynomial of the odd block is
`(X - u) ^ (d(d-1)/2 - (d - 1)) (X - (u + d v)) ^ (d - 1)`. -/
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

/-- **The spectrum of an invariant matrix on ordered pairs.** For `|I| ≥ 2` the characteristic
polynomial of `pairOperator I c` is the product of `(X - energy) ^ multiplicity` over the five kinds
of functions. -/
theorem charpoly_pairOperator (h : 2 ≤ Fintype.card I) (c : PairCoefficients) :
    (pairOperator I c).charpoly = PairMode.polynomial (Fintype.card I) c := by
  rw [pairOperator, charpoly_parityLift, charpoly_pairEven h, charpoly_pairOdd h]
  simp only [PairMode.polynomial, PairMode.factor, PairMode.energy, PairMode.multiplicity, pow_one]

/-- For `|I| ≥ 2`, the energy of every kind with positive multiplicity belongs to the spectrum of
`pairOperator I c`. -/
theorem mem_spectrum_pairOperator (h : 2 ≤ Fintype.card I) (c : PairCoefficients)
    {j : PairMode} (hj : 0 < PairMode.multiplicity (Fintype.card I) j) :
    (PairMode.energy (Fintype.card I) c j : ℂ) ∈ spectrum ℂ (pairOperator I c) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_pairOperator h]
  exact PairMode.isRoot c hj

end ManyBody

end
