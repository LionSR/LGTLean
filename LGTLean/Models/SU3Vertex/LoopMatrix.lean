/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain
import LGTLean.Models.SU3Vertex.FactorSigns
import LGTLean.Net.InversePositive.FiveBand
import LGTLean.Net.InversePositive.LocalSigns

/-!
# The matrices of `T_A T_A†` and `T_B T_B†` on a sector

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The signed kets are `e_j = (-1) ^ j |x + j, y + n - j; t⟩`.

Let `T_s†` be the determinant of the irreducible creation operators of species `s`. The matrix
`Q.mat s n t` is the one of `T_s T_s†` in the signed kets, multiplied by the positive integer
`Q.scale s n t`, with `t` unpaired determinants for `s = false` and `t + 1` for `s = true`; this is
proved in `BlockColumn.lean`. Here the matrix is defined by its entries: in column `j`, with
`X = x + j` and `Y = y + n - j`,

* `center s X Y t` on the diagonal;
* `-firstEntry s X Y t` in row `j - 1` and `-secondSize X` in row `j - 2`;
* `-firstEntry s Y X t` in row `j + 1` and `-secondSize Y` in row `j + 2`.

The denominator is the same in all columns, since the leg factors depend on `X + Y` only. The
entries lie in any commutative ring and are images of integers. Over the real numbers the matrix is
five-diagonal with nonpositive off-diagonal entries, and the entries next to the diagonal are
negative. In particular it is irreducible.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.scale`, `LGT.SU3Vertex.LoopChart.LoopChain.mat`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.scale_eq`: the common denominator.
* `LGT.SU3Vertex.LoopChart.LoopChain.fiveZ`: the signs of the entries.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

/-- The leg factors are the same for all kets of a chain: moving `j` of `n` circuits from one
orientation to the other does not change them. -/
theorem rates_const {R : Type*} [CommRing R] (s : Bool) (x y : Fin 3 → ℕ)
    (t n j : ℕ) (hj : j ≤ n) :
    rates (R := R) s (rise x j) (rise y (n - j)) t = rates s x y (t + 2 * n) := by
  have h : (↑(n - j) : R) = n - j := Nat.cast_sub hj
  funext i
  fin_cases i <;> simp [rates, factors, counts, rise, h] <;> ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The product of the three leg factors, which clears the denominators of `T_s T_s†` on all kets of
the chain. -/
def scale {R : Type*} [CommRing R] : R := denominator s Q.x Q.y (t + 2 * n)

/-- The common denominator is positive. -/
theorem scale_pos : (0 : ℝ) < Q.scale s n t := denominator_pos _ _ _ _

/-- The common denominator of the chain is the denominator `denominator s` of each of its kets. -/
theorem scale_eq {R : Type*} [CommRing R] {j : ℕ} (h : j ≤ n) :
    Q.scale s n t = (denominator s (rise Q.x j) (rise Q.y (n - j)) t : R) := by
  rw [scale, denominator, denominator, rates_const _ _ _ _ _ _ h]

/-- The matrix of `Q.scale s n t` times `T_s T_s†` in the signed kets of the chain. It has order
`n + 1`, and column `j` contains the coefficients of the image of the `j`-th signed ket. -/
def mat {R : Type*} [CommRing R] : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    let x := rise Q.x j.val
    let y := rise Q.y (n - j.val)
    fiveBand (center s x y t) (firstEntry s x y t) (secondSize x)
      (firstEntry s y x t) (secondSize y) i j

theorem map_scale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (Q.scale s n t) = Q.scale s n t := map_denominator f _ _ _ _

/-- Ring homomorphisms map the matrix over `R` to the matrix over `S`. -/
theorem map_mat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (Q.mat s n t).map f = Q.mat s n t := by
  ext i j
  simp only [Matrix.map_apply, mat, Matrix.of_apply, fiveBand, map_sub, map_add, apply_ite f,
    map_center, map_firstEntry, map_secondSize, map_zero]

/-- Over the real numbers the matrix vanishes beyond the second off-diagonals, its off-diagonal
entries are nonpositive, and the entries next to the diagonal are negative. -/
theorem fiveZ : FiveZ (Q.mat s n t) := by
  constructor
  · intro i j hij
    rw [mat, Matrix.of_apply]
    dsimp only [fiveBand]
    rw [ite_eq_right (show i.val ≠ j.val from fun h ↦ hij (Fin.ext h))]
    refine sub_nonpos.mpr (le_trans (b := 0) ?_ ?_)
    · apply sub_nonpos.mpr
      exact add_nonneg (ite_nonneg (firstEntry_nonneg _ _ _ _) le_rfl)
        (ite_nonneg (secondSize_nonneg _) le_rfl)
    · exact add_nonneg (ite_nonneg (firstEntry_nonneg _ _ _ _) le_rfl)
        (ite_nonneg (secondSize_nonneg _) le_rfl)
  · intro i j hij
    rw [mat, Matrix.of_apply]
    dsimp only [fiveBand]
    rcases hij with h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simpa using firstEntry_pos s (rise Q.x j.val) (rise Q.y (n - j.val)) t
        (rise_pos _ (by omega))
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h, ite_eq_right (by omega)]
      simpa using firstEntry_pos s (rise Q.y (n - j.val)) (rise Q.x j.val) t
        (rise_pos _ (by omega))
  · intro i j hij
    simp only [mat, Matrix.of_apply, fiveBand]
    split_ifs <;> first | omega | ring

/-- Over the real numbers the matrix is irreducible with nonpositive off-diagonal entries. -/
theorem connected : ConnectedZ (Q.mat s n t) := (Q.fiveZ s n t).connected

end LoopChain

end LGT.SU3Vertex.LoopChart

end
