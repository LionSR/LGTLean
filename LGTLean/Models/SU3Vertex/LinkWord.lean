/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CutLoops

/-!
# The naive kets as monomials in the six link variables

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The naive ket
`ket n s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`. It has `n_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The chart `chart` maps `Fock` to the polynomials in nine variables
`X_IJ` (`PairPoly`). It sets the matrix of the species `a` to the identity, so that `N_IJ` becomes
`X_IJ` and `T_a` becomes `1`, and then sets the three diagonal variables `X_II` to zero; the last
step alone is `off`. It is injective on the harmonic polynomials of the form `T_a ^ t * F(N)` with
`t` fixed.

A ket with `t` determinants of species `a` is described by two triples `x y : Fin 3 → ℕ`. On the
edge opposite the leg `i` it has `x i` links of the circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. So `x = (n_12, n_20, n_01)` and `y = (n_21, n_02, n_10)`, and `triangle x y` is the
array of the numbers `n_IJ`. The chart maps this ket, for every `t`, to the monomial

  `word x y = X_12 ^ x 0 * X_20 ^ x 1 * X_01 ^ x 2 * (X_21 ^ y 0 * X_02 ^ y 1 * X_10 ^ y 2)`.

The monomial is an eigenvector of the number operators `X_m ∂_m` with the eigenvalues `x`, `y`.
Replacing a circuit by the reverse one (`shift`) maps `word x y` to `V(x) word (x - 1) (y + 1)`,
with `V(x) = x 0 * x 1 * x 2` (`volume`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.triangle`: the array of link numbers.
* `LGT.SU3Vertex.LoopChart.word`: the monomial.

## Main results

* `LGT.SU3Vertex.LoopChart.chart_word`: the chart maps a ket to its monomial.
* `LGT.SU3Vertex.LoopChart.word_powers`: the eigenvalues of the number operators.
* `LGT.SU3Vertex.LoopChart.word_shift`, `LGT.SU3Vertex.LoopChart.word_shift_rev`: the replacement of
  a circuit.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (x y : Fin 3 → ℕ)

/-- The array of link numbers `n I J` with `x i` links of the circuit `0 → 1 → 2 → 0` and `y i`
links of the reverse circuit on the edge opposite the leg `i`. -/
def triangle := quanta (x 2) (x 0) (x 1) (y 2) (y 0) (y 1)

/-- The triple of natural numbers `x` as a triple in the ring `R`. -/
def counts {R : Type*} [NatCast R] : Fin 3 → R := fun i ↦ (x i : R)

theorem counts_add_one {R : Type*} [Semiring R] :
    (counts (x + 1) : Fin 3 → R) = counts x + 1 := by
  ext i
  simp [counts]

/-- The monomial `X_12 ^ x 0 * X_20 ^ x 1 * X_01 ^ x 2 * X_21 ^ y 0 * X_02 ^ y 1 * X_10 ^ y 2`,
which represents the naive kets with the link numbers `x`, `y`; here it is obtained as a restriction
to zero diagonal variables, and `word_eq` is the product formula. -/
def word : PairPoly := off (monomial (ketExponent false (triangle x y)) 1)

/-- **The chart maps the naive ket** with link numbers `x`, `y` and any number `t` of unpaired
determinants of species `a` to the monomial `word x y`. -/
theorem chart_word (t : ℕ) : chart (ket (triangle x y) false t) = word x y := by
  rw [chart_ket, ← pairFun_monomial_ketExponent, chart_pairFun, word]

/-- The monomial `word x y` as a product of powers of the six link variables. -/
theorem word_eq :
    word x y = X (1, 2) ^ x 0 * X (2, 0) ^ x 1 * X (0, 1) ^ x 2 *
      (X (2, 1) ^ y 0 * X (0, 2) ^ y 1 * X (1, 0) ^ y 2) := by
  rw [← chart_word x y 0, chart_ket]
  simp [ketProduct, triangle, quanta]
  ring

/-- Adding one link to each edge of the circuit `0 → 1 → 2 → 0` multiplies the monomial by the
product of these three variables. -/
theorem word_add_left : word (x + 1) y = loop false 0 1 2 * word x y := by
  simp [word_eq, loop, arrow, pow_succ]
  ring

/-- Adding one link to each edge of the reverse circuit multiplies the monomial by the product of
these three variables. -/
theorem word_add_right : word x (y + 1) = loop true 0 1 2 * word x y := by
  simp [word_eq, loop, arrow, pow_succ]
  ring

theorem Counts.off_of_ne {i j : Fin 3} {z : ℂ} {F : PairPoly} (h : Counts (i, j) z F)
    (hij : i ≠ j) : Counts (i, j) z (off F) := by
  have hh := congrArg off h
  unfold Counts number
  rw [d_off hij]
  simpa [number, hij] using hh

/-- The monomial `word x y` is an eigenvector of the six number operators, with the eigenvalues `x`
on the circuit `0 → 1 → 2 → 0` and `y` on the reverse one. -/
theorem word_powers : Powers false 0 1 2 (counts x) (counts y) (word x y) := by
  have hp (i j : Fin 3) (hij : i ≠ j) :
      Counts (i, j) (triangle x y i j) (word x y) := by
    have h := counts_monomial (i, j) (ketExponent false (triangle x y))
    rw [ketExponent_apply, ite_eq_right hij, ite_eq_left rfl] at h
    exact h.off_of_ne hij
  exact ⟨hp 1 2 (by decide), hp 2 0 (by decide), hp 0 1 (by decide),
    hp 2 1 (by decide), hp 0 2 (by decide), hp 1 0 (by decide)⟩

theorem loop_ne_zero (s : Bool) : loop s 0 1 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)

/-- If `x 0 * x 1 * x 2 ≠ 0`, then the truncated subtraction satisfies `x - 1 + 1 = x`. -/
theorem pred_add_of_volume_ne_zero (h : volume (counts x : Fin 3 → ℂ) ≠ 0) :
    x - 1 + 1 = x := by
  funext i
  apply Nat.sub_add_cancel
  by_contra! hi
  have hz : x i = 0 := by change x i < 1 at hi; omega
  apply h
  rw [volume, ← Fin.prod_univ_three]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [counts, hz])

/-- Replacing a circuit `0 → 1 → 2 → 0` by the reverse one maps `word x y` to `x 0 * x 1 * x 2`
times `word (x - 1) (y + 1)`. If some `x i` vanishes, both sides are zero. -/
theorem word_shift :
    shift false (word x y) = C (volume (counts x)) * word (x - 1) (y + 1) := by
  rw [word_add_right, shift, Bool.not_false, mul_left_comm (C _)]
  congr 1
  apply mul_left_cancel₀ (loop_ne_zero false)
  rw [(word_powers x y).loop_cut, mul_left_comm _ (C _), ← word_add_left]
  by_cases h : volume (counts x : Fin 3 → ℂ) = 0
  · simp [h]
  · rw [pred_add_of_volume_ne_zero _ h]

/-- Replacing a reverse circuit by `0 → 1 → 2 → 0` maps `word x y` to `y 0 * y 1 * y 2` times
`word (x + 1) (y - 1)`. If some `y i` vanishes, both sides are zero. -/
theorem word_shift_rev :
    shift true (word x y) = C (volume (counts y)) * word (x + 1) (y - 1) := by
  rw [word_add_left, shift, Bool.not_true, mul_left_comm (C _)]
  congr 1
  apply mul_left_cancel₀ (loop_ne_zero true)
  have h' : Powers true 0 1 2 (counts y) (counts x) (word x y) := (word_powers x y).flip
  rw [h'.loop_cut, mul_left_comm _ (C _), ← word_add_right]
  by_cases h : volume (counts y : Fin 3 → ℂ) = 0
  · simp [h]
  · rw [pred_add_of_volume_ne_zero _ h]

end LGT.SU3Vertex.LoopChart

end
