/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroDifferences
import LGTLean.Models.SU3Vertex.TerminalKet

/-!
# The matrix of the annihilator `T_B` in signed kets

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`.

`Q.synth n t v = Σ_j v_j e_j` is the state with coordinates `v`. Let `W` be the matrix with `n + 1`
rows and `n + 2` columns whose row `i` has the integer entries `a, b, -c, -d` in the columns
`i - 1, …, i + 2`, where `(a, b, c, d) = Q.zeroRow n t i` (`ManyBody.FourTerm.entry`), and
`H = Q.scale true n t > 0`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.single_action`: for `0 ≤ j ≤ n + 1`,
  `H · T_B e_j = Σ_i W_{ij} e'_i`, with the signed kets `e_j` of the chain with `n + 2` kets and
  excess `t`, and `e'_i` of the chain with `n + 1` kets and excess `t + 1`.
* `LGT.SU3Vertex.LoopChart.LoopChain.single_zero`: if `W v = 0` then `T_B (Σ_j v_j e_j) = 0`.

The proof goes from the last column to the first. The last column is `zeroRow_end` with `tip_edge`.
Since `T_B† e'_j = e_j - e_{j+1}`, the difference of two consecutive columns is a column of the
matrix of `H T_B T_B†`, which is known.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- Column `j` of the four-term matrix `W`, as a complex vector. -/
def singleColumn (j : ℕ) (i : Fin (n + 1)) : ℂ := entry (Q.zeroRow n t) i j

/-- `T_B† e'_j = e_j - e_{j+1}`, from the chain with `n + 1` kets and excess `t + 1` to the chain
with `n + 2` kets and excess `t`. -/
theorem signed_create (j : Fin (n + 1)) :
    tripleCreate true (alt ℂ (Q.state n (t + 1)) j.val) =
      alt ℂ (Q.state (n + 1) t) j.val - alt ℂ (Q.state (n + 1) t) (j.val + 1) := by
  rw [alt, alt, alt, map_smul, Q.state_create n t (Nat.le_of_lt_succ j.isLt),
    pow_succ, mul_smul, neg_one_smul, smul_neg, sub_neg_eq_add, smul_add, add_comm]

/-- The formula `H T_B e_j = Σ_i W_{ij} e'_i` holds for the differences of consecutive indices
`j`. -/
theorem single_difference (j : Fin (n + 1)) :
    Q.synth n (t + 1) (Q.singleColumn n t j) -
        Q.synth n (t + 1) (Q.singleColumn n t (j.val + 1)) =
      (Q.scale true n t : ℂ) • tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) j.val) -
      (Q.scale true n t : ℂ) •
        tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) (j.val + 1)) := by
  have hh : Q.singleColumn n t j - Q.singleColumn n t (j.val + 1) =
      fun i ↦ (Q.mat true n t i j : ℂ) := funext fun i ↦ Q.zeroRow_difference n t i j
  have he := Q.column_action true n t j
  simp only [height, ite_true, block, LinearMap.comp_apply, signed_create, map_sub, smul_sub] at he
  rw [← map_sub, hh, synth_apply]
  exact he

/-- **The matrix of `T_B` in signed kets.** `H T_B e_j = Σ_i W_{ij} e'_i` for every ket of the
chain with `n + 2` kets. -/
theorem single_action (j : Fin (n + 2)) :
    Q.synth n (t + 1) (Q.singleColumn n t j) = (Q.scale true n t : ℂ) •
      tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) j.val) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, show Q.singleColumn n t (n + 1) = Q.edgeColumn n t from
      funext (Q.zeroRow_end n t)]
    exact Q.tip_edge n t
  | cast j ih =>
    rw [Fin.val_succ] at ih
    have hh := Q.single_difference n t j
    rw [ih] at hh
    exact sub_left_inj.mp hh

/-- The entries of `W` over `ℂ` are the images of its integer entries. -/
theorem cast_column (j : ℕ) (i : Fin (n + 1)) :
    (Int.castRingHom ℂ) (entry (Q.zeroRow n t) i j) = Q.singleColumn n t j i := by
  simp only [singleColumn, entry, map_sub, map_add, apply_ite (Int.castRingHom ℂ),
    map_row_a, map_row_b, map_row_c, map_row_d, map_zero]

/-- If the coordinates `v` satisfy the `n + 1` four-term equations `W v = 0`, then the state
`Σ_j v_j e_j` is annihilated by `T_B`, the rightmost factor of Eq. (67) of arXiv:2407.19181v2. -/
theorem single_zero (x : Fin (n + 2) → ℂ)
    (hx : ∀ i, ∑ j : Fin (n + 2), Q.singleColumn n t j i * x j = 0) :
    tripleAnnihilate true (Q.synth (n + 1) t x) = 0 := by
  have hs : (Q.scale true n t : ℂ) ≠ 0 := by
    rw [← Q.map_scale true n t Complex.ofRealHom]
    exact Complex.ofReal_ne_zero.mpr (Q.scale_pos true n t).ne'
  have hz : ∑ j, x j • Q.singleColumn n t j = 0 := by
    funext i
    rw [Finset.sum_apply]
    exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _) (hx i)
  apply smul_right_injective _ hs
  dsimp only
  rw [synth_apply, map_sum, Finset.smul_sum, smul_zero]
  calc
    _ = Q.synth n (t + 1) (∑ j, x j • Q.singleColumn n t j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, single_action, smul_comm]
    _ = 0 := by rw [hz, map_zero]

end LGT.SU3Vertex.LoopChart.LoopChain

end
