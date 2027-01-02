/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GramSigns
import LGTLean.Models.SU3Vertex.AlternatingKernel
import LGTLean.Models.SU3Vertex.SplitSector

/-!
# Overlaps of the signed kets with the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

Write `g_i = Q.signedKet s n t i` for the signed ket `e_i` after this exchange. The zero
eigenvector of the seventh Casimir operator `C_T` is `ψ = Σ_j z_j g_j` (`Q.ground s n t`) with
positive integers `z_j` (`Q.groundMagnitude n t j`).

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.signedKet_pos`: `⟨g_i, g_j⟩ > 0`.
* `LGT.SU3Vertex.LoopChart.LoopChain.ground_inner`: `⟨g_i, ψ⟩ = ⟨g_0, ψ⟩` for every `i`.

The first statement is `chainKet_gram_sign`; the exchange of species reverses the order of the
kets, which changes all signs by a common factor. For the second, the pair of creators
`D = T_A† T_B†` (`Q.lift`) maps the signed kets of the chain with one ket less to the differences
`g_i - g_{i+1}`, and `ψ` is orthogonal to the range of `D`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The signed ket `g_i = (-1)^i k_i`, with the two species exchanged for `s = true`. -/
def signedKet (i : ℕ) := exchange s (alt ℂ (Q.state n t) i)

/-- Reversing the order of the kets does not change the sign `(-1)^{i+j}`. -/
private theorem parity {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (-1 : ℂ) ^ (i + j) = (-1 : ℂ) ^ (revIndex s n i + revIndex s n j) := by
  cases s
  · rfl
  simp only [revIndex, ite_true]
  apply mul_right_cancel₀ (show (-1 : ℂ) ^ (i + j) ≠ 0 by simp)
  rw [← pow_add, ← pow_add, show n - i + (n - j) + (i + j) = n + n by omega,
    ← two_mul, ← two_mul, pow_mul, pow_mul]
  simp

/-- Any two signed kets of a chain have a positive inner product, for either choice of the
species. -/
theorem signedKet_pos {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ⟪Q.signedKet s n t i, Q.signedKet s n t j⟫_ℂ = r := by
  simp only [signedKet, alt, map_smul, inner_smul_left, inner_smul_right, map_pow, map_neg, map_one,
    ← mul_assoc, ← pow_add, Q.exchange_state _ _ _ hi, Q.exchange_state _ _ _ hj]
  rw [Nat.add_comm j i, parity s n hi hj]
  exact chainKet_gram_sign _ _ _ _ _ (Q.orient s).zero_prod
    (by rw [(Q.orient s).length_eq]; exact revIndex_le _ hi)
    (by rw [(Q.orient s).length_eq]; exact revIndex_le _ hj)

/-- The zero eigenvector is `ψ = Σ_j z_j g_j` with the positive integers `z_j`. -/
theorem ground_sum :
    Q.ground s n t = ∑ j : Fin (n + 1),
      (Q.groundMagnitude n t j : ℂ) • Q.signedKet s n t j := by
  simp only [ground, synth_apply, signedKet, map_sum, map_smul]

/-- The pair of creators maps the `i`-th signed ket of the chain with `n + 1` kets to the
difference `g_i - g_{i+1}` of neighbouring signed kets of the chain with `n + 2` kets. -/
theorem lift_single (i : Fin (n + 1)) :
    Q.lift s n t (Pi.single i 1) =
      Q.signedKet s (n + 1) t i - Q.signedKet s (n + 1) t (i.val + 1) := by
  have he : Q.synth n (t + 1) (Pi.single i 1) = alt ℂ (Q.state n (t + 1)) i := by
    rw [synth_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same, one_smul]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  rw [lift_apply, he, signed_create, map_sub]
  rfl

/-- **Constant overlaps.** `⟨g_i, ψ⟩ = ⟨g_0, ψ⟩` for every signed ket `g_i` of the chain. -/
theorem ground_inner {i : ℕ} (hi : i ≤ n) :
    ⟪Q.signedKet s n t i, Q.ground s n t⟫_ℂ =
      ⟪Q.signedKet s n t 0, Q.ground s n t⟫_ℂ := by
  cases n with
  | zero => rw [show i = 0 by omega]
  | succ m =>
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := lift_orthogonal (Q.ground_mem s (m + 1) t) (Q.ground_zero s _ _)
        (Pi.single (⟨i, hi⟩ : Fin (m + 1)) 1)
      rw [lift_single, inner_sub_left, sub_eq_zero] at he
      exact he.symm.trans (ih (by omega))

end LGT.SU3Vertex.LoopChart.LoopChain

end
