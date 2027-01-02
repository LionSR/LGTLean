/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GramSigns
import LGTLean.Models.SU3Vertex.AlternatingKernel
import LGTLean.Models.SU3Vertex.SplitSector

/-!
# The signed Gram cone in either species convention

The degree-reversing chart changes the signs by a common phase.
The ground state has constant overlap with every signed ket since
successive differences come from the shorter chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Signed physical ket, with species restored. -/
def signedKet (i : ℕ) := exchange s (alt ℂ (Q.state n t) i)

private theorem parity {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (-1 : ℂ) ^ (i + j) = (-1 : ℂ) ^ (revIndex s n i + revIndex s n j) := by
  cases s
  · rfl
  simp only [revIndex, ite_true]
  apply mul_right_cancel₀ (show (-1 : ℂ) ^ (i + j) ≠ 0 by simp)
  rw [← pow_add, ← pow_add, show n - i + (n - j) + (i + j) = n + n by omega,
    ← two_mul, ← two_mul, pow_mul, pow_mul]
  simp

theorem signedKet_pos {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ⟪Q.signedKet s n t i, Q.signedKet s n t j⟫_ℂ = r := by
  simp only [signedKet, alt, map_smul, inner_smul_left, inner_smul_right, map_pow, map_neg, map_one,
    ← mul_assoc, ← pow_add, Q.exchange_state _ _ _ hi, Q.exchange_state _ _ _ hj]
  rw [Nat.add_comm j i, parity s n hi hj]
  exact chainKet_gram_sign _ _ _ _ _ (Q.orient s).zero_prod
    (by rw [(Q.orient s).length_eq]; exact revIndex_le _ hi)
    (by rw [(Q.orient s).length_eq]; exact revIndex_le _ hj)

theorem ground_sum :
    Q.ground s n t = ∑ j : Fin (n + 1),
      (Q.groundMagnitude n t j : ℂ) • Q.signedKet s n t j := by
  simp only [ground, synth_apply, signedKet, map_sum, map_smul]

theorem lift_single (i : Fin (n + 1)) :
    Q.lift s n t (Pi.single i 1) =
      Q.signedKet s (n + 1) t i - Q.signedKet s (n + 1) t (i.val + 1) := by
  have he : Q.synth n (t + 1) (Pi.single i 1) = alt ℂ (Q.state n (t + 1)) i := by
    rw [synth_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same, one_smul]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  rw [lift_apply, he, signed_create, map_sub]
  rfl

/-- Orthogonality to first differences gives the same overlap at every site. -/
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
