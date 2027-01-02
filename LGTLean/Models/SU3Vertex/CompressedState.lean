/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundAlgorithm
import LGTLean.Models.SU3Vertex.SupportComparison

/-!
# Certification of the executable compression

Read the actual array as coefficients of the signed kets.
The theorem bounds work, output length, output magnitudes
and normalized physical infidelity simultaneously.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (s : Bool) (n t b : ℕ)

/-- Physical meaning of a zero-extended array. No evaluation of
this sum is needed to compute the compressed coefficients. -/
def interpret (A : DigitArray) :=
  ∑ i : Fin (n + 2), (A.atSite i : ℂ) • Q.signedKet s (n + 1) t i

theorem interpret_compress :
    Q.interpret s n t (Q.compress n t b).array =
      Q.integerState s n t (binaryWidth n b) (binaryMargin n b) (binaryLimit n b) := by
  unfold interpret
  simp only [Q.compress_values, Nat.cast_ite, Nat.cast_zero, ite_smul, zero_smul,
    ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- **Verified executable compression.** For any positive bit target b,
the resulting array gives a nonzero state of squared fidelity at least
1−2⁻ᵇ. `Suffices.binarySupport_le` compares the length budget directly
with any uniform method on the same naive kets, for b ≥ 3. -/
theorem compress_spec (hb : 0 < b) :
    let r := Q.compress n t b
    let x := Q.ground s (n + 1) t
    let y := Q.interpret s n t r.array
    r.array.values.size ≤ binarySupport n b ∧
      (∀ i : Fin (n + 2), r.array.atSite i ≤ binaryLimit n b) ∧
      (r.work : ℝ) ≤ 10 * Real.sqrt (n + 1) +
        6 * (binaryWidth n b + 1 + binaryMargin n b) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - (2 ^ b : ℝ)⁻¹ ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨_, hu, hw, hy⟩ := plan_spec n b Q s t hb
  dsimp only
  rw [interpret_compress]
  refine ⟨IntegerChain.size_le _ _ _ _, ?_, ?_, hy⟩
  · intro i
    rw [compress_values]
    split
    next hi => exact hu _ hi
    · exact Nat.zero_le _
  · rw [compress, (Q.integerChain_models n t).work]
    exact hw

/-- The full-array alternative returns the exact ground state. -/
theorem fullArray_state (N : ℕ) :
    (∑ i : Fin (N + 1), ((lookup (Q.fullArray N t) i : ℤ) : ℂ) • Q.signedKet s N t i) =
      Q.ground s N t := by
  rw [ground_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fullArray_spec _ _ _ (by omega)]

end LGT.SU3Vertex.LoopChart.LoopChain

end
