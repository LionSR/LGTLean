/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ColumnBound
import LGTLean.Models.SU3Vertex.EdgeGrowth
import LGTLean.Models.SU3Vertex.EnergyPolynomials
import LGTLean.Models.SU3Vertex.LoopMatrix

/-!
# Comparison of loop volumes with the energy scale

The energy estimate uses half the passive denominator as the
scale of a single step, in both factors and in either direction.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

variable {x y : Fin 3 → ℝ} {t : ℝ}

theorem unitScale_symm (x y : Fin 3 → ℝ) (t : ℝ) :
    unitScale x y t = unitScale y x t := by
  rw [unitScale, unitScale, factors_symm]

theorem volume_eighth (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    8 * volume x ≤ unitScale x y t := by
  let z : Fin 3 → ℝ := ![x 1 + x 2, x 2 + x 0, x 0 + x 1]
  have hp : 0 ≤ z := by
    intro i
    fin_cases i
    · exact add_nonneg (hx 1) (hx 2)
    · exact add_nonneg (hx 2) (hx 0)
    · exact add_nonneg (hx 0) (hx 1)
  have h : z ≤ factors x y (t + 2) := by
    have h₀ : 0 ≤ y 0 := hy 0
    have h₁ : 0 ≤ y 1 := hy 1
    have h₂ : 0 ≤ y 2 := hy 2
    intro i
    fin_cases i <;> simp [z, factors] <;> linarith
  apply le_trans _ (volume_mono hp h)
  apply sub_nonneg.mp
  have hp' (i j k : Fin 3) := mul_nonneg (show 0 ≤ x i from hx i) (sq_nonneg (x j - x k))
  apply (add_nonneg (add_nonneg (hp' 0 1 2) (hp' 1 2 0)) (hp' 2 0 1)).trans_eq
  simp [z, volume]
  ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Scale of a single step in the weighted recurrence. -/
def stepScale : ℝ := Q.scale true n t / 2

theorem stepScale_pos : 0 < Q.stepScale n t := half_pos (Q.scale_pos _ _ _)

theorem stepScale_eq {i : ℕ} (hi : i ≤ n) :
    Q.stepScale n t =
      unitScale (counts (rise Q.x i)) (counts (rise Q.y (n - i))) (t : ℝ) / 2 := by
  rw [stepScale, scale_eq _ _ _ _ hi]
  simp only [denominator, rates, unitScale, ite_true]

theorem left_volume {i : ℕ} (hi : i ≤ n) :
    4 * volume (counts (rise Q.x i)) ≤ Q.stepScale n t := by
  rw [stepScale_eq _ _ _ hi]
  linarith only [volume_eighth (counts_nonneg (rise Q.x i))
    (counts_nonneg (rise Q.y (n - i))) (Nat.cast_nonneg t)]

theorem right_volume {i : ℕ} (hi : i ≤ n) :
    4 * volume (counts (rise Q.y (n - i))) ≤ Q.stepScale n t := by
  rw [stepScale_eq _ _ _ hi, unitScale_symm]
  linarith only [volume_eighth (counts_nonneg (rise Q.y (n - i)))
    (counts_nonneg (rise Q.x i)) (Nat.cast_nonneg t)]

theorem backward_scale {i : ℕ} (hi : i ≤ n) :
    Q.stepScale n t < adjacent s (rise Q.y (n - i)) (rise Q.x i) t := by
  rw [stepScale_eq _ _ _ hi, unitScale_symm, ← edgeValue_counts]
  exact edge_scale _ (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg _)

end LoopChain

end LGT.SU3Vertex.LoopChart

end
