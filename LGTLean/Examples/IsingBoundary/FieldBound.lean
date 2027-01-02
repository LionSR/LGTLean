/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldUniform
import LGTLean.Examples.IsingBoundary.FieldDecay

/-!
# Quadratic response of the quantum partition function below the transition

The finite-field covariance estimate from the exit criterion is uniform
down to the finest time meshes. A factor of m+1 in the time sum and a
factor of m+1 in the size of the graph cancel against the two small
fields. This permits passage to the integral time trace.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement FieldResponse

variable {L N : ℕ} [NeZero L] [NeZero N] {a b β h : ℝ}

private theorem fieldSum_eq (w y h : ℝ) :
    fieldSum L N w y h = ∑ σ, fieldWeight (bsrc _) (bdst _)
      (dirCoupling (sides L N) (spaceTime (Real.tanh y) w))
      (fun _ s ↦ Real.exp (h * Ising.sgnR s)) σ := by
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [fieldWeight, weight_apply, mul_sum, Real.exp_sum]
  congr 1
  · exact prod_congr rfl fun e _ ↦ by rw [bond_apply]; rfl
  · exact prod_congr rfl fun v _ ↦ by rw [spin, prod_singleton]; rfl

/-- Uniform in the positive longitudinal field, in all sufficiently
large spatial volumes and at all sufficiently low temperatures. -/
theorem exists_field_bound (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M R : ℕ, ∀ (L T : ℕ) [NeZero L] [NeZero T], M ≤ L → R ≤ T →
      ∀ u : ℝ, 0 < u →
      (NormedSpace.exp ((T : ℝ) • addField (twistedMatrix (l := L) (fun _ ↦ 1) a b)
        spinTotal u)).trace ≤ Real.exp (T * (C * L ^ 2 * u ^ 2)) *
        (NormedSpace.exp ((T : ℝ) • twistedMatrix (l := L) (fun _ ↦ 1) a b)).trace := by
  obtain ⟨κ, M, R, hκ, hmix⟩ := exists_mixing ha hβ h
  let C := 2 * (2 * (1 + κ) / κ) ^ 3
  have hc : 0 < C := by unfold C; positivity
  have hb' : 0 < b := by linarith
  refine ⟨C, hc, M + 1, R + 1, ?_⟩
  intro L T _ _ hl ht u hu
  have he : addField (twistedMatrix (l := L) (fun _ ↦ 1) a b) spinTotal 0 =
      twistedMatrix (l := L) (fun _ ↦ 1) a b := by rw [addField, zero_smul, add_zero]
  conv_rhs => rhs; rw [← he]
  refine le_of_tendsto_of_tendsto_of_frequently (tendsto_stepField a b u T)
    ((tendsto_stepField a b 0 T).const_mul _) (hmix.mono fun m hm ↦ ?_)
  let N := T * (m + 1)
  have : NeZero N := by unfold N; infer_instance
  let y := a / (m + 1)
  let t := dirCoupling (sides L N) (spaceTime (Real.tanh y) (stepTime b m))
  have hy : 0 ≤ y := by unfold y; positivity
  have ht₀ (e) : 0 ≤ t e := (spaceTime_mem (stepTime_pos b m).le (stepTime_lt_one hb' m) hy e.2).1
  have ht₁ (e) : t e < 1 := (spaceTime_mem (stepTime_pos b m).le (stepTime_lt_one hb' m) hy e.2).2
  have ht₂ (e) : t e ≤ stepPlane a β m e.2 := by rw [stepPlane_eq, ← hb]; exact le_rfl
  have hcov := hm L N hl (Nat.mul_le_mul_right _ ht) t ht₀ ht₂
  have hp := partition_le (src := bsrc (sides L N)) (dst := bdst _) ht₀ ht₁
    (C := C * (m + 1)) (h := u / (m + 1)) (fun x v ↦
      (sum_le_sum fun z _ ↦ (hcov (fun _ s ↦ Real.exp (x * Ising.sgnR s))
        (fun _ _ ↦ Real.exp_pos _) v z).2.2).trans (row_decay hκ v m))
    (by positivity) (by positivity)
  have hm' : (Fintype.card (Box (sides L N)) : ℝ) * (C * (m + 1)) * (u / (m + 1)) ^ 2 =
      T * (C * L ^ 2 * u ^ 2) := by
    rw [card_box_sides]
    unfold N
    push_cast
    field_simp
  rw [hm'] at hp
  rw [stepField, stepField, zero_div, fieldSum_eq, fieldSum_eq, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left hp (pow_nonneg (stepFactor_pos _).le _)

end LGT.Ising.Boundary
