/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldUniform
import LGTLean.Examples.IsingBoundary.FieldDecay

/-!
# The partition function in a longitudinal field under the finite criterion

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`).

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

If the criterion holds, then there are `C > 0` and sizes `L₀, T₀` such that
`tr e^{T M_u} ≤ e^{C T L² u²} tr e^{T M}` for all `L ≥ L₀`, all integers `T ≥ T₀` and all `u > 0`.
The criterion gives exponential decay of the covariances of the classical model, uniformly in the
field. For the time step `1/(m+1)` the sum of the covariances over all sites is of order `m+1`, the
number of sites is `L² T (m+1)` and the field per site is `u/(m+1)`, so the bound of the partition
function of the classical model does not depend on `m`, and one can let `m → ∞`.

## Main results

* `LGT.Ising.Boundary.exists_field_bound`: the bound on the trace.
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

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that `HasFiniteCriterion a β` holds. There are `C > 0`,
`L₀` and `T₀` such that `tr e^{T M_u} ≤ e^{C T L² u²} tr e^{T M}` for all `L ≥ L₀`, all integers
`T ≥ T₀` and all `u > 0`, where `M_u` is the matrix in the longitudinal field `u`. -/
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
