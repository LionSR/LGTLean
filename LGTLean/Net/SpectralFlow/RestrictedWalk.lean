/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CutGenerator

/-!
# Comparing two walks on observables

Iterate a restricted generator and a full generator along a time mesh. The error bound
only uses a tail on the full evolution. Summing the errors incurs the total elapsed time
and the omitted weight, independently of the step size.

This belongs with spectral flow in QICLean once the net interface settles.
-/

open Finset Matrix SpectralFilter LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝔄 : LocalNet ℂ V (Matrix n n ℂ)} {ω : V → ℝ} {K : Finset V}
  {C J d s : ℝ} {p : ℕ} {H Y : ℝ → Matrix n n ℂ} {B O : Matrix n n ℂ}

private theorem step_flow (hY : ∀ t, (Y t).IsHermitian) (d : ℝ) (j : ℕ)
    (O : Matrix n n ℂ) :
    unitaryWalk Y d (j + 1) * O * star (unitaryWalk Y d (j + 1)) =
      flow (Y (j * d)) d (unitaryWalk Y d j * O * star (unitaryWalk Y d j)) := by
  rw [unitaryWalk, star_mul, star_eq_conjTranspose (hermitianUnitaryPath _ _),
    hermitianUnitaryPath_conjTranspose (hY _), LGT.PeriodicAverage.flow]
  simp only [mul_assoc]
  rfl

private theorem flow_lipschitz {G : Matrix n n ℂ} (hG : IsSelfAdjoint G) (t : ℝ)
    (A B : Matrix n n ℂ) : ‖flow G t A - flow G t B‖ ≤ ‖A - B‖ := by
  have he : flow G t A - flow G t B = flow G t (A - B) := by
    simp only [LGT.PeriodicAverage.flow, Matrix.mul_sub, Matrix.sub_mul]
  rw [he]
  exact norm_flow_le _ _ hG

/-- **An error bound proportional to the omitted weight.**
The full evolution is the only one for which propagation needs to be checked. -/
theorem unitaryWalk_comparison (hH : ∀ t, (H t).IsHermitian) (hY : ∀ t, (Y t).IsHermitian)
    (hprop : Propagates 𝔄 ω J H)
    (hcut : ∀ t ∈ Set.Ico (0 : ℝ) 1, ControlsOmission 𝔄 ω J K (Y t) (H t))
    (hω : ∀ x, 0 ≤ ω x) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hO : HasTail 𝔄 ω C O)
    (hd : 0 ≤ d) {j : ℕ} (hj : j * d ≤ 1) :
    HasTail 𝔄 ω (Real.exp (2 * J * (j * d)) * C)
      (unitaryWalk H d j * O * star (unitaryWalk H d j)) ∧
    ‖unitaryWalk Y d j * O * star (unitaryWalk Y d j) -
      unitaryWalk H d j * O * star (unitaryWalk H d j)‖ ≤
      j * d * (Real.exp (2 * J) * C * (J * ∑ x ∈ Kᶜ, ω x)) := by
  induction j with
  | zero => simpa [unitaryWalk] using hO
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    have hj' : j * d < 1 := by
      rcases hd.eq_or_lt with he | hpos
      · simp [← he]
      · linarith
    have ht : j * d ∈ Set.Ico (0 : ℝ) 1 := ⟨by positivity, hj'⟩
    obtain ⟨htail, he⟩ := ih hj'.le
    have hstep := hprop _ ht (by positivity) htail
    rw [step_flow hH, step_flow hY, Nat.cast_succ, add_mul, one_mul]
    constructor
    · have h := hstep d
      rw [abs_of_nonneg hd] at h
      rw [add_comm (_ * d) d, mul_add, Real.exp_add, mul_assoc]
      exact h
    let A := unitaryWalk Y d j * O * star (unitaryWalk Y d j)
    let F := unitaryWalk H d j * O * star (unitaryWalk H d j)
    have hf : ‖flow (Y (j * d)) d F - flow (H (j * d)) d F‖ ≤
        d * (Real.exp (2 * J) * C * (J * ∑ x ∈ Kᶜ, ω x)) := by
      refine (norm_flow_sub_flow_le (hY _) (hH _) F
        (C := Real.exp (2 * J) * C * (J * ∑ x ∈ Kᶜ, ω x)) ?_).trans_eq ?_
      · intro t ht'
        rw [Set.uIcc_of_le hd] at ht'
        have h1 := hstep t
        rw [abs_of_nonneg ht'.1, ← mul_assoc, ← Real.exp_add, ← mul_add] at h1
        have h2 : Real.exp (2 * J * (t + j * d)) ≤ Real.exp (2 * J) :=
          Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) (by linarith [ht'.2]))
        have hn : 0 ≤ ∑ x ∈ Kᶜ, ω x := sum_nonneg fun x _ ↦ hω x
        exact (hcut _ ht (by positivity) h1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 hC) (by positivity))
      · rw [abs_of_nonneg hd]
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (flow (Y (j * d)) d F) _).trans
      (add_le_add ((flow_lipschitz (hY _) d A F).trans he) hf)

end ManyBody.SpectralFlow

end
