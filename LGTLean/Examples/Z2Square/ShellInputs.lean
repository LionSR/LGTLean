/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.BoxDecay
import LGTLean.Examples.Z2Square.OneScale
import LGTLean.Net.BadShellBound

/-!
# The toric code in two fields: the two inputs from the pure gauge theory

For the set of all time steps `1/(m + 1)` with the finite criterion of the pure `ℤ₂` gauge theory
(`LGT.Z2.IsGoodStep`), which is infinite for some `M`, `R` in the phase with topological order:

* `LGT.Z2.hasDualDecay`: the correlations of the dual Ising model of every sub-box decay, which is
  the input of `LGT.CubicCells.exists_notGood_le` in `LGTLean/Net/BadShellBound.lean`;
* `LGT.Z2.hasSmallOscillation`: the influence of the boundary at one scale is small, the hypothesis
  `LGT.Z2.HasSmallOscillation` of `LGTLean/Examples/Z2Square/BoxDecay.lean`.

The constants depend on `M`, `R` and `J` only.
-/

open Finset Filter LGT.Ising LGT.SpinClusters LGT.CubicCells

noncomputable section

namespace LGT.Z2

/-- The probabilities of the plaquettes with the time step `1/(m + 1)`. -/
def plaqProb (n : Fin 3 → ℕ) (κ b : ℝ) (m : ℕ) (p : BoxPlaq n) : ℝ :=
  couplingProb (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b)) p.val.2

/-- **The decay of the dual correlations** in all sub-boxes, uniformly in the time steps in `M`. -/
def HasDualDecay (M : Set ℕ) (κ b : ℝ) : Prop :=
  ∃ C₀ κ₁ : ℝ, 0 ≤ C₀ ∧ 0 < κ₁ ∧ ∀ m ∈ M, ∀ n lo hi : Fin 3 → ℕ, (∀ j, hi j ≤ n j) →
    HasFreeDecay 2 (m + 1) lo hi (plaqProb n κ b m) C₀ κ₁ ∧
      HasWiredDecay 2 (m + 1) lo hi (plaqProb n κ b m) C₀ κ₁

/-- **The dual correlations decay** for the time steps with the finite criterion. -/
theorem hasDualDecay {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : β < 0) (M R : ℕ) :
    HasDualDecay {m | IsGoodStep κ β M R m} κ (-(2 * β)) := by
  have hr := dualRate_pos M R
  refine ⟨max 4 (2 * Real.exp (dualRate M R)), dualRate M R, by positivity, hr,
    fun m hm n lo hi hn ↦ ?_⟩
  have hq : ∀ p : BoxPlaq n, 1 - plaqProb n κ (-(2 * β)) m p =
      GroupElement.stepPlane κ β m (dualDirection p.val.2) := fun p ↦
    one_sub_couplingProb_plaq κ β hκ hβ.le m p.val.2
  have hq1 : ∀ p : BoxPlaq n, plaqProb n κ (-(2 * β)) m p ≤ 1 := fun p ↦ by
    have := GroupElement.stepPlane_nonneg hκ hβ.le m (dualDirection p.val.2)
    rw [← hq] at this
    linarith
  constructor
  · intro c c' hc hc' hcc
    exact (cubes_mean_le hκ hβ hm (fun j ↦ (hc j).1.trans_lt (hc j).2) hn hq1
      (fun p ↦ (hq p).le) hcc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · intro c r hr' hc
    exact (HasWiredDecay.of_steps m.succ_pos (fun c r hc ↦ exterior_mean_le hκ hβ hm hn hq1
      (fun p ↦ (hq p).le) c r hc) c r hr' hc).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **The influence of the boundary at one scale is small** for the time steps with the finite
criterion. -/
theorem hasSmallOscillation {κ β J : ℝ} (hκ : 0 ≤ κ) (hβ : β < 0) (hJ : 0 < J) (h : ℝ) (M R : ℕ) :
    HasSmallOscillation {m | IsGoodStep κ β M R m} κ (-(2 * β)) J h := by
  obtain ⟨C, c, hC, hc, h1⟩ := exists_oscillation_le_pow hκ hβ hJ M R
  exact ⟨C, c, hC, hc, 1, fun k hk m hm s hs i hi ↦ h1 m hm k hk s hs.1.le i hi⟩

end LGT.Z2

end
