/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Rectangles
import LGTLean.Net.SpectralFlow.IndexBounds

/-!
# A common almost exponential bound on the torus

In dimension two, all prefactors are at most cubic in the filter index. The fixed
strength term goes into the constant, outside the optimization over the index.
A logarithmic index gives a common error profile for local detection, winding
transitions, preparation and coherent readout.
-/

open ManyBody.SpectralFlow SpectralFilter

noncomputable section

namespace LGT.AbelianFields

variable {p : ℕ} {s M r : ℝ}

/-- Logarithm of the constant multiplying the cubic cost of the filter index. -/
def torusScale (s M : ℝ) : ℝ :=
  let J := generatorStrength s 8 2 M
  2 * J + Real.log (8 + (80 + 24 * J) * massScale s 8 2 M)

theorem torusScale_nonneg (hs : 0 < s) (hM : 0 ≤ M) : 0 ≤ torusScale s M := by
  have h1 := generatorStrength_nonneg hs (by norm_num : (0 : ℝ) ≤ 8) 2 hM
  have h2 := massScale_nonneg s (by norm_num : (0 : ℝ) ≤ 8) 2 M
  unfold torusScale
  exact add_nonneg (by positivity) (Real.log_nonneg
    (le_trans (by norm_num : (1 : ℝ) ≤ 8) (le_add_of_nonneg_right (by positivity))))

/-- Rate and prefactor independent of the order of the group at fixed gap and couplings. -/
def flowRate (s M : ℝ) : ℝ := adaptiveRate (rateBase s 8 2 M / 2)

def flowAmplitude (s M : ℝ) : ℝ :=
  Real.exp (torusScale s M) * adaptiveCost 3 (rateBase s 8 2 M / 2) 1

/-- Common almost exponential error per unit of support, at buffer `r`. -/
def flowError (s M r : ℝ) : ℝ :=
  flowAmplitude s M * Real.exp (-(flowRate s M * nearLinear r))

theorem flowRate_pos (hs : 0 < s) (hM : 0 ≤ M) : 0 < flowRate s M :=
  adaptiveRate_pos (half_pos (rateBase_pos hs 8 2 hM))

theorem flowAmplitude_pos (s M : ℝ) : 0 < flowAmplitude s M :=
  mul_pos (Real.exp_pos _) (adaptiveCost_pos ..)

theorem flowError_pos (s M r : ℝ) : 0 < flowError s M r :=
  mul_pos (flowAmplitude_pos ..) (Real.exp_pos _)

/-- **Cubic prefactor bound** for both detection and recovery. Only the spatial
weight sum still depends on the order of the filter. -/
theorem costs_le (hp : 1 ≤ p) (hs : 0 < s) (hM : 0 ≤ M) :
    let B := Real.exp (torusScale s M) * p ^ 3
    codePrefactor p s M ≤ B ∧
    recoveryCost (decoderCost s M) (rate p s 8 2 M) (kernelExponent p) ≤ B := by
  let J := generatorStrength s 8 2 M
  let W := massScale s 8 2 M
  let w := weightMass 8 2 (rate p s 8 2 M / 2) (kernelExponent p)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ hp'
  have hJ : 0 ≤ J := generatorStrength_nonneg hs (by norm_num) 2 hM
  have hW : 0 ≤ W := massScale_nonneg s (by norm_num) 2 M
  have hw : w ≤ W * p ^ 3 := weightMass_le hp hs (by norm_num) 2 hM
  have h2 : Real.exp (torusScale s M) =
      Real.exp (2 * J) * (8 + (80 + 24 * J) * W) := by
    change Real.exp (2 * J + Real.log (8 + (80 + 24 * J) * W)) = _
    rw [Real.exp_add, Real.exp_log (by positivity)]
  dsimp only
  rw [h2, mul_assoc]
  constructor
  · have he : codePrefactor p s M = Real.exp (2 * J) * (8 + 80 * w) := by
      unfold codePrefactor orderPrefactor localizationCost J w
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by
      linarith [show 0 ≤ J * W * p ^ 3 by positivity]) (Real.exp_pos _).le
  · have he : recoveryCost (decoderCost s M) (rate p s 8 2 M) (kernelExponent p) =
        Real.exp (2 * J) * (24 * J * w) := by
      unfold recoveryCost decoderCost J w
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by
      linarith [mul_le_mul_of_nonneg_left hw hJ, show 0 ≤ W * p ^ 3 by positivity])
        (Real.exp_pos _).le

theorem cube_le_exp (p : ℕ) : (p : ℝ) ^ 3 ≤ Real.exp (3 * (p : ℝ)) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

/-- **Adaptive index bound** for both detection and recovery. -/
theorem costs_le_flowError (hs : 0 < s) (hM : 0 ≤ M) (hr : 0 ≤ r) :
    let p := adaptiveIndex r
    let f := Real.exp (-(rate p s 8 2 M / 2 * r ^ kernelExponent p))
    codePrefactor p s M * f ≤ flowError s M r ∧
    recoveryCost (decoderCost s M) (rate p s 8 2 M) (kernelExponent p) * f ≤
      flowError s M r := by
  have h := costs_le (adaptiveIndex_pos r) hs hM
  have hh (B : ℝ) (hB : B ≤ Real.exp (torusScale s M) * (adaptiveIndex r : ℝ) ^ 3) :
      B * Real.exp (-(rate (adaptiveIndex r) s 8 2 M / 2 * r ^ kernelExponent (adaptiveIndex r))) ≤
        flowError s M r := by
    rw [rate, div_right_comm, flowError, flowAmplitude, flowRate]
    refine (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (adaptive_le (by norm_num)
      (half_pos (rateBase_pos hs 8 2 hM)) hr ?_) (Real.exp_pos _).le
    rw [pow_one]
    exact cube_le_exp _
  exact ⟨hh _ h.1, hh _ h.2⟩

end LGT.AbelianFields

end
