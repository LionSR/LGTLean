/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ThresholdThree
import LGTLean.Models.YangMills.ModesThree
import LGTLean.Net.ParityForms

/-!
# Second-order energies measured from rest for SU(3)

With nonpositive real coupling the even modes disperse on the
quadratic scale. The odd states start higher by a first-order gap.
Below we bound both the momentum and the variation of the internal
amplitudes by the same energy. This is the step that allows a relative
error estimate even as the momentum goes to zero.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

/-- Positive scale of the even hopping. -/
def weightThree (a β : ℝ) := 11 / 612 * scaleThree a β

theorem weightThree_nonneg (ha : 0 < a) (β : ℝ) : 0 ≤ weightThree a β := by
  unfold weightThree scaleThree
  positivity

theorem weightThree_pos (ha : 0 < a) (hβ : β ≠ 0) : 0 < weightThree a β := by
  unfold weightThree scaleThree
  positivity

theorem evenThree_deficit (hD : 2 ≤ D) (a β : ℝ) (k : Fin D → ℝ) (v : Directions D → ℂ) :
    formRe (evenThree a β fun μ ↦ k μ) v - evenThreshold D a β * normSqSum v =
      weightThree a β * waveDeficit k v := by
  rw [evenThree_factor, formRe_affineGram, evenThreshold_eq (by omega),
    Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, waveDeficit, weightThree, evenHopping]
  ring

/-- The odd branch is separated on the larger, linear energy scale. -/
theorem even_odd_separation (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) :
    8 * D * weightThree a β ≤ |β| ∧ |β| ≤ oddCenter D a β - evenThreshold D a β := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have h : scaleThree a β * D ≤ |β| := by
    rw [scaleThree, div_mul_eq_mul_div, div_le_iff₀ ha, ← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsm (abs_nonneg _)
  have hx : 0 ≤ scaleThree a β := by unfold scaleThree; positivity
  constructor
  · rw [weightThree]
    linarith [abs_nonneg β]
  · rw [oddCenter, evenThreshold, massCoefficientThree]
    rw [abs_of_nonpos hβ] at h ⊢
    linarith [mul_le_mul_of_nonneg_right hd hx]

theorem blochThree_constant (hD : 2 ≤ D) (a β : ℝ) :
    blochThree a β (0 : Fin D → ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (evenThreshold D a β : ℂ) • (fun _ ↦ 1) :=
  parityLift_constant _ (evenThree_zero_mulVec (by omega) a β)

/-- Energy of the second-order symbol above its rest threshold. -/
def modelExcessThree (a β : ℝ) (k : Fin D → ℝ) (v : Directions D × Bool → ℂ) :=
  formRe (blochThree a β fun μ ↦ k μ) v - evenThreshold D a β * normSqSum v

theorem modelExcessThree_parity (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Directions D × Bool → ℂ) :
    weightThree a β * (waveDeficit k (paritySum v) + 8 * D * normSqSum (parityDiff v)) ≤
      2 * modelExcessThree a β k v := by
  have hgap := even_odd_separation hD ha hβ hsm
  have ho : oddCenter D a β * normSqSum (parityDiff v) ≤
      formRe (oddThree a β fun μ ↦ k μ) (parityDiff v) := oddThree_form_ge ha β k _
  have h1 := mul_le_mul_of_nonneg_right (hgap.1.trans hgap.2) (normSqSum_nonneg (parityDiff v))
  have h2 := congrArg (fun x ↦ evenThreshold D a β * x) (parity_norm v)
  rw [modelExcessThree, blochThree, mul_sub, formRe_parityLift]
  linarith [evenThree_deficit hD a β k (paritySum v)]

/-- The sharp lower coefficient holds also when the odd modes are included. -/
theorem modelExcessThree_lower (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Directions D × Bool → ℂ) :
    weightThree a β * (waveSlope D * laplaceWave k) * normSqSum v ≤ modelExcessThree a β k v := by
  have h1 := laplace_le_waveDeficit hD k (paritySum v)
  have h2 : waveSlope D * laplaceWave k ≤ 8 * D := by
    have h3 := mul_le_mul_of_nonneg_right (waveSlope_le D) (laplaceWave_nonneg k)
    linarith [laplaceWave_le k]
  have h3 := mul_le_mul_of_nonneg_right h2 (normSqSum_nonneg (parityDiff v))
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) (weightThree_nonneg ha β)
  rw [← mul_add, parity_norm] at h4
  linarith [h4.trans (modelExcessThree_parity hD ha hβ hsm k v)]

/-- **Poincaré bound with linear cost in D**. The odd separation
absorbs the variation between the two orientations. -/
theorem modelExcessThree_spread (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Directions D × Bool → ℂ) :
    weightThree a β * spreadSq v ≤ (D - 1 : ℝ) * modelExcessThree a β k v := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hn : 2 * (Fintype.card (Directions D) : ℝ) = D * (D - 1 : ℝ) :=
    two_mul_card_pairIndex_real (by omega)
  have h1 := spread_le_waveDeficit hD k (paritySum v)
  have h2 : 2 * spreadSq v ≤ (D - 1 : ℝ) *
      (waveDeficit k (paritySum v) + 8 * D * normSqSum (parityDiff v)) := by
    rw [parity_spread, hn]
    linarith [mul_nonneg (show 0 ≤ (D : ℝ) * (D - 1) by nlinarith)
      (normSqSum_nonneg (parityDiff v))]
  have h3 := mul_le_mul_of_nonneg_left h2 (weightThree_nonneg ha β)
  have h4 := mul_le_mul_of_nonneg_left (modelExcessThree_parity hD ha hβ hsm k v)
    (by linarith : 0 ≤ (D : ℝ) - 1)
  linarith

end LGT.YangMills

end
