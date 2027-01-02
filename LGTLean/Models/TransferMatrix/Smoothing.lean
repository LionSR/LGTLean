/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantEnergy
import LGTLean.Models.TransferMatrix.LocalEnergy
import LGTLean.Models.TransferMatrix.TranslateMean

/-!
# Smoothing of square-integrable functions of the links

Setting: functions on `SU(N)^L`, for a finite set `L` of links, with the normalized Haar measure.
Let `ρ_δ(Y) = s(1 - ∑_l ‖Y_l - 1‖² / δ²)` for families `Y` of complex `N × N` matrices, with `s`
Mathlib's smooth function that is `0` on `(-∞, 0]` and `1` on `[1, ∞)` (`bumpKernel`). It is
supported where `‖Y_l - 1‖ ≤ δ` for all `l`. The smoothing of a function `h` on `SU(N)^L` is

`(smooth δ h)(Y) = m_δ⁻¹ ∫ ρ_δ(Y V⁻¹) h(V) dV`, with `m_δ = ∫ ρ_δ`,

a function of a family `Y` of complex matrices. On the group it is the average of the left
translates `U ↦ h(Z⁻¹ U)` with the probability density `ρ_δ / m_δ`, which is a class function. The
file proves these statements, and that the smoothing of a function invariant under `V ↦ a V b⁻¹`
has the same invariance, in particular for gauge transformations.

Further properties are proved elsewhere: `smooth δ h` is `C¹`, with a first-order expansion
controlled by the `L¹` norm of `h` (`LGTLean/Models/TransferMatrix/SmoothExpansion.lean`), and
averages over translates with a class function do not increase the kinetic energy, by Jensen's
inequality, and differ from `h` in `L²` by at most its modulus of continuity
(`LGTLean/Models/TransferMatrix/TranslateMean.lean`).

## Main definitions

* `LGT.TransferMatrix.bumpKernel`, `LGT.TransferMatrix.groupBump`, `LGT.TransferMatrix.smooth`

## Main results

* `LGT.TransferMatrix.smooth_coeLinks`, `LGT.TransferMatrix.smooth_biAct`
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The kernel -/

/-- The smoothing kernel `ρ_δ(Y) = s(1 - ∑_l ‖Y_l - 1‖² / δ²)` before normalization, with values
in `[0, 1]` and with `s` the function `Real.smoothTransition`. -/
def bumpKernel (δ : ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  Real.smoothTransition (1 - sqF (Y - oneLinks) / δ ^ 2)

theorem contDiff_sqF_sub : ContDiff ℝ 1 fun Y : L → Matrix n n ℂ ↦ sqF (Y - oneLinks) :=
  ContDiff.sum fun l _ ↦ contDiff_norm_sq_matrix ((contDiff_apply ℝ _ l).sub contDiff_const)

theorem contDiff_bumpKernel (δ : ℝ) : ContDiff ℝ 1 (bumpKernel (n := n) (L := L) δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_sqF_sub.div_const _))

theorem bumpKernel_nonneg (δ : ℝ) (Y : L → Matrix n n ℂ) : 0 ≤ bumpKernel δ Y :=
  Real.smoothTransition.nonneg _

theorem bumpKernel_le_one (δ : ℝ) (Y : L → Matrix n n ℂ) : bumpKernel δ Y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- If `ρ_δ(Y) ≠ 0` then `‖Y_l - 1‖ ≤ δ` on every link. -/
theorem norm_sub_le_of_bumpKernel_ne_zero {δ : ℝ} (hδ : 0 < δ) {Y : L → Matrix n n ℂ}
    (h : bumpKernel δ Y ≠ 0) (l : L) : ‖Y l - 1‖ ≤ δ := by
  by_contra hl
  push Not at hl
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
  calc δ ^ 2 ≤ ‖Y l - 1‖ ^ 2 := pow_le_pow_left₀ hδ.le hl.le 2
    _ ≤ _ := Finset.single_le_sum
      (f := fun l ↦ ‖Y l - (1 : Matrix n n ℂ)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ l)

theorem hasCompactSupport_bumpKernel {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (bumpKernel (n := n) (L := L) δ) :=
  HasCompactSupport.intro (isCompact_closedBall (oneLinks (n := n) (L := L)) δ) fun Y hY ↦ by
    by_contra h
    refine hY ?_
    rw [mem_closedBall_iff_norm]
    exact (pi_norm_le_iff_of_nonneg hδ.le).2 fun l ↦ norm_sub_le_of_bumpKernel_ne_zero hδ h l

theorem sqF_biAct (a b : L → specialUnitaryGroup n ℂ) (X : L → Matrix n n ℂ) :
    sqF (biAct a b X) = sqF X :=
  Finset.sum_congr rfl fun l _ ↦ by
    change ‖twoSided (a l) (b l) (X l)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map]

/-- The kernel is invariant under `Y_l ↦ a_l Y_l a_l⁻¹` for `a_l ∈ SU(N)`. -/
theorem bumpKernel_biAct (δ : ℝ) (a : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    bumpKernel δ (biAct a a Y) = bumpKernel δ Y := by
  have h1 : biAct a a (oneLinks (n := n) (L := L)) = oneLinks := by
    funext l
    change (a l : Matrix n n ℂ) * 1 * (a l : Matrix n n ℂ)ᴴ = 1
    rw [Matrix.mul_one, unitary_right]
  have h2 : sqF (biAct a a Y - oneLinks) = sqF (Y - oneLinks) := by
    have h3 : biAct a a Y - oneLinks = biAct a a (Y - oneLinks) := by rw [map_sub, h1]
    rw [h3]
    exact sqF_biAct a a (Y - oneLinks)
  rw [bumpKernel, h2, bumpKernel]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The integral `m_δ` of the smoothing kernel over the group `SU(N)^L`. -/
def bumpMass (L : Type*) [Fintype L] (δ : ℝ) : ℝ :=
  ∫ V : L → specialUnitaryGroup n ℂ, bumpKernel δ (coeLinks V) ∂(haarLinks ν L)

theorem continuous_bumpKernel_coeLinks (δ : ℝ) :
    Continuous fun V : L → specialUnitaryGroup n ℂ ↦ bumpKernel δ (coeLinks V) :=
  (contDiff_bumpKernel δ).continuous.comp continuous_coeLinks

theorem bumpMass_pos (δ : ℝ) : 0 < bumpMass ν L δ := by
  refine (continuous_bumpKernel_coeLinks δ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun V ↦ bumpKernel_nonneg δ _) (x := 1) ?_
  have h : coeLinks (1 : L → specialUnitaryGroup n ℂ) - oneLinks = 0 := sub_self _
  rw [bumpKernel, h]
  have h0 : sqF (0 : L → Matrix n n ℂ) = 0 := by simp [sqF]
  rw [h0, zero_div, sub_zero, Real.smoothTransition.one]
  exact one_ne_zero

/-- The probability density `ρ_δ / m_δ` on the group `SU(N)^L`. -/
def groupBump (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) : ℝ :=
  (bumpMass ν L δ)⁻¹ * bumpKernel δ (coeLinks V)

theorem groupBump_nonneg (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) : 0 ≤ groupBump ν δ V :=
  mul_nonneg (inv_nonneg.2 (bumpMass_pos ν δ).le) (bumpKernel_nonneg δ _)

theorem continuous_groupBump (δ : ℝ) : Continuous (groupBump (L := L) ν δ) :=
  continuous_const.mul (continuous_bumpKernel_coeLinks δ)

theorem groupBump_le (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) :
    groupBump ν δ V ≤ (bumpMass ν L δ)⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.2 (bumpMass_pos ν δ).le) (bumpKernel_le_one δ _)

/-- The normalized kernel has the integral `1`. -/
theorem integral_groupBump (δ : ℝ) : ∫ V, groupBump (L := L) ν δ V ∂(haarLinks ν L) = 1 := by
  simp only [groupBump]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (bumpMass_pos ν δ).ne'

theorem mem_linkBall_of_groupBump_ne_zero {δ : ℝ} (hδ : 0 < δ) {V : L → specialUnitaryGroup n ℂ}
    (h : groupBump ν δ V ≠ 0) : V ∈ linkBall L δ := fun l ↦
  norm_sub_le_of_bumpKernel_ne_zero hδ (right_ne_zero_of_mul h) l

/-! ### The smoothing map -/

/-- **The smoothing** `Y ↦ m_δ⁻¹ ∫ ρ_δ(Y V⁻¹) h(V) dV` of a function `h` on `SU(N)^L`, as a
function of a family `Y` of complex matrices. -/
def smooth (δ : ℝ) (h : (L → specialUnitaryGroup n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  (bumpMass ν L δ)⁻¹ * ∫ V, bumpKernel δ (biAct 1 V Y) * h V ∂(haarLinks ν L)

theorem biAct_coeLinks (a b U : L → specialUnitaryGroup n ℂ) :
    biAct a b (coeLinks U) = coeLinks (a * U * b⁻¹) := rfl

theorem bumpKernel_biAct_coeLinks (δ : ℝ) (V U : L → specialUnitaryGroup n ℂ) :
    bumpKernel δ (biAct 1 V (coeLinks U)) = bumpKernel δ (coeLinks (U * V⁻¹)) := by
  rw [biAct_coeLinks, one_mul]

theorem bumpKernel_conj (δ : ℝ) (a U : L → specialUnitaryGroup n ℂ) :
    bumpKernel δ (coeLinks (a * U * a⁻¹)) = bumpKernel δ (coeLinks U) := by
  rw [← biAct_coeLinks, bumpKernel_biAct]

/-- On the group the smoothing is the average of the left translates `U ↦ h(Z⁻¹ U)` with the
density `groupBump`. -/
theorem smooth_coeLinks (δ : ℝ) (h : (L → specialUnitaryGroup n ℂ) → ℝ)
    (U : L → specialUnitaryGroup n ℂ) :
    smooth ν δ h (coeLinks U) = translateMean (haarLinks ν L) (groupBump ν δ) h U := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have hinv : (haarLinks ν L).IsInvInvariant := isInvInvariant_of_compactSpace _
  have h0 := integral_mul_inv_translate (haarLinks ν L) (fun V ↦ bumpKernel δ (coeLinks V)) h U
  rw [smooth, translateMean]
  simp only [bumpKernel_biAct_coeLinks, groupBump, mul_assoc]
  rw [integral_const_mul, h0]

/-- If `h(a V b⁻¹) = h(V)` for all `V`, then the smoothing of `h` has the same invariance on the
group. This applies to gauge transformations. -/
theorem smooth_biAct (δ : ℝ) {h : (L → specialUnitaryGroup n ℂ) → ℝ}
    (a b : L → specialUnitaryGroup n ℂ) (hh : ∀ V, h (a * V * b⁻¹) = h V)
    (U : L → specialUnitaryGroup n ℂ) :
    smooth ν δ h (coeLinks (a * U * b⁻¹)) = smooth ν δ h (coeLinks U) := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  rw [smooth, smooth]
  simp only [bumpKernel_biAct_coeLinks]
  rw [integral_mul_inv_conj (haarLinks ν L) (fun V ↦ bumpKernel δ (coeLinks V))
    (bumpKernel_conj δ) a b hh U]

end LGT.TransferMatrix
