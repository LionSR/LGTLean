/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumGrid

/-!
# The momenta of a torus in the cube `[-π, π]^D`

The momenta `2π p / L`, `0 ≤ p i < L`, of the torus `(ℤ/L)^D` lie in `[0, 2π)^D`. Subtracting
`2π ⌊L/2⌋ / L` from each component gives representatives in `[-π, π]^D`, with `-π` but not `π` for
even `L`. This translation permutes the momenta of the torus modulo `2π`, so the corresponding
characters are again all different.

## Main definitions

* `LGT.momentumCenter`, `LGT.centeredMomentum`, `LGT.centeredCharacter`.

## Main results

* `LGT.centeredMomentum_mem`, `LGT.centeredCharacter_phase`.
-/

open Filter Real Set Topology

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The number `2π ⌊L/2⌋ / L`. -/
def momentumCenter (L : ℕ) : ℝ := 2 * π / L * ((L / 2 : ℕ) : ℝ)

/-- The momentum `2π (p - ⌊L/2⌋) / L` of a tuple `p` with `0 ≤ p i < L`. -/
def centeredMomentum (p : Fin D → Fin L) : Fin D → ℝ :=
  gridMomentum p - fun _ ↦ momentumCenter L

/-- The injective map from the tuples `p` to the characters of the torus with the momenta
`centeredMomentum p`. -/
def centeredCharacter [NeZero L] : (Fin D → Fin L) ↪ AddChar (Fin D → ZMod L) ℂ where
  toFun p := gridCharacterFin p - gridCharacter L (fun _ ↦ L / 2)
  inj' _ _ h := gridCharacterFin.injective (sub_left_inj.mp h)

/-- The character of `p` has the value `e^{i (centeredMomentum p)_j}` at the unit vector of the
direction `j`. -/
theorem centeredCharacter_phase [NeZero L] (p : Fin D → Fin L) (i : Fin D) :
    centeredCharacter p (Pi.single i 1) = Complex.exp (Complex.I * centeredMomentum p i) := by
  change (gridCharacterFin p - gridCharacter L (fun _ ↦ L / 2) :
    AddChar (Fin D → ZMod L) ℂ) (Pi.single i 1) = _
  rw [AddChar.sub_apply', gridCharacterFin_phase, gridCharacter_phase, ← Complex.exp_sub,
    ← mul_sub, ← Complex.ofReal_sub]
  rfl

/-- The points `centeredMomentum p` are momenta of the torus. -/
theorem isTorusMomentum_centeredMomentum [NeZero L] (p : Fin D → Fin L) :
    IsTorusMomentum L (fun μ ↦ centeredMomentum p μ) :=
  ⟨_, centeredCharacter_phase p⟩

private theorem momentumCenter_le (hL : (0 : ℝ) < L) : momentumCenter L ≤ π := by
  have hc : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ L := by
    exact_mod_cast (show 2 * (L / 2) ≤ L by omega)
  rw [momentumCenter, div_mul_eq_mul_div, div_le_iff₀ hL, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc pi_pos.le

/-- The centred momenta lie in `[-π, π]^D`. -/
theorem centeredMomentum_mem [NeZero L] (p : Fin D → Fin L) :
    centeredMomentum p ∈ Icc (fun _ ↦ -π) (fun _ ↦ π) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos _)
  have hp (i) : 2 * ((p i).val : ℝ) ≤ L + 2 * ((L / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (p i).val ≤ L + 2 * (L / 2) by have := (p i).isLt; omega)
  constructor
  · intro i
    change -π ≤ gridMomentum p i - momentumCenter L
    linarith only [momentumCenter_le hL,
      show 0 ≤ gridMomentum p i by unfold gridMomentum; positivity]
  · intro i
    change 2 * π / L * (p i).val - 2 * π / L * ((L / 2 : ℕ) : ℝ) ≤ π
    rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hL, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hp i]) pi_pos.le

/-- `2π ⌊L/2⌋ / L → π` as `L → ∞`. -/
theorem tendsto_momentumCenter : Tendsto momentumCenter atTop (𝓝 π) := by
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (2 * π)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hc' : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show L ≤ 2 * (L / 2) + 2 by omega)
  have hlo := momentumCenter_le hL'
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub, momentumCenter,
    div_mul_eq_mul_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hL']
  linarith only [mul_le_mul_of_nonneg_left hc' pi_pos.le]

end LGT
