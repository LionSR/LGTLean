/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The saddle-point equations of the `SU(N)` Polyakov-loop model in the parameter `K`

The effective model of arXiv:2111.00474 for the Polyakov loops of an `SU(N)` lattice gauge theory
with a chemical potential `μ` has the action `S_g(ρ) = b ρ²` and a one-link integral with the
coupling `α`. At a charge density `u > 0` its large-`N` saddle-point equations reduce, in the
parameter `K ∈ (0, 1)` of the one-link integral, to two explicit equations `α² / 4 = L(b, u, K)`
and `μ = M(b, u, K)` (`LGT.OneLink.mfL`, `LGT.OneLink.mfM`). This file computes their partial
derivatives. With `R = (1 - K) + u (1 + K)`, for `-1 < b < 1`,

* `∂L/∂K = D N₂ N₃ / ((1 - K²)³ R³) > 0` (`LGT.OneLink.hasDerivAt_mfL`, `LGT.OneLink.mfLK_pos`);
* along a curve of constant `L`, where `L > 0`, `dM/du = (ℓ - y) + y (R² + b (1 - K)²) / N₂ > 0`,
  `y = (1 - K) / R`, `ℓ = log (R / (u (1 + K)))` (`LGT.OneLink.mfSlope_eq`,
  `LGT.OneLink.mfSlope_pos`).

Here `N₂ = R² - b ((1 - K)² + 2 u (1 - K²))`, `N₃ = R² - b (1 - K)²`, `D = (1 - K)³ + u (1 + K)³`.

So `K` is a function of `u` at fixed `α`, and `μ` is strictly increasing in `u`. The equations are
solved in `LGTLean/Examples/OneLink/MeanFieldSolve.lean`.

The names contain the function (`R`, `X`, `Y`, `L`, `M`, `N`) followed by the variable of
differentiation (`K`, `u`): `mfXK` is `∂X/∂K`.

## Main definitions

* `LGT.OneLink.mfL`, `LGT.OneLink.mfM`: the two right sides. `LGT.OneLink.mfSlope`: `dM/du` at
  constant `L`.
-/

open Set

namespace LGT.OneLink

/-- `R = (1 - K) + u (1 + K)`. -/
def mfR (u K : ℝ) : ℝ := (1 - K) + u * (1 + K)

/-- `X = R² (1 - b γ)`, where `γ` is the derivative of the exponent `Φ` of the one-link integral
with respect to `h² / 4`, `h` its source. -/
def mfX (b u K : ℝ) : ℝ := mfR u K ^ 2 - b * (1 - K) * ((1 - K) + u * (1 + K) ^ 2)

/-- `Y = K X - b u (1 - K²)² = K R² (1 - b γ - 4 b u / h²)`, with the notation of `mfX`. -/
def mfY (b u K : ℝ) : ℝ := K * mfX b u K - b * u * (1 - K ^ 2) ^ 2

/-- The function `L = X Y / ((1 - K²)² R²)`, which equals `α² / 4` at the saddle point. -/
noncomputable def mfL (b u K : ℝ) : ℝ := mfX b u K * mfY b u K / ((1 - K ^ 2) ^ 2 * mfR u K ^ 2)

/-- The function `M = u log (R / (u (1 + K))) - 1 + 2 K / (1 + K) + log (X / Y) / 2`, which equals
the chemical potential `μ` at the saddle point. -/
noncomputable def mfM (b u K : ℝ) : ℝ :=
  u * (Real.log (mfR u K) - Real.log u - Real.log (1 + K)) - 1 + 2 * K / (1 + K) +
    (Real.log (mfX b u K) - Real.log (mfY b u K)) / 2

/-- `R² - b ((1 - K)² + 2 u (1 - K²))`. -/
def mfN (b u K : ℝ) : ℝ := mfR u K ^ 2 - b * ((1 - K) ^ 2 + 2 * u * (1 - K ^ 2))

/-- `∂L/∂K`. -/
noncomputable def mfLK (b u K : ℝ) : ℝ :=
  ((1 - K) ^ 3 + u * (1 + K) ^ 3) * mfN b u K * (mfR u K ^ 2 - b * (1 - K) ^ 2) /
    ((1 - K ^ 2) ^ 3 * mfR u K ^ 3)

/-- `∂X/∂K`. -/
def mfXK (b u K : ℝ) : ℝ :=
  2 * mfR u K * (u - 1) - b * (-((1 - K) + u * (1 + K) ^ 2) + (1 - K) * (-1 + 2 * u * (1 + K)))

/-- `∂Y/∂K`. -/
def mfYK (b u K : ℝ) : ℝ := mfX b u K + K * mfXK b u K + 4 * b * u * K * (1 - K ^ 2)

/-- `∂X/∂u`. -/
def mfXu (b u K : ℝ) : ℝ := 2 * mfR u K * (1 + K) - b * (1 - K) * (1 + K) ^ 2

/-- `∂Y/∂u`. -/
def mfYu (b u K : ℝ) : ℝ := K * mfXu b u K - b * (1 - K ^ 2) ^ 2

/-- `∂L/∂u`. -/
noncomputable def mfLu (b u K : ℝ) : ℝ :=
  (mfXu b u K * mfY b u K + mfX b u K * mfYu b u K) / ((1 - K ^ 2) ^ 2 * mfR u K ^ 2) -
    2 * (1 + K) * mfX b u K * mfY b u K / ((1 - K ^ 2) ^ 2 * mfR u K ^ 3)

/-- `∂M/∂K`. -/
noncomputable def mfMK (b u K : ℝ) : ℝ :=
  u * ((u - 1) / mfR u K - 1 / (1 + K)) + 2 / (1 + K) ^ 2 +
    (mfXK b u K / mfX b u K - mfYK b u K / mfY b u K) / 2

/-- `∂M/∂u`. -/
noncomputable def mfMu (b u K : ℝ) : ℝ :=
  (Real.log (mfR u K) - Real.log u - Real.log (1 + K)) + u * ((1 + K) / mfR u K - 1 / u) +
    (mfXu b u K / mfX b u K - mfYu b u K / mfY b u K) / 2

variable {b u K : ℝ}

/-- `R > 0` for `u > 0` and `0 ≤ K < 1`. -/
theorem mfR_pos (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : 0 < mfR u K := by
  have := sub_pos.mpr h1
  unfold mfR; positivity

/-- `X > 0` for `b < 1`, `u > 0` and `0 ≤ K < 1`. -/
theorem mfX_pos (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : 0 < mfX b u K := by
  have h2 := sub_pos.mpr h1
  have h3 := sub_pos.mpr hb
  have e : mfX b u K = (1 - b) * ((1 - K) * ((1 - K) + u * (1 + K) ^ 2)) +
      u * (1 + K) * ((1 - K) ^ 2 + u * (1 + K)) := by unfold mfX mfR; ring
  rw [e]; positivity

/-- `N₂ > 0` for `b < 1`, `u > 0` and `0 ≤ K < 1`. -/
theorem mfN_pos (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : 0 < mfN b u K := by
  have h2 := sub_pos.mpr h1
  have h3 := sub_pos.mpr hb
  have e : mfN b u K = (1 - b) * ((1 - K) ^ 2 + 2 * u * ((1 - K) * (1 + K))) +
      u ^ 2 * (1 + K) ^ 2 := by unfold mfN mfR; ring
  rw [e]; positivity

/-- `N₃ = R² - b (1 - K)² > 0` for `b < 1`, `u > 0` and `0 ≤ K < 1`. -/
theorem mfN₃_pos (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    0 < mfR u K ^ 2 - b * (1 - K) ^ 2 := by
  have h2 := sub_pos.mpr h1
  have h3 := sub_pos.mpr hb
  have e : mfR u K ^ 2 - b * (1 - K) ^ 2 = (1 - b) * (1 - K) ^ 2 +
      (2 * u * ((1 - K) * (1 + K)) + u ^ 2 * (1 + K) ^ 2) := by unfold mfR; ring
  rw [e]; positivity

/-- `∂L/∂K > 0` for `b < 1`, `u > 0` and `0 ≤ K < 1`. -/
theorem mfLK_pos (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : 0 < mfLK b u K := by
  have h2 := sub_pos.mpr h1
  have h3 := mfN_pos hb hu h0 h1
  have h4 := mfN₃_pos hb hu h0 h1
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  unfold mfLK; positivity

theorem hasDerivAt_mfR_K : HasDerivAt (mfR u) (u - 1) K := by
  have := ((hasDerivAt_id K).const_sub 1).add (((hasDerivAt_id K).const_add 1).const_mul u)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_mfR_u : HasDerivAt (fun u ↦ mfR u K) (1 + K) u := by
  have := ((hasDerivAt_id u).mul_const (1 + K)).const_add (1 - K)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_mfX_K : HasDerivAt (mfX b u) (mfXK b u K) K := by
  have a := (hasDerivAt_id K).const_add 1
  have c := (hasDerivAt_id K).const_sub 1
  have := ((hasDerivAt_mfR_K (u := u) (K := K)).pow 2).sub
    ((c.const_mul b).mul (c.add ((a.pow 2).const_mul u)))
  refine this.congr_deriv ?_
  simp only [mfXK, id, Pi.add_apply, Pi.pow_apply]; push_cast; ring

theorem hasDerivAt_mfX_u : HasDerivAt (fun u ↦ mfX b u K) (mfXu b u K) u := by
  have := ((hasDerivAt_mfR_u (u := u) (K := K)).pow 2).sub
    ((((hasDerivAt_id u).mul_const ((1 + K) ^ 2)).const_add (1 - K)).const_mul (b * (1 - K)))
  refine this.congr_deriv ?_
  simp only [mfXu]; push_cast; ring

theorem hasDerivAt_mfY_K : HasDerivAt (mfY b u) (mfYK b u K) K := by
  have := ((hasDerivAt_id K).mul (hasDerivAt_mfX_K (b := b) (u := u) (K := K))).sub
    (((((hasDerivAt_id K).pow 2).const_sub 1).pow 2).const_mul (b * u))
  refine this.congr_deriv ?_
  simp only [mfYK, id, Pi.pow_apply]; push_cast; ring

theorem hasDerivAt_mfY_u : HasDerivAt (fun u ↦ mfY b u K) (mfYu b u K) u := by
  have := ((hasDerivAt_mfX_u (b := b) (u := u) (K := K)).const_mul K).sub
    (((hasDerivAt_id u).const_mul b).mul_const ((1 - K ^ 2) ^ 2))
  refine this.congr_deriv ?_
  simp only [mfYu]; ring

/-- `∂L/∂K = D N₂ N₃ / ((1 - K²)³ R³)`, for `u > 0` and `0 ≤ K < 1`. -/
theorem hasDerivAt_mfL (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    HasDerivAt (mfL b u) (mfLK b u K) K := by
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  have := ((hasDerivAt_mfX_K (b := b) (u := u) (K := K)).mul
    (hasDerivAt_mfY_K (b := b) (u := u))).div
    (((((hasDerivAt_id K).pow 2).const_sub 1).pow 2).mul ((hasDerivAt_mfR_K (u := u)).pow 2))
    (by simp only [id, Pi.mul_apply, Pi.pow_apply]; positivity)
  refine this.congr_deriv ?_
  simp only [mfLK, id, Pi.mul_apply, Pi.pow_apply]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold mfYK mfY mfXK mfX mfN mfR
  ring

/-- `∂L/∂u` is `mfLu`, for `u > 0` and `0 ≤ K < 1`. -/
theorem hasDerivAt_mfL_u (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    HasDerivAt (fun u ↦ mfL b u K) (mfLu b u K) u := by
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  have := ((hasDerivAt_mfX_u (b := b) (u := u) (K := K)).mul
    (hasDerivAt_mfY_u (b := b) (u := u) (K := K))).div
    (((hasDerivAt_mfR_u (u := u) (K := K)).pow 2).const_mul ((1 - K ^ 2) ^ 2))
    (by simp only [Pi.pow_apply]; positivity)
  refine this.congr_deriv ?_
  simp only [mfLu, Pi.mul_apply, Pi.pow_apply]
  push_cast
  field_simp

/-- `∂M/∂K` is `mfMK`, for `u > 0` and `0 ≤ K < 1`, where `X, Y > 0`. -/
theorem hasDerivAt_mfM (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) (hX : 0 < mfX b u K)
    (hY : 0 < mfY b u K) : HasDerivAt (mfM b u) (mfMK b u K) K := by
  have h5 := mfR_pos hu h0 h1
  have ha : 0 < 1 + K := by positivity
  have a := (hasDerivAt_id K).const_add 1
  have := (((((hasDerivAt_mfR_K.log h5.ne').sub_const (Real.log u)).sub
    (a.log ha.ne')).const_mul u).sub_const 1).add
    (((hasDerivAt_id K).const_mul 2).div a ha.ne') |>.add
    (((hasDerivAt_mfX_K.log hX.ne').sub (hasDerivAt_mfY_K.log hY.ne')).div_const 2)
  refine this.congr_deriv ?_
  simp only [mfMK, id]
  field_simp
  ring

/-- `∂M/∂u` is `mfMu`, for `u > 0` and `0 ≤ K < 1`, where `X, Y > 0`. -/
theorem hasDerivAt_mfM_u (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) (hX : 0 < mfX b u K)
    (hY : 0 < mfY b u K) : HasDerivAt (fun u ↦ mfM b u K) (mfMu b u K) u := by
  have h5 := mfR_pos hu h0 h1
  have := ((((hasDerivAt_id u).mul (((hasDerivAt_mfR_u.log h5.ne').sub
    (Real.hasDerivAt_log hu.ne')).sub_const (Real.log (1 + K)))).sub_const 1).add_const
      (2 * K / (1 + K))).add
    (((hasDerivAt_mfX_u.log hX.ne').sub (hasDerivAt_mfY_u.log hY.ne')).div_const 2)
  refine this.congr_deriv ?_
  simp only [mfMu, id, Pi.sub_apply]
  ring

/-- The derivative `dM/du = ∂M/∂u - ∂M/∂K (∂L/∂u) / (∂L/∂K)` along a curve of constant `L`. -/
noncomputable def mfSlope (b u K : ℝ) : ℝ := mfMu b u K - mfMK b u K * (mfLu b u K / mfLK b u K)

/-- Along a curve of constant `L`, `dM/du = ℓ - y + y (R² + b (1 - K)²) / N₂` with `y = (1 - K) / R`
and `ℓ = log (R / (u (1 + K)))`, for `b < 1`, `u > 0`, `0 ≤ K < 1` and `Y > 0`. -/
theorem mfSlope_eq (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) (hY : 0 < mfY b u K) :
    mfSlope b u K = (Real.log (mfR u K) - Real.log u - Real.log (1 + K) - (1 - K) / mfR u K) +
      (1 - K) / mfR u K * ((mfR u K ^ 2 + b * (1 - K) ^ 2) / mfN b u K) := by
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  have hX := mfX_pos hb hu h0 h1
  have hN := mfN_pos hb hu h0 h1
  have hN3 := mfN₃_pos hb hu h0 h1
  have hb1 := sub_pos.mpr h1
  have hD : 0 < (1 - K) ^ 3 + u * (1 + K) ^ 3 := by positivity
  have ha : 0 < 1 + K := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (K ^ 4 * b * u - K ^ 4 * b + 2 * K ^ 3 * b * u + 2 * K ^ 3 * b +
      2 * K ^ 3 * u ^ 2 - 4 * K ^ 3 * u + 2 * K ^ 3 - 2 * K ^ 2 * b + 4 * K ^ 2 * u ^ 2 -
      4 * K ^ 2 - 2 * K * b * u + 2 * K * b + 2 * K * u ^ 2 + 4 * K * u + 2 * K - b * u - b) :=
    ⟨_, rfl⟩
  have e1 : mfMK b u K = -(((1 - K) ^ 3 + u * (1 + K) ^ 3) * (mfR u K ^ 2 - b * (1 - K) ^ 2) ^ 2) /
      (2 * (1 + K) ^ 2 * mfR u K * mfX b u K * mfY b u K) := by
    rw [mfMK]
    field_simp
    unfold mfYK mfY mfXK mfX mfR
    ring
  have e2 : mfLu b u K = (mfR u K ^ 2 - b * (1 - K) ^ 2) * Q /
      ((1 - K) ^ 2 * (1 + K) * mfR u K ^ 3) := by
    have e3 : (1 - K ^ 2) ^ 2 = (1 - K) ^ 2 * (1 + K) ^ 2 := by ring
    rw [mfLu, hQ, e3]
    field_simp
    unfold mfYu mfY mfXu mfX mfR
    ring
  have e4 : mfLu b u K / mfLK b u K = Q * (1 - K) * (1 + K) ^ 2 /
      (((1 - K) ^ 3 + u * (1 + K) ^ 3) * mfN b u K) := by
    have e3 : (1 - K ^ 2) ^ 3 = (1 - K) ^ 3 * (1 + K) ^ 3 := by ring
    rw [e2, mfLK, e3]
    field_simp
  have key : mfMK b u K * (mfLu b u K / mfLK b u K) = u * ((1 + K) / mfR u K - 1 / u) +
      (mfXu b u K / mfX b u K - mfYu b u K / mfY b u K) / 2 + (1 - K) / mfR u K -
      (1 - K) / mfR u K * ((mfR u K ^ 2 + b * (1 - K) ^ 2) / mfN b u K) := by
    have e5 : mfMK b u K * (mfLu b u K / mfLK b u K) =
        -((mfR u K ^ 2 - b * (1 - K) ^ 2) ^ 2 * Q * (1 - K)) /
          (2 * mfR u K * mfX b u K * mfY b u K * mfN b u K) := by
      rw [e4, e1]; field_simp
    rw [e5, hQ]
    field_simp
    unfold mfYu mfY mfXu mfX mfN mfR
    ring
  rw [mfSlope, key, mfMu]
  ring

/-- `M` is strictly increasing in `u` along a curve of constant `L`: `dM/du > 0` for `-1 < b < 1`,
`u > 0`, `0 ≤ K < 1` and `Y > 0`. -/
theorem mfSlope_pos (hb : b < 1) (hb' : -1 < b) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1)
    (hY : 0 < mfY b u K) : 0 < mfSlope b u K := by
  have h5 := mfR_pos hu h0 h1
  have hN := mfN_pos hb hu h0 h1
  have hb1 := sub_pos.mpr h1
  have ha : 0 < 1 + K := by positivity
  have h7 : 0 < mfR u K ^ 2 + b * (1 - K) ^ 2 := by
    have e : mfR u K ^ 2 + b * (1 - K) ^ 2 = (b - -1) * (1 - K) ^ 2 +
      (2 * u * ((1 - K) * (1 + K)) + u ^ 2 * (1 + K) ^ 2) := by unfold mfR; ring
    have := sub_pos.mpr hb'
    rw [e]; positivity
  -- `y ≤ ℓ`
  have h8 : (1 - K) / mfR u K ≤ Real.log (mfR u K) - Real.log u - Real.log (1 + K) := by
    have h9 := Real.log_le_sub_one_of_pos (show 0 < u * (1 + K) / mfR u K by positivity)
    rw [Real.log_div (by positivity) h5.ne', Real.log_mul hu.ne' ha.ne'] at h9
    have h10 : u * (1 + K) / mfR u K - 1 = -((1 - K) / mfR u K) := by
      field_simp; unfold mfR; ring
    linarith
  rw [mfSlope_eq hb hu h0 h1 hY]
  have : 0 < (1 - K) / mfR u K * ((mfR u K ^ 2 + b * (1 - K) ^ 2) / mfN b u K) := by positivity
  linarith

/-- For `b < 1` and `u > 0`, `L` is strictly increasing in `K` on `[0, 1)`. -/
theorem strictMonoOn_mfL (hb : b < 1) (hu : 0 < u) : StrictMonoOn (mfL b u) (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (fun K hK ↦
    (hasDerivAt_mfL hu hK.1 hK.2).continuousAt.continuousWithinAt) fun K hK ↦ ?_
  rw [interior_Ico] at hK
  rw [(hasDerivAt_mfL hu hK.1.le hK.2).deriv]
  exact mfLK_pos hb hu hK.1.le hK.2

/-- For `b < 1`, `u > 0` and `0 ≤ K < 1`, `L > 0` if and only if `Y > 0`. -/
theorem mfL_pos_iff (hb : b < 1) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    0 < mfL b u K ↔ 0 < mfY b u K := by
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  have hX := mfX_pos hb hu h0 h1
  rw [mfL, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hX]

end LGT.OneLink
