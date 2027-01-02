/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochSpace

/-!
# Translations of the momentum torus in angular units

Momenta are points `t` of the torus `(ℝ/ℤ)^D`, and the physical momentum is `k = 2π t` with
coordinates in `[0, 2π)`. This file relates the two: a translation by `r` radians in the direction
`j` (`momentumShift j r`) adds `r` to `k_j` modulo `2π` and multiplies the character `e^{2πi z·t}`,
`z ∈ ℤ^D`, by `e^{i z_j r}`. As an application, the mean of `sin² k_j` over the torus is `1/2`,
because the translation by a quarter of a period exchanges `sin²` and `cos²`.

## Main definitions

* `LGT.physicalMomentum`: the coordinates `k = 2π t` in `[0, 2π)^D`.
* `LGT.momentumShift`: the element of the torus that translates by `r` radians.

## Main results

* `LGT.physicalMomentum_add_shift`, `LGT.mFourier_add_shift`: the effect of a translation.
* `LGT.integral_sin_sq_momentum`: the mean of `sin² k_j`.
-/

open Filter ManyBody MeasureTheory Set Topology UnitAddTorus

noncomputable section

namespace LGT

variable {D : ℕ}

/-- The coordinates `k = 2π t ∈ [0, 2π)^D` of a point `t` of the torus `(ℝ/ℤ)^D`. -/
def physicalMomentum (t : UnitAddTorus (Fin D)) : Fin D → ℝ :=
  fun j ↦ 2 * Real.pi * (AddCircle.equivIco 1 0 (t j)).val

theorem measurable_physicalMomentum :
    Measurable (physicalMomentum (D := D)) :=
  Measurable.of_eval fun j ↦ measurable_const.mul (measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply j)))

/-- The element of the torus `(ℝ/ℤ)^D` with the coordinate `r / (2π)` in the direction `j` and `0`
in the others; adding it translates the momentum `k_j` by `r`. -/
def momentumShift (j : Fin D) (r : ℝ) : UnitAddTorus (Fin D) :=
  Pi.single j ((r / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem continuous_momentumShift (j : Fin D) : Continuous (momentumShift j) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = j
  · subst i
    simp only [momentumShift, Pi.single_eq_same]
    exact (AddCircle.continuous_mk' _).comp (continuous_id.div_const _)
  · simp only [momentumShift, Pi.single_eq_of_ne hi]
    exact continuous_const

theorem momentumShift_zero (j : Fin D) : momentumShift j 0 = 0 := by
  simp [momentumShift]

/-- Translations in the same direction add. -/
theorem momentumShift_add (j : Fin D) (r s : ℝ) :
    momentumShift j (r + s) = momentumShift j r + momentumShift j s := by
  simp only [momentumShift, add_div, AddCircle.coe_add, Pi.single_add]

/-- The translation by `momentumShift j r` changes the physical momentum by `r e_j`, up to an
integer multiple of `2π` in each coordinate. -/
theorem physicalMomentum_add_shift (t : UnitAddTorus (Fin D)) (j : Fin D) (r : ℝ) :
    ∃ n : Fin D → ℤ, ∀ l, physicalMomentum (t + momentumShift j r) l =
      (physicalMomentum t + (Pi.single j r : Fin D → ℝ)) l + 2 * Real.pi * n l := by
  have h (l : Fin D) : ∃ m : ℤ, physicalMomentum (t + momentumShift j r) l =
      (physicalMomentum t + (Pi.single j r : Fin D → ℝ)) l + 2 * Real.pi * m := by
    by_cases hl : l = j
    · subst l
      let u := (AddCircle.equivIco 1 0 (t j)).val
      let v := (AddCircle.equivIco 1 0 ((t + momentumShift j r) j)).val
      have he : ((v - (u + r / (2 * Real.pi)) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_add]
        simp [u, v, momentumShift]
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 he
      rw [zsmul_eq_mul, mul_one] at hm
      refine ⟨m, ?_⟩
      rw [Pi.add_apply, Pi.single_eq_same]
      change 2 * Real.pi * v = 2 * Real.pi * u + r + _
      rw [hm]
      field_simp
      ring
    · exact ⟨0, by simp [physicalMomentum, momentumShift, Pi.single_eq_of_ne hl]⟩
  choose n hn using h
  exact ⟨n, hn⟩

/-- The characters of the torus have modulus one. -/
theorem mFourier_norm_apply (z : Fin D → ℤ) (t : UnitAddTorus (Fin D)) :
    ‖mFourier z t‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

/-- The translation by `momentumShift j r` multiplies the character `t ↦ e^{2πi z·t}` by
`e^{i z_j r}`. -/
theorem mFourier_add_shift (z : Fin D → ℤ) (t : UnitAddTorus (Fin D)) (j : Fin D) (r : ℝ) :
    mFourier z (t + momentumShift j r) =
      mFourier z t * Complex.exp (Complex.I * z j * r) := by
  have h (u : UnitAddTorus (Fin D)) : mFourier z (t + u) = mFourier z t * mFourier z u := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
      smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  rw [h]
  congr 1
  unfold mFourier
  rw [ContinuousMap.coe_mk, Finset.prod_eq_single j]
  · rw [momentumShift, Pi.single_eq_same, AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  · exact fun i _ hi ↦ by simp [momentumShift, Pi.single_eq_of_ne hi]
  · simp

/-- The mean of `sin² k_j` over the momentum torus is `1/2`. -/
theorem integral_sin_sq_momentum (j : Fin D) :
    ∫ t, Real.sin (physicalMomentum t j) ^ 2 ∂momentumMeasure D = 1 / 2 := by
  let f := fun t : UnitAddTorus (Fin D) ↦ Real.sin (physicalMomentum t j) ^ 2
  have hm : Measurable (fun t ↦ physicalMomentum t j) :=
    (measurable_pi_apply j).comp measurable_physicalMomentum
  have hi : Integrable f (momentumMeasure D) :=
    Integrable.of_bound (hm.sin.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _)
  have h (t) : f (t + momentumShift j (Real.pi / 2)) = 1 - f t := by
    obtain ⟨n, hn⟩ := physicalMomentum_add_shift t j (Real.pi / 2)
    unfold f
    rw [hn, Pi.add_apply, Pi.single_eq_same, mul_comm _ (n j : ℝ),
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two, Real.cos_sq']
  have he := integral_add_right_eq_self (μ := momentumMeasure D) f (momentumShift j (Real.pi / 2))
  simp_rw [h] at he
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at he
  change ∫ t, f t ∂momentumMeasure D = 1 / 2
  linarith

end LGT

end
