/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Precision
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The derivative of the normalized displaced sum with respect to a scale

Let `B` and `C` be positive semidefinite real matrices on `ℝ^ι`, `ι` finite, with `B + C` positive
definite, and let `M` be a subgroup of `ℤ^ι`. We scale the part `C` of the precision: for `r > 0`
the precision is `B + (s/r)² C`, so that `C` is its value at `r = s`. Let `f(r)` be the quotient
of `∑_{k ∈ M} exp (-π (k-x)·A(k-x))` by its value at `x = 0`, for this precision `A`. Then at
`r = s`

`f'(s) = (2π f(s) / s) (E_x[(k-x)·C(k-x)] - E_0[k·Ck])`,

where `E_x` is the mean under the Gaussian with precision `B + C` displaced by `x`.

**Local fix.** Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 941–951. If the second
moment is taken in scaled coordinates, the prefactor contains `1 / s`. We also show that the
printed formula, with `1 / s³`, fails for the full one-dimensional lattice of spacing two at the
scale `s = 2`. See `docs/paper-gaps/rsd15_covariance_derivative.tex`.

The statements mention no gauge field; they are kept here while the interface for the scale
parameter of gauge couplings is unsettled.

## Main results

* `ManyBody.IntegerGaussian.hasDerivAt_subgroupRatio_scale`: the derivative.
* `ManyBody.IntegerGaussian.not_hasDerivAt_printed_scale`: the counterexample to the printed
  prefactor.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {B C : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

omit [Fintype ι] in
private theorem posDef_half (hB : B.PosSemidef) (h : (B + C).PosDef) :
    (B + (1 / 2 : ℝ) • C).PosDef := by
  have he : B + (1 / 2 : ℝ) • C = (1 / 2 : ℝ) • (B + C + B) := by
    module
  rw [he]
  exact (h.add_posSemidef hB).smul (by norm_num)

private theorem hasDerivAt_scale_mass (hB : B.PosSemidef) (hC : C.PosSemidef)
    (h : (B + C).PosDef) (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ subgroupMass M (B + (s / r) ^ 2 • C) x)
      (2 * π / s * offsetMean M (B + C) x (quadraticProbe C x) *
        subgroupMass M (B + C) x) s := by
  let t (r : ℝ) := (s / r) ^ 2 - 1 / 2
  have ht : 0 < t s := by simp [t, hs.ne']; norm_num
  have he (r : ℝ) : B + (1 / 2 : ℝ) • C + t r • C = B + (s / r) ^ 2 • C := by
    rw [add_assoc, ← add_smul]
    simp [t]
  have hd : HasDerivAt t (-2 / s) s := by
    refine ((((hasDerivAt_const s s).fun_div (hasDerivAt_id' s) hs.ne').pow 2).sub_const
      (1 / 2)).congr_deriv ?_
    field_simp
    ring
  have hm := (hasDerivAt_subgroupMass_add_smul M (posDef_half hB h) hC x ht).comp s hd
  simp only [Function.comp_def, he, div_self hs.ne', one_pow, one_smul] at hm
  apply hm.congr_deriv
  ring

/-- Let `B`, `C` be positive semidefinite with `B + C` positive definite and `s > 0`. The
derivative at `r = s` of `subgroupRatio M (B + (s/r)² C) x` is `2π/s` times its value times the
difference of the means of `(k-x)·C(k-x)` at the displacement `x` and of `k·Ck` at zero
displacement. This is the derivative in arXiv:1502.04796v3, lines 941–951, in scaled coordinates,
where `C` is the contribution of the chosen coordinates at the scale `s`; see
`docs/paper-gaps/rsd15_covariance_derivative.tex`. -/
theorem hasDerivAt_subgroupRatio_scale (hB : B.PosSemidef) (hC : C.PosSemidef)
    (h : (B + C).PosDef) (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ subgroupRatio M (B + (s / r) ^ 2 • C) x)
      (2 * π * subgroupRatio M (B + C) x / s *
        (offsetMean M (B + C) x (quadraticProbe C x) -
          offsetMean M (B + C) 0 (quadraticProbe C 0))) s := by
  have h0 := (subgroupMass_pos M h 0).ne'
  have hn : subgroupMass M (B + (s / s) ^ 2 • C) 0 ≠ 0 := by
    simpa only [div_self hs.ne', one_pow, one_smul] using h0
  apply ((hasDerivAt_scale_mass M hB hC h x hs).fun_div
    (hasDerivAt_scale_mass M hB hC h 0 hs) hn).congr_deriv
  rw [div_self hs.ne', one_pow, one_smul, subgroupRatio]
  field_simp

section Line

private theorem unit_secondMoment :
    offsetMean ⊤ (1 : Matrix Unit Unit ℝ) 0 (quadraticProbe 1 0) = 1 / (4 * π) := by
  let A : Matrix Unit Unit ℝ := 1
  let v : Unit → ℝ := fun _ ↦ 1
  have ha : A.PosDef := PosDef.one
  have he : A⁻¹ = A := by simp [A]
  have hm := dual_identity ha v
  rw [he, show A *ᵥ v = v from one_mulVec v,
    show v ⬝ᵥ v = 1 by simp [dotProduct, v]] at hm
  have hm' : moment A v = 1 / (4 * π) := by
    have h : 1 / (2 * π) = 2 * (1 / (4 * π)) := by ring
    linarith
  rw [← hm', offsetMean_top, offset_zero, moment, mass]
  have hq : quadraticProbe A 0 = fun k ↦ (embed k ⬝ᵥ v) ^ 2 := by
    funext k
    simp [quadraticProbe, dotProduct, v, A, sq]
  rw [hq]

private theorem half_secondMoment :
    let x : Unit → ℝ := fun _ ↦ 1 / 2
    1 / 4 ≤ offsetMean ⊤ (1 : Matrix Unit Unit ℝ) x (quadraticProbe 1 x) := by
  intro x
  have ha : (1 : Matrix Unit Unit ℝ).PosDef := PosDef.one
  rw [offsetMean, le_div_iff₀ (subgroupMass_pos ⊤ ha x), subgroupMass, ← tsum_mul_left]
  refine ((summable_subgroupOffset ⊤ ha x).mul_left (1 / 4)).tsum_le_tsum (fun k ↦
    mul_le_mul_of_nonneg_right ?_ (offset_pos _ _ _).le)
    (summable_quadraticProbe_mul_offset ⊤ ha PosSemidef.one x)
  simp only [quadraticProbe, one_mulVec, dotProduct, Fintype.sum_unique, Pi.sub_apply, embed, x]
  set z := k.val (default : Unit)
  have hz : (z : ℝ) ≤ 0 ∨ 1 ≤ (z : ℝ) := by
    exact_mod_cast (show z ≤ 0 ∨ 1 ≤ z by omega)
  rcases hz with hz | hz
  · nlinarith
  · nlinarith

/-- On the lattice `2ℤ` at scale two with displacement one, the derivative printed in
arXiv:1502.04796v3, lines 943–951, with the prefactor `2π/s³`, is not the derivative if the second
moments are taken in scaled coordinates. In the basis of `2ℤ` the displacement has the coordinate
one half. See `docs/paper-gaps/rsd15_covariance_derivative.tex`. -/
theorem not_hasDerivAt_printed_scale :
    let x : Unit → ℝ := fun _ ↦ 1 / 2
    let A : Matrix Unit Unit ℝ := 1
    ¬ HasDerivAt (fun r : ℝ ↦ subgroupRatio ⊤ ((2 / r) ^ 2 • A) x)
      (2 * π * subgroupRatio ⊤ A x / 2 ^ 3 *
        (offsetMean ⊤ A x (quadraticProbe A x) - offsetMean ⊤ A 0 (quadraticProbe A 0))) 2 := by
  intro x A hp
  have ha : A.PosDef := PosDef.one
  have h := hasDerivAt_subgroupRatio_scale ⊤ (B := 0) PosSemidef.zero ha.posSemidef
    (by simpa using ha) x (by norm_num : (0 : ℝ) < 2)
  simp only [zero_add] at h
  have hx : offsetMean ⊤ A 0 (quadraticProbe A 0) < offsetMean ⊤ A x (quadraticProbe A x) := by
    rw [unit_secondMoment]
    refine lt_of_lt_of_le ?_ half_secondMoment
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hr := subgroupRatio_pos ⊤ ha x
  have he := h.unique hp
  linarith only [he, mul_pos (mul_pos Real.pi_pos hr) (sub_pos.mpr hx)]

end Line

end ManyBody.IntegerGaussian
