/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.QuadraticProbe
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The normalized displaced sum decreases when the precision increases

For a positive definite real matrix `A` on `ℝ^ι`, `ι` finite, a subgroup `M` of `ℤ^ι` and
`x ∈ ℝ^ι`, let `subgroupMass M A x = ∑_{k ∈ M} exp (-π (k-x)·A(k-x))` and
`subgroupRatio M A x = subgroupMass M A x / subgroupMass M A 0`. If `B - A` is positive
semidefinite, then

`subgroupRatio M B x ≤ subgroupRatio M A x`.

Equivalently, `subgroupRatio M A⁻¹ x` increases with the covariance matrix `A`. We differentiate
along the ray `A + t C`, where `C = B - A` and `t ≥ 0`. The derivative of
`log (subgroupMass M (A + t C) x)` is `-π` times the mean of `(k-x)·C(k-x)` under the displaced
Gaussian, and this mean is smallest for `x = 0`
(`ManyBody.IntegerGaussian.offsetMean_quadraticProbe_le`).

See Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Proposition 4.2, lines 916–952.

**Local fix.** The scaled coordinates of the source require a different power of the scale in the
derivative. The monotonicity is weak. See `docs/paper-gaps/rsd15_covariance_derivative.tex`.

The statements mention no gauge field; they are kept here while the interface for the quadratic
probes is unsettled.

## Main results

* `ManyBody.IntegerGaussian.hasDerivAt_subgroupMass_add_smul`: the derivative along a ray.
* `ManyBody.IntegerGaussian.subgroupRatio_antitone`: monotonicity in the precision.
* `ManyBody.IntegerGaussian.subgroupRatio_inv_mono`: monotonicity in the covariance.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A B C : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

private theorem offset_add_smul (A C : Matrix ι ι ℝ) (x : ι → ℝ) (k : ι → ℤ) (t : ℝ) :
    offset (A + t • C) x k =
      offset A x k * Real.exp (t * (-π * quadraticProbe C x k)) := by
  rw [offset, offset, quadraticProbe, ← Real.exp_add, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

private theorem offset_add_smul_le (A : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (x : ι → ℝ) (k : ι → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    offset (A + t • C) x k ≤ offset A x k := by
  rw [offset_add_smul]
  refine mul_le_of_le_one_right (offset_pos _ _ _).le (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonneg_of_nonpos ht
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
      (quadraticProbe_nonneg hC x k))

private theorem hasDerivAt_offset_add_smul (A C : Matrix ι ι ℝ) (x : ι → ℝ)
    (k : ι → ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ offset (A + s • C) x k)
      (-π * (quadraticProbe C x k * offset (A + t • C) x k)) t := by
  simp_rw [offset_add_smul]
  apply ((((hasDerivAt_id' t).mul_const (-π * quadraticProbe C x k)).exp).const_mul
    (offset A x k)).congr_deriv
  ring

/-- For positive definite `A` and positive semidefinite `C`, the displaced sum with precision
`A + t C` is continuous in `t ≥ 0`. -/
theorem continuousOn_subgroupMass_add_smul (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) :
    ContinuousOn (fun t : ℝ ↦ subgroupMass M (A + t • C) x) (Set.Ici 0) := by
  refine continuousOn_tsum (f := fun (k : M) (t : ℝ) ↦ offset (A + t • C) x k)
    (fun k t _ ↦ (hasDerivAt_offset_add_smul A C x k t).continuousAt.continuousWithinAt)
    (summable_subgroupOffset M hA x) (fun k t ht ↦ ?_)
  rw [Real.norm_of_nonneg (offset_pos _ _ _).le]
  exact offset_add_smul_le A hC x k ht

/-- For positive definite `A`, positive semidefinite `C` and `t > 0`, the derivative in `t` of the
displaced sum with precision `A + t C` is `-π` times this sum times the mean of `(k-x)·C(k-x)`.
See arXiv:1502.04796v3, lines 940–951. -/
theorem hasDerivAt_subgroupMass_add_smul (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ subgroupMass M (A + s • C) x)
      (-π * offsetMean M (A + t • C) x (quadraticProbe C x) * subgroupMass M (A + t • C) x)
      t := by
  have hp := hA.add_posSemidef (hC.smul ht.le)
  have he := hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : M) (s : ℝ) ↦ offset (A + s • C) x k)
    (g' := fun (k : M) (s : ℝ) ↦ -π * (quadraticProbe C x k * offset (A + s • C) x k))
    ((summable_quadraticProbe_mul_offset M hA hC x).mul_left π)
    isOpen_Ioi isPreconnected_Ioi (fun k s _ ↦ hasDerivAt_offset_add_smul A C x k s)
    (fun k s hs ↦ by
      have hq := quadraticProbe_nonneg hC x k
      rw [norm_mul, norm_neg, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg (mul_nonneg hq (offset_pos _ _ _).le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (offset_add_smul_le A hC x k (le_of_lt hs)) hq) Real.pi_pos.le)
    (Set.mem_Ioi.mpr ht) (summable_subgroupOffset M hp x) (Set.mem_Ioi.mpr ht)
  apply he.congr_deriv
  rw [tsum_mul_left, offsetMean, mul_assoc, div_mul_cancel₀ _ (subgroupMass_pos M hp x).ne']

/-- The logarithmic derivative in `t > 0` of the displaced sum with precision `A + t C` is `-π`
times the mean of `(k-x)·C(k-x)`. -/
theorem hasDerivAt_log_subgroupMass (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (subgroupMass M (A + s • C) x))
      (-π * offsetMean M (A + t • C) x (quadraticProbe C x)) t := by
  have hp := (subgroupMass_pos M (hA.add_posSemidef (hC.smul ht.le)) x).ne'
  exact ((hasDerivAt_subgroupMass_add_smul M hA hC x ht).log hp).congr_deriv
    (mul_div_cancel_right₀ _ hp)

/-- For positive definite `A` and positive semidefinite `C`, the logarithm of
`subgroupRatio M (A + t C) x` decreases in `t ≥ 0`. -/
theorem antitoneOn_log_subgroupRatio (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) :
    AntitoneOn (fun t : ℝ ↦ Real.log (subgroupRatio M (A + t • C) x)) (Set.Ici 0) := by
  let f (z : ι → ℝ) (t : ℝ) := Real.log (subgroupMass M (A + t • C) z)
  let d (z : ι → ℝ) (t : ℝ) := -π * offsetMean M (A + t • C) z (quadraticProbe C z)
  have hc (z : ι → ℝ) : ContinuousOn (f z) (Set.Ici 0) :=
    (continuousOn_subgroupMass_add_smul M hA hC z).log fun t ht ↦
      (subgroupMass_pos M (hA.add_posSemidef (hC.smul (Set.mem_Ici.mp ht))) z).ne'
  have ha : AntitoneOn (f x - f 0) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := d x - d 0) ((hc x).sub (hc 0)) ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact ((hasDerivAt_log_subgroupMass M hA hC x ht).sub
        (hasDerivAt_log_subgroupMass M hA hC 0 ht)).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      exact sub_nonpos.mpr (mul_le_mul_of_nonpos_left
        (offsetMean_quadraticProbe_le M (hA.add_posSemidef
          (hC.smul (Set.mem_Ioi.mp ht).le)) hC x) (neg_nonpos.mpr Real.pi_pos.le))
  have he (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      Real.log (subgroupRatio M (A + t • C) x) = (f x - f 0) t := by
    have hp := hA.add_posSemidef (hC.smul (Set.mem_Ici.mp ht))
    exact Real.log_div (subgroupMass_pos M hp x).ne' (subgroupMass_pos M hp 0).ne'
  intro t ht s hs hts
  dsimp only
  rw [he t ht, he s hs]
  exact ha ht hs hts

/-- If `A` is positive definite and `B - A` is positive semidefinite, then
`subgroupRatio M B x ≤ subgroupRatio M A x`. This is the precision formulation of
arXiv:1502.04796v3, Proposition 4.2, for an arbitrary subgroup `M`. -/
theorem subgroupRatio_antitone (hA : A.PosDef) (hBA : (B - A).PosSemidef) (x : ι → ℝ) :
    subgroupRatio M B x ≤ subgroupRatio M A x := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hBA
  apply (Real.log_le_log_iff (subgroupRatio_pos M hB x) (subgroupRatio_pos M hA x)).mp
  simpa using antitoneOn_log_subgroupRatio M hA hBA x
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one

private theorem inv_sub_inv_posSemidef [DecidableEq ι] (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hA.inv.isHermitian.sub hB.inv.isHermitian)
  intro x
  let u := A⁻¹ *ᵥ x
  let v := B⁻¹ *ᵥ x
  have hu : A *ᵥ u = x := by
    unfold u
    rw [mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have hv : B *ᵥ v = x := by
    unfold v
    rw [mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), one_mulVec]
  rw [star_trivial, sub_mulVec]
  change 0 ≤ x ⬝ᵥ (u - v)
  have he : x ⬝ᵥ (u - v) = v ⬝ᵥ (B - A) *ᵥ v + (u - v) ⬝ᵥ A *ᵥ (u - v) := by
    rw [sub_mulVec, hv, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_sub, dotProduct_sub, swap hA u v, hu, dotProduct_comm x u,
      dotProduct_comm x v]
    ring
  rw [he]
  simpa only [star_trivial] using add_nonneg (hBA.dotProduct_mulVec_nonneg v)
    (hA.posSemidef.dotProduct_mulVec_nonneg (u - v))

/-- Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Proposition 4.2, lines 916–952. If the
covariances `A` and `B` are positive definite and `B - A` is positive semidefinite, then
`subgroupRatio M A⁻¹ x ≤ subgroupRatio M B⁻¹ x`. The sign of the displacement is immaterial by
`subgroupMass_neg`. -/
theorem subgroupRatio_inv_mono [DecidableEq ι] (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B - A).PosSemidef) (x : ι → ℝ) :
    subgroupRatio M A⁻¹ x ≤ subgroupRatio M B⁻¹ x :=
  subgroupRatio_antitone M hB.inv (inv_sub_inv_posSemidef hA hB hBA) x

end ManyBody.IntegerGaussian
