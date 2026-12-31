/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.CovarianceMinimum
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Quadratic moments about a displaced centre

For a nonnegative quadratic form, the mean of the form evaluated on
the deviation from the prescribed centre is smallest when the centre
is zero. We sum the one-dimensional second moment comparison of
Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Corollary 3.2,
over a decomposition of the form into squares. This is the comparison
used in lines 940–951 for a change of metric.

Move this to QICLean with `CovarianceMinimum` when the unsettled
interface for quadratic and linear probes has been fixed.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

/-- The energy increment, in units of π, when one adds `C` to the precision. -/
def quadraticProbe (C : Matrix ι ι ℝ) (x : ι → ℝ) (k : ι → ℤ) : ℝ :=
  (embed k - x) ⬝ᵥ C *ᵥ (embed k - x)

theorem quadraticProbe_nonneg (hC : C.PosSemidef) (x : ι → ℝ) (k : ι → ℤ) :
    0 ≤ quadraticProbe C x k := by
  simpa only [star_trivial, quadraticProbe] using hC.dotProduct_mulVec_nonneg (embed k - x)

private theorem quadraticProbe_eq_sum (hC : C.PosSemidef) :
    ∃ (m : ℕ) (v : Fin m → ι → ℝ), ∀ (x : ι → ℝ) (k : ι → ℤ),
      quadraticProbe C x k = ∑ i, ((embed k - x) ⬝ᵥ v i) ^ 2 := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hC
  refine ⟨m, v, fun x k ↦ ?_⟩
  rw [quadraticProbe, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_mulVec, star_trivial, dotProduct_smul, op_smul_eq_mul,
    dotProduct_comm (v i), sq]

private theorem hasSum_sq_sub (hA : A.PosDef) (x u : ι → ℝ) (d : ℝ) :
    HasSum (fun k : M ↦ (embed k.val ⬝ᵥ u - d) ^ 2 * offset A x k / subgroupMass M A x)
      (offsetMean M A x (fun k ↦ (embed k ⬝ᵥ u) ^ 2) -
        2 * d * offsetMean M A x (fun k ↦ embed k ⬝ᵥ u) + d ^ 2) := by
  have hh (n : ℕ) := (summable_pow_mul_offset M hA x u n).hasSum.div_const
    (subgroupMass M A x)
  have h1 := hh 1
  simp only [pow_one] at h1
  have h0 := (summable_subgroupOffset M hA x).hasSum.div_const (subgroupMass M A x)
  change HasSum _ (subgroupMass M A x / subgroupMass M A x) at h0
  rw [div_self (subgroupMass_pos M hA x).ne'] at h0
  have ht := ((hh 2).sub (h1.mul_left (2 * d))).add (h0.mul_left (d ^ 2))
  rw [mul_one] at ht
  apply ht.congr_fun
  intro k
  ring

private theorem hasSum_probe (hA : A.PosDef) {m : ℕ} (v : Fin m → ι → ℝ)
    (hv : ∀ (x : ι → ℝ) (k : ι → ℤ),
      quadraticProbe C x k = ∑ i, ((embed k - x) ⬝ᵥ v i) ^ 2) (x : ι → ℝ) :
    HasSum (fun k : M ↦ quadraticProbe C x k * offset A x k / subgroupMass M A x)
      (∑ i, (offsetMean M A x (fun k ↦ (embed k ⬝ᵥ v i) ^ 2) -
        2 * (x ⬝ᵥ v i) * offsetMean M A x (fun k ↦ embed k ⬝ᵥ v i) +
        (x ⬝ᵥ v i) ^ 2)) := by
  refine (hasSum_sum (s := Finset.univ) (fun i _ ↦
    hasSum_sq_sub M hA x (v i) (x ⬝ᵥ v i))).congr_fun fun k ↦ ?_
  simp only [hv, sub_dotProduct, Finset.sum_mul, Finset.sum_div]

theorem summable_quadraticProbe_mul_offset (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) :
    Summable fun k : M ↦ quadraticProbe C x k * offset A x k := by
  obtain ⟨m, v, hv⟩ := quadraticProbe_eq_sum hC
  simpa only [div_mul_cancel₀ _ (subgroupMass_pos M hA x).ne'] using
    (hasSum_probe M hA v hv x).summable.mul_right (subgroupMass M A x)

/-- In every nonnegative quadratic form, the second moment about the
specified centre is minimal at zero. See arXiv:1502.04796v3, Corollary
3.2 and lines 940–951. The form tested here can be singular. -/
theorem offsetMean_quadraticProbe_le (hA : A.PosDef) (hC : C.PosSemidef)
    (x : ι → ℝ) :
    offsetMean M A 0 (quadraticProbe C 0) ≤ offsetMean M A x (quadraticProbe C x) := by
  obtain ⟨m, v, hv⟩ := quadraticProbe_eq_sum hC
  unfold offsetMean
  rw [← tsum_div_const, ← tsum_div_const,
    (hasSum_probe M hA v hv 0).tsum_eq, (hasSum_probe M hA v hv x).tsum_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [zero_dotProduct, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  linarith only [offsetMean_sq_le_variance M hA x (v i),
    sq_nonneg (offsetMean M A x (fun k ↦ embed k ⬝ᵥ v i) - x ⬝ᵥ v i)]

end ManyBody.IntegerGaussian
