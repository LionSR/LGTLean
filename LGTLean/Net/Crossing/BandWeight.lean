/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BandProjection

/-!
# The weight of a positive matrix on a subspace

Let `W` be a subspace of a finite-dimensional Hilbert space with orthogonal projection `P_W`, and
`b` a real number. The predicate `BandWeightLE W b ρ` says

    Re Tr (P_W ρ) ≤ b · Re Tr ρ.

For a density matrix `ρ` this bounds the probability of finding the state in `W` by `b`. As both
sides are linear in `ρ`, the condition passes to sums, and it is meaningful for the unnormalized
states that belong to the outcomes of a measurement.

For a vector `x` and `b ≥ 0` the condition on `ρ = |x⟩⟨x|` follows from a bound on overlaps: if the
normalized multiples `u` of `x` satisfy `|⟨u, y⟩|² ≤ b` for all unit vectors `y ∈ W`, then the
normalized projection of `x` to `W` is such a `y`, and `‖P_W x‖² ≤ b ‖x‖²`.

## Main definitions

* `ManyBody.Crossing.BandWeightLE`.

## Main results

* `ManyBody.Crossing.projection_le_of_overlap`: from overlaps to the norm of the projection.
* `ManyBody.Crossing.BandWeightLE.sum`, `ManyBody.Crossing.BandWeightLE.pure`,
  `ManyBody.Crossing.BandWeightLE.branch`: sums, rank-one matrices, and their images `K ρ K*`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {x : EuclideanSpace ℂ n} {b : ℝ}

omit [DecidableEq n] in
private theorem inner_proj (W : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n) :
    ⟪x, W.starProjection x⟫_ℂ = ↑(‖W.starProjection x‖ ^ 2) := by
  have h := W.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  simpa using h

omit [DecidableEq n] in
private theorem normalize {x : EuclideanSpace ℂ n} (h : x ≠ 0) : ‖(↑‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  simp [norm_smul, h]

omit [DecidableEq n] in
/-- If `0 ≤ b` and `|⟨x, y⟩|² ≤ b` for all unit vectors `y ∈ W`, then `‖P_W x‖² ≤ b`. -/
theorem projection_le_of_overlap (hb : 0 ≤ b)
    (h : ∀ y ∈ W, ‖y‖ = 1 → ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ b) :
    ‖W.starProjection x‖ ^ 2 ≤ b := by
  let y := W.starProjection x
  by_cases hy : y = 0
  · simpa [← show y = W.starProjection x from rfl, hy] using hb
  let z := (↑‖y‖ : ℂ)⁻¹
  have he : ‖⟪x, z • y⟫_ℂ‖ = ‖y‖ := by
    rw [inner_smul_right, show ⟪x, y⟫_ℂ = ↑(‖y‖ ^ 2) from inner_proj W x, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    simp only [z, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), one_mul]
  have h' := h (z • y) (W.smul_mem _ (W.starProjection_apply_mem x)) (normalize hy)
  rw [he] at h'
  exact h'

/-- `Re Tr (P_W ρ) ≤ b · Re Tr ρ`, where `P_W` is the orthogonal projection onto `W`. The matrix
`ρ` is not assumed normalized. -/
def BandWeightLE (W : Submodule ℂ (EuclideanSpace ℂ n)) (b : ℝ) (ρ : Matrix n n ℂ) : Prop :=
  (W.starProjectionMatrix * ρ).trace.re ≤ b * ρ.trace.re

/-- A finite sum of matrices with `BandWeightLE W b` has the same property. -/
theorem BandWeightLE.sum {S : Finset ι} {ρ : ι → Matrix n n ℂ}
    (h : ∀ i ∈ S, BandWeightLE W b (ρ i)) : BandWeightLE W b (∑ i ∈ S, ρ i) := by
  rw [BandWeightLE, Matrix.mul_sum, trace_sum, trace_sum, Complex.re_sum, Complex.re_sum, mul_sum]
  exact sum_le_sum h

/-- Let `0 ≤ b`. If every unit multiple `z x` of `x` satisfies `|⟨z x, y⟩|² ≤ b` for all unit
vectors `y ∈ W`, then `BandWeightLE W b` holds for `|x⟩⟨x|`. -/
theorem BandWeightLE.pure (hb : 0 ≤ b)
    (h : ∀ z : ℂ, ‖z • x‖ = 1 → ∀ y ∈ W, ‖y‖ = 1 → ‖⟪z • x, y⟫_ℂ‖ ^ 2 ≤ b) :
    BandWeightLE W b (vecMulVec x.ofLp (star x.ofLp)) := by
  rw [BandWeightLE, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec]
  change (⟪x, toEuclideanLin W.starProjectionMatrix x⟫_ℂ).re ≤ b * (⟪x, x⟫_ℂ).re
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe, inner_proj,
    Complex.ofReal_re, inner_self_eq_norm_sq_to_K]
  have hxx : ((↑‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change _ ≤ b * ((↑‖x‖ : ℂ) ^ 2).re
  rw [hxx]
  by_cases hx : x = 0
  · simp [hx]
  have h1 := projection_le_of_overlap hb (h _ (normalize hx))
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  exact h1.trans_eq (mul_comm ..)

/-- Let `0 ≤ b`. If every unit multiple of `K u` has squared overlap at most `b` with all unit
vectors of `W`, then `BandWeightLE W b` holds for `K |u⟩⟨u| K*`. -/
theorem BandWeightLE.branch {K : Matrix n m ℂ} {u : m → ℂ} (hb : 0 ≤ b)
    (h : ∀ z : ℂ, ‖z • WithLp.toLp 2 (K *ᵥ u)‖ = 1 →
      ∀ y ∈ W, ‖y‖ = 1 → ‖⟪z • WithLp.toLp 2 (K *ᵥ u), y⟫_ℂ‖ ^ 2 ≤ b) :
    BandWeightLE W b (K * vecMulVec u (star u) * Kᴴ) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  exact BandWeightLE.pure (x := WithLp.toLp 2 (K *ᵥ u)) hb h

end ManyBody.Crossing

end
