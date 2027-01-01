/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlockSchurTest
import LGTLean.Net.GapAverage
import LGTLean.Net.WeakLimit
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The inverse of the commutator for infinitely many separated levels

Let `P_j` be mutually orthogonal projections with sum `1`, for an arbitrary index set, and `d_j`
real numbers with `|d_j - d_k| ≥ Δ > 0` for `j ≠ k`. For every bounded operator `Y` there is a
bounded operator `Γ Y` with the blocks

`P_j (Γ Y) P_k = P_j Y P_k / (d_j - d_k)`, `j ≠ k`, and `P_j (Γ Y) P_j = 0`,

and `‖Γ Y‖ ≤ π / (2 Δ) ‖Y‖` (`ManyBody.IsProjectionFamily.exists_levelInverse`). The levels may be
unbounded and the ranges of the projections may have any dimension: `Γ Y` is the off-diagonal
solution of `[D, S] = Y - 𝒟 Y` for the operator `D = ∑ j, d_j P_j`, which need not be bounded. The
constant is that of `LGT.GapAverage.norm_primitive_le` for finitely many levels, and `Γ Y` is a weak
limit of these solutions. The absolute row sums `∑ k, 1 / |d_j - d_k|` need not be finite, so that
the block Schur test does not give the statement.

If `R` is the inverse of `D`, the equation is `(Γ Y) R - R (Γ Y) = R (Y - 𝒟 Y) R`
(`ManyBody.IsProjectionFamily.mul_sub_mul_eq`).

The file states no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.IsProjectionFamily.exists_levelInverse` — the operator `Γ`.
* `ManyBody.IsProjectionFamily.mul_sub_mul_eq` — the equation in terms of the inverse.
* `ManyBody.IsProjectionFamily.exists_nonneg_scalar` — the operator `∑ j, ρ_j P_j`.
-/

open Filter Topology
open scoped InnerProductSpace Real

namespace ManyBody

namespace IsProjectionFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {κ : Type*}
  {P : κ → E →L[ℂ] E}

omit [CompleteSpace E] in
/-- The blocks of a product with an operator that acts as a number on each range. -/
theorem block_mul_scalar {R : E →L[ℂ] E} {ρ : κ → ℂ} (hR : ∀ j, R * P j = ρ j • P j)
    (A : E →L[ℂ] E) (j k : κ) : P j * (A * R) * P k = ρ k • (P j * A * P k) := by
  rw [mul_assoc, mul_assoc A, hR, mul_smul_comm, mul_smul_comm, mul_assoc]

omit [CompleteSpace E] in
theorem block_scalar_mul {R : E →L[ℂ] E} {ρ : κ → ℂ} (hR : ∀ j, P j * R = ρ j • P j)
    (A : E →L[ℂ] E) (j k : κ) : P j * (R * A) * P k = ρ j • (P j * A * P k) := by
  rw [← mul_assoc, hR, smul_mul_assoc, smul_mul_assoc]

variable (hP : IsProjectionFamily P)
include hP

theorem mul_self (j : κ) : P j * P j = P j := (hP.isStarProjection j).isIdempotentElem

/-- The solution for one operator. -/
private theorem exists_solution {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ j k, j ≠ k → Δ ≤ |d j - d k|) (Y : E →L[ℂ] E) :
    ∃ S : E →L[ℂ] E, ‖S‖ ≤ π / (2 * Δ) * ‖Y‖ ∧ (∀ j, P j * S * P j = 0) ∧
      ∀ j k, j ≠ k → ((d j : ℂ) - d k) • (P j * S * P k) = P j * Y * P k := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : Finset κ → E →L[ℂ] E, ∀ s, N s = ∑ j ∈ s, (d j : ℂ) • P j :=
    ⟨_, fun _ ↦ rfl⟩
  have hNs : ∀ s, IsSelfAdjoint (N s) := fun s ↦ by
    rw [hN]
    refine isSelfAdjoint_sum s fun j _ ↦ ?_
    rw [Complex.coe_smul]
    exact (IsSelfAdjoint.all (d j)).smul (hP.isStarProjection j).isSelfAdjoint
  have hl : ∀ s, ∀ j ∈ s, N s * P j = (d j : ℂ) • P j := fun s j hj ↦ by
    rw [hN, Finset.sum_mul, Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [smul_mul_assoc, hP.mul_eq_zero hk, smul_zero]) fun h ↦ absurd hj h, smul_mul_assoc,
      hP.mul_self]
  have hr : ∀ s, ∀ j ∈ s, P j * N s = (d j : ℂ) • P j := fun s j hj ↦ by
    rw [hN, Finset.mul_sum, Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [mul_smul_comm, hP.mul_eq_zero hk.symm, smul_zero]) fun h ↦ absurd hj h, mul_smul_comm,
      hP.mul_self]
  obtain ⟨S, hS, hlim⟩ := exists_weakLimit (Ultrafilter.of (atTop : Filter (Finset κ)))
    fun s ↦ LGT.GapAverage.norm_primitive_le (hNs s) hΔ Y
  have hblock : ∀ (B : E →L[ℂ] E) (j k : κ) (z : ℂ), (∀ s, j ∈ s → k ∈ s →
      z • (P j * LGT.GapAverage.primitive (hNs s) hΔ Y * P k) = B) → z • (P j * S * P k) = B :=
    fun B j k z h ↦ by
      refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
      change ⟪z • P j (S (P k x)), y⟫_ℂ = _
      rw [inner_smul_left, hP.inner_apply]
      refine tendsto_nhds_unique ((hlim (P k x) (P j y)).const_mul _)
        (tendsto_const_nhds.congr' ?_)
      refine Ultrafilter.of_le _ (Filter.mem_of_superset
        (Filter.mem_atTop ({j, k} : Finset κ)) fun s hs ↦ ?_)
      change ⟪B x, y⟫_ℂ = _
      rw [← h s (hs (by simp)) (hs (by simp))]
      change ⟪z • P j (LGT.GapAverage.primitive (hNs s) hΔ Y (P k x)), y⟫_ℂ = _
      rw [inner_smul_left, hP.inner_apply]
  refine ⟨S, hS, fun j ↦ ?_, fun j k hjk ↦ hblock _ j k _ fun s hj hk ↦
    LGT.GapAverage.primitive_corner (hNs s) hΔ Y (hl s j hj) (hr s j hj) (hl s k hk) (hr s k hk)
      (hd j k hjk)⟩
  have h1 := hblock 0 j j 1 fun s hj _ ↦ by
    have h2 : Commute (P j) (N s) := (hr s j hj).trans (hl s j hj).symm
    rw [one_smul, ← LGT.GapAverage.primitive_mul_left (hNs s) hΔ Y h2,
      ← LGT.GapAverage.primitive_mul_right (hNs s) hΔ _ h2]
    refine LGT.GapAverage.primitive_of_commute (hNs s) hΔ ?_
    change P j * Y * P j * N s = N s * (P j * Y * P j)
    rw [mul_assoc, hr s j hj, ← mul_assoc (N s), ← mul_assoc (N s), hl s j hj, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc]
  rwa [one_smul] at h1

/-- **The inverse of the commutator for infinitely many separated levels.** If `|d_j - d_k| ≥ Δ` for
`j ≠ k`, there is a bounded linear `Γ` with `(d_j - d_k) P_j (Γ Y) P_k = P_j Y P_k` for `j ≠ k`,
`P_j (Γ Y) P_j = 0`, `‖Γ Y‖ ≤ π / (2 Δ) ‖Y‖` and `(Γ Y)* = -Γ (Y*)`. -/
theorem exists_levelInverse {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ j k, j ≠ k → Δ ≤ |d j - d k|) :
    ∃ Γ : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E), (∀ Y, ‖Γ Y‖ ≤ π / (2 * Δ) * ‖Y‖) ∧
      (∀ Y j, P j * Γ Y * P j = 0) ∧
      (∀ Y j k, j ≠ k → ((d j : ℂ) - d k) • (P j * Γ Y * P k) = P j * Y * P k) ∧
      ∀ Y, star (Γ Y) = -Γ (star Y) := by
  choose S hS h0 h1 using hP.exists_solution hΔ hd
  have hne : ∀ j k, j ≠ k → ((d j : ℂ) - d k) ≠ 0 := fun j k hjk ↦ by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hΔ.trans_le (hd j k hjk)))
  have huniq : ∀ {A : E →L[ℂ] E} (Y), (∀ j, P j * A * P j = 0) →
      (∀ j k, j ≠ k → ((d j : ℂ) - d k) • (P j * A * P k) = P j * Y * P k) → S Y = A :=
    fun {A} Y h2 h3 ↦ hP.ext_blocks fun j k ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · rw [h0, h2]
      · exact smul_right_injective _ (hne j k hjk) ((h1 Y j k hjk).trans (h3 j k hjk).symm)
  refine ⟨LinearMap.mkContinuous
    { toFun := S
      map_add' := fun Y Z ↦ huniq _ (fun j ↦ ?_) fun j k hjk ↦ ?_
      map_smul' := fun a Y ↦ huniq _ (fun j ↦ ?_) fun j k hjk ↦ ?_ } (π / (2 * Δ)) hS, hS, h0, h1,
    fun Y ↦ ?_⟩
  · rw [mul_add, add_mul, h0, h0, add_zero]
  · rw [mul_add, add_mul, smul_add, h1 _ j k hjk, h1 _ j k hjk, mul_add, add_mul]
  · rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, h0, smul_zero]
  · rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_comm, h1 _ j k hjk, mul_smul_comm,
      smul_mul_assoc]
  · have hs : ∀ j k, ∀ A : E →L[ℂ] E, P j * star A * P k = star (P k * A * P j) := fun j k A ↦ by
      rw [star_mul, star_mul, (hP.isStarProjection j).isSelfAdjoint.star_eq,
        (hP.isStarProjection k).isSelfAdjoint.star_eq, mul_assoc]
    change star (S Y) = -S (star Y)
    rw [huniq (A := -star (S Y)) (star Y) (fun j ↦ ?_) fun j k hjk ↦ ?_, neg_neg]
    · rw [mul_neg, neg_mul, hs, h0, star_zero, neg_zero]
    · rw [mul_neg, neg_mul, hs, hs, ← h1 Y k j hjk.symm, star_smul, star_sub, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, smul_neg, ← neg_smul, neg_sub]

/-- **The equation in terms of the inverse**: if `R` acts as `1 / d_j` on the range of `P_j`, the
operator `S` with the blocks `P_j Y P_k / (d_j - d_k)` satisfies `S R - R S = R (Y - 𝒟 Y) R`. -/
theorem mul_sub_mul_eq {d : κ → ℝ} (hd0 : ∀ j, d j ≠ 0) {R : E →L[ℂ] E}
    (hR : ∀ j, R * P j = ((d j)⁻¹ : ℂ) • P j) (hR' : ∀ j, P j * R = ((d j)⁻¹ : ℂ) • P j)
    {S Y : E →L[ℂ] E} (h0 : ∀ j, P j * S * P j = 0)
    (h1 : ∀ j k, j ≠ k → ((d j : ℂ) - d k) • (P j * S * P k) = P j * Y * P k) :
    S * R - R * S = R * (Y - hP.pinching Y) * R := by
  refine hP.ext_blocks fun j k ↦ ?_
  rw [mul_sub, sub_mul, block_mul_scalar hR, block_scalar_mul hR', block_mul_scalar hR,
    block_scalar_mul hR', mul_sub, sub_mul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [h0, hP.pinching_block, sub_self, sub_self, smul_zero, smul_zero]
  · rw [hP.pinching_block_of_ne Y hjk, sub_zero, ← h1 j k hjk, smul_smul, smul_smul, ← sub_smul]
    congr 1
    have h2 : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd0 j)
    have h3 : (d k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd0 k)
    field_simp

/-- The block-diagonal part of a product with an operator that commutes with the projections. -/
theorem pinching_mul_left {R : E →L[ℂ] E} (hR : ∀ j, Commute (P j) R) (Y : E →L[ℂ] E) :
    hP.pinching (R * Y) = R * hP.pinching Y := by
  have h1 : ∀ j k, ∀ A : E →L[ℂ] E, P j * (R * A) * P k = R * (P j * A * P k) := fun j k A ↦ by
    rw [← mul_assoc, (hR j).eq]
    simp only [mul_assoc]
  exact (hP.eq_pinching (fun j ↦ by rw [h1, h1, hP.pinching_block]) fun j k h ↦ by
    rw [h1, hP.pinching_block_of_ne Y h, mul_zero]).symm

theorem pinching_mul_right {R : E →L[ℂ] E} (hR : ∀ j, Commute (P j) R) (Y : E →L[ℂ] E) :
    hP.pinching (Y * R) = hP.pinching Y * R := by
  have h1 : ∀ j k, ∀ A : E →L[ℂ] E, P j * (A * R) * P k = P j * A * P k * R := fun j k A ↦ by
    simp only [mul_assoc, (hR k).eq]
  exact (hP.eq_pinching (fun j ↦ by rw [h1, h1, hP.pinching_block]) fun j k h ↦ by
    rw [h1, hP.pinching_block_of_ne Y h, zero_mul]).symm

/-- **The operator `∑ j, ρ_j P_j`** for a bounded family of nonnegative numbers `ρ_j`: a bounded
positive operator that acts as `ρ_j` on the range of `P_j`. -/
theorem exists_nonneg_scalar {ρ : κ → ℝ} {C : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hρC : ∀ j, ρ j ≤ C)
    (hC : 0 ≤ C) :
    ∃ R : E →L[ℂ] E, ‖R‖ ≤ C ∧ 0 ≤ R ∧ (∀ j, R * P j = (ρ j : ℂ) • P j) ∧
      ∀ j, P j * R = (ρ j : ℂ) • P j := by
  classical
  obtain ⟨R, hRn, hRb⟩ := hP.exists_of_blocks
    (B := fun j k ↦ if j = k then (ρ j : ℂ) • P j else 0) (m := fun j k ↦ if j = k then C else 0)
    (fun j k ↦ by
      split_ifs with h
      · rw [← h, mul_smul_comm, smul_mul_assoc, hP.mul_self, hP.mul_self]
      · rw [mul_zero, zero_mul])
    (fun j k ↦ by
      split_ifs
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ j)]
        exact (mul_le_of_le_one_right (hρ j) (hP.isStarProjection j).norm_le).trans (hρC j)
      · rw [norm_zero]) (C := C)
    (fun j s ↦ by
      rw [Finset.sum_ite_eq]
      split_ifs
      exacts [le_rfl, hC])
    (fun k s ↦ by
      rw [Finset.sum_ite_eq']
      split_ifs
      exacts [le_rfl, hC]) hC
  have h1 : ∀ j, R * P j = (ρ j : ℂ) • P j := fun j ↦ hP.ext_blocks fun i k ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · rw [mul_assoc, mul_assoc, hP.mul_self, ← mul_assoc, hRb, mul_smul_comm, smul_mul_assoc,
        mul_assoc, hP.mul_self]
      split_ifs with h
      · rw [h, hP.mul_self]
      · rw [hP.mul_eq_zero h, smul_zero]
    · rw [mul_assoc, mul_assoc, hP.mul_eq_zero hjk, mul_zero, mul_zero, mul_smul_comm,
        smul_mul_assoc, mul_assoc, hP.mul_eq_zero hjk, mul_zero, smul_zero]
  have h2 : ∀ j, P j * R = (ρ j : ℂ) • P j := fun j ↦ hP.ext_blocks fun i k ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rw [← mul_assoc, hP.mul_self, hRb, mul_smul_comm, smul_mul_assoc, hP.mul_self]
      split_ifs with h
      · rw [← h, hP.mul_self]
      · rw [hP.mul_eq_zero h, smul_zero]
    · rw [← mul_assoc, hP.mul_eq_zero hij, zero_mul, zero_mul, mul_smul_comm, smul_mul_assoc,
        hP.mul_eq_zero hij, zero_mul, smul_zero]
  have h3 : ∀ x, HasSum (fun j ↦ ((ρ j * ‖P j x‖ ^ 2 : ℝ) : ℂ)) ⟪x, R x⟫_ℂ := fun x ↦ by
    refine ((hP.hasSum (R x)).mapL (innerSL ℂ x)).congr_fun fun j ↦ ?_
    change _ = ⟪x, P j (R x)⟫_ℂ
    rw [show P j (R x) = (ρ j : ℂ) • P j x from congrArg (fun A : E →L[ℂ] E ↦ A x) (h2 j),
      inner_smul_right, Complex.ofReal_mul, show ⟪x, P j x⟫_ℂ = ⟪P j x, P j x⟫_ℂ by
        rw [hP.inner_apply, hP.apply_apply], inner_self_eq_norm_sq_to_K]
    simp
  refine ⟨R, hRn, ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff_complex R).mpr fun x ↦ ?_), h1, h2⟩
  have h4 : (⟪x, R x⟫_ℂ).im = 0 := (Complex.hasSum_im (h3 x)).unique (by
    simpa only [Complex.ofReal_im] using hasSum_zero)
  have h5 : 0 ≤ (⟪x, R x⟫_ℂ).re := (Complex.hasSum_re (h3 x)).nonneg fun j ↦ by
    rw [Complex.ofReal_re]
    exact mul_nonneg (hρ j) (sq_nonneg _)
  have h6 : ⟪R x, x⟫_ℂ = (starRingEnd ℂ) ⟪x, R x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h6]
  refine ⟨Complex.ext rfl ?_, h5⟩
  rw [Complex.conj_im, h4, neg_zero]
  rfl

end IsProjectionFamily

end ManyBody
