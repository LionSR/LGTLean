/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.WeakLimit
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Operators given by their blocks, and the Schur test

Let `P_j`, `j ∈ κ`, be mutually orthogonal projections on a Hilbert space such that `P_j x = 0` for
all `j` only for `x = 0`; then `∑ j, P_j x = x` for every `x`
(`ManyBody.IsProjectionFamily.hasSum`), for instance the spectral projections of a self-adjoint
operator for a partition of its spectrum. A bounded operator is determined by its blocks
`P_j S P_k`. If operators `S_jk = P_j S_jk P_k` satisfy `‖S_jk‖ ≤ m_jk` and all the row sums and
column sums of `m` are at most `C`, then there is `S` with these blocks and `‖S‖ ≤ C`
(`ManyBody.IsProjectionFamily.exists_of_blocks`), the block form of the Schur test. The index set is
arbitrary. With `m` diagonal this gives the block-diagonal part of a bounded operator.

The file states no gauge theory and belongs in QICLean.

*Source.* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
Veränderlichen*, J. reine angew. Math. 140 (1911) 1–28, for scalar blocks.
-/

open Filter Topology
open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*}

/-- **A resolution of the identity**: mutually orthogonal projections whose kernels have the
intersection `0`. Their sum is `1` in the strong sense
(`ManyBody.IsProjectionFamily.hasSum`). -/
structure IsProjectionFamily (P : κ → E →L[ℂ] E) : Prop where
  /-- The `P_j` are orthogonal projections. -/
  isStarProjection (j : κ) : IsStarProjection (P j)
  /-- Their ranges are mutually orthogonal. -/
  mul_eq_zero {j k : κ} (h : j ≠ k) : P j * P k = 0
  /-- A vector with vanishing components is zero. -/
  eq_zero {x : E} (h : ∀ j, P j x = 0) : x = 0

namespace IsProjectionFamily

variable {P : κ → E →L[ℂ] E} (hP : IsProjectionFamily P)
include hP

theorem inner_apply (j : κ) (x y : E) : ⟪P j x, y⟫_ℂ = ⟪x, P j y⟫_ℂ := by
  conv_lhs => rw [← (hP.isStarProjection j).isSelfAdjoint.star_eq,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem apply_apply (j : κ) (x : E) : P j (P j x) = P j x :=
  congrArg (fun A : E →L[ℂ] E ↦ A x) (hP.isStarProjection j).isIdempotentElem

theorem apply_apply_of_ne {j k : κ} (h : j ≠ k) (x : E) : P j (P k x) = 0 :=
  congrArg (fun A : E →L[ℂ] E ↦ A x) (hP.mul_eq_zero h)

theorem re_inner_self (j : κ) (x : E) : RCLike.re ⟪P j x, x⟫_ℂ = ‖P j x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hP.inner_apply j x (P j x), hP.apply_apply,
    ← hP.inner_apply]

/-- **Bessel's inequality.** -/
theorem sum_norm_sq_le (s : Finset κ) (x : E) : ∑ j ∈ s, ‖P j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  set y := ∑ j ∈ s, P j x with hy
  have h1 : ∑ j ∈ s, ‖P j x‖ ^ 2 = RCLike.re ⟪y, x⟫_ℂ := by
    rw [hy, sum_inner, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hP.re_inner_self j x).symm
  have h2 : ∀ j ∈ s, P j y = P j x := fun j hj ↦ by
    rw [hy, map_sum, Finset.sum_eq_single j (fun k _ hk ↦ hP.apply_apply_of_ne hk.symm x)
      (fun h ↦ absurd hj h), hP.apply_apply]
  have h3 : ‖y‖ ^ 2 = RCLike.re ⟪y, x⟫_ℂ := by
    rw [← h1, ← inner_self_eq_norm_sq (𝕜 := ℂ) y]
    conv_lhs => rw [hy, sum_inner, map_sum, ← hy]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hP.re_inner_self j x, hP.inner_apply, h2 j hj, ← hP.inner_apply]
  have h4 : ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    rw [← sq, h3, mul_comm]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [h1, ← h3]
  rcases (norm_nonneg y).eq_or_lt with h5 | h5
  · rw [← h5, sq, mul_zero]
    positivity
  · exact pow_le_pow_left₀ h5.le (le_of_mul_le_mul_right h4 h5) 2

/-- **The sum of the projections is the identity** in the strong sense. -/
theorem hasSum (x : E) : HasSum (fun j ↦ P j x) x := by
  have h1 : OrthogonalFamily ℂ (fun j ↦ (P j).range) fun j ↦ (P j).range.subtypeₗᵢ := by
    rintro j k hjk ⟨_, v, rfl⟩ ⟨_, w, rfl⟩
    change ⟪P j v, P k w⟫_ℂ = 0
    rw [hP.inner_apply, hP.apply_apply_of_ne hjk, inner_zero_right]
  have h2 : Summable fun j ↦ P j x :=
    (h1.summable_iff_norm_sq_summable fun j ↦ ⟨P j x, x, rfl⟩).mpr
      (summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hP.sum_norm_sq_le s x)
  obtain ⟨y, hy⟩ := h2
  suffices x = y by
    nth_rw 2 [this]
    exact hy
  refine sub_eq_zero.mp (hP.eq_zero fun k ↦ ?_)
  have h3 := (hy.mapL (P k)).unique (hasSum_single k fun j hj ↦ hP.apply_apply_of_ne hj.symm x)
  rw [map_sub, h3, hP.apply_apply, sub_self]

/-- **Parseval's identity**: `∑ j, ‖P_j x‖² = ‖x‖²`. -/
theorem LGT.FluxTail.hasSum_norm_sq (x : E) : HasSum (fun j ↦ ‖P j x‖ ^ 2) (‖x‖ ^ 2) := by
  have h1 : HasSum (fun j ↦ ⟪x, P j x⟫_ℂ) ⟪x, x⟫_ℂ := (hP.hasSum x).mapL (innerSL ℂ x)
  have h2 := h1.mapL Complex.reCLM
  convert h2 using 1
  · funext j
    change _ = RCLike.re ⟪x, P j x⟫_ℂ
    rw [← hP.inner_apply, hP.re_inner_self]
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

/-- **A bounded operator is determined by its blocks.** -/
theorem ext_blocks {A B : E →L[ℂ] E} (h : ∀ j k, P j * A * P k = P j * B * P k) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (hP.eq_zero fun j ↦ ?_)
  have h1 := ((hP.hasSum x).mapL A).mapL (P j)
  have h2 := ((hP.hasSum x).mapL B).mapL (P j)
  have h3 : ∀ k, P j (A (P k x)) = P j (B (P k x)) := fun k ↦
    congrArg (fun C : E →L[ℂ] E ↦ C x) (h j k)
  simp only [h3] at h1
  rw [map_sub, h1.unique h2, sub_self]

/-- **The block Schur test.** Operators `S_jk = P_j S_jk P_k` with `‖S_jk‖ ≤ m_jk`, where all finite
partial sums of the rows and of the columns of `m` are at most `C`, are the blocks of an operator of
norm at most `C`. -/
theorem exists_of_blocks {B : κ → κ → E →L[ℂ] E} (hB : ∀ j k, P j * B j k * P k = B j k)
    {m : κ → κ → ℝ} (hm : ∀ j k, ‖B j k‖ ≤ m j k) {C : ℝ}
    (hrow : ∀ j (s : Finset κ), ∑ k ∈ s, m j k ≤ C)
    (hcol : ∀ k (s : Finset κ), ∑ j ∈ s, m j k ≤ C) (hC : 0 ≤ C) :
    ∃ S : E →L[ℂ] E, ‖S‖ ≤ C ∧ ∀ j k, P j * S * P k = B j k := by
  classical
  have hm0 : ∀ j k, 0 ≤ m j k := fun j k ↦ (norm_nonneg _).trans (hm j k)
  have hBa : ∀ j k x, P j (B j k (P k x)) = B j k x := fun j k x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (hB j k)
  set F : Finset κ → E →L[ℂ] E := fun s ↦ ∑ q ∈ s ×ˢ s, B q.1 q.2 with hF
  have hFn : ∀ s, ‖F s‖ ≤ C := fun s ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
    set y := F s x with hy
    have h1 : ‖y‖ * ‖y‖ ≤ ∑ q ∈ s ×ˢ s, m q.1 q.2 * (‖P q.2 x‖ * ‖P q.1 y‖) := by
      have h2 : ‖y‖ * ‖y‖ = ‖⟪y, y⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      have h2' : ⟪y, y⟫_ℂ = ∑ q ∈ s ×ˢ s, ⟪B q.1 q.2 x, y⟫_ℂ := by
        rw [← sum_inner, ← _root_.sum_apply]
      rw [h2, h2']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [← hBa, hP.inner_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (P q.1 y))
      exact ((B q.1 q.2).le_opNorm (P q.2 x)).trans
        (mul_le_mul_of_nonneg_right (hm _ _) (norm_nonneg _))
    have h3 : (∑ q ∈ s ×ˢ s, m q.1 q.2 * (‖P q.2 x‖ * ‖P q.1 y‖)) ^ 2 ≤
        (C * ‖x‖ ^ 2) * (C * ‖y‖ ^ 2) := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun q ↦ √(m q.1 q.2) * ‖P q.2 x‖)
        (fun q ↦ √(m q.1 q.2) * ‖P q.1 y‖)
      have h5 : ∀ q : κ × κ, √(m q.1 q.2) * ‖P q.2 x‖ * (√(m q.1 q.2) * ‖P q.1 y‖) =
          m q.1 q.2 * (‖P q.2 x‖ * ‖P q.1 y‖) := fun q ↦ by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hm0 _ _)]
      simp only [h5, mul_pow, Real.sq_sqrt (hm0 _ _)] at h4
      refine h4.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun q _ ↦
        mul_nonneg (hm0 _ _) (sq_nonneg _)) (by positivity))
      · rw [Finset.sum_product_right]
        simp only [← Finset.sum_mul]
        refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hcol k s)
          (sq_nonneg _)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hP.sum_norm_sq_le s x) hC
      · rw [Finset.sum_product]
        simp only [← Finset.sum_mul]
        refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hrow j s)
          (sq_nonneg _)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hP.sum_norm_sq_le s y) hC
    have h6 : ‖y‖ * ‖y‖ ≤ C * ‖x‖ * ‖y‖ := by
      refine h1.trans (le_of_sq_le_sq (h3.trans_eq (by ring)) (by positivity))
    rcases (norm_nonneg y).eq_or_lt with h7 | h7
    · rw [← h7]
      positivity
    · exact le_of_mul_le_mul_right h6 h7
  obtain ⟨S, hS, hlim⟩ := exists_weakLimit (Ultrafilter.of (atTop : Filter (Finset κ))) hFn
  refine ⟨S, hS, fun j k ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_⟩
  change ⟪P j (S (P k x)), y⟫_ℂ = _
  rw [hP.inner_apply]
  refine tendsto_nhds_unique (hlim (P k x) (P j y)) (tendsto_const_nhds.congr' ?_)
  refine Ultrafilter.of_le _ (Filter.mem_of_superset
    (Filter.mem_atTop ({j, k} : Finset κ)) fun s hs ↦ ?_)
  have hj : j ∈ s := hs (by simp)
  have hk : k ∈ s := hs (by simp)
  change ⟪B j k x, y⟫_ℂ = ⟪F s (P k x), P j y⟫_ℂ
  rw [← hP.inner_apply, hF, _root_.sum_apply, map_sum,
    Finset.sum_eq_single (j, k) (fun q _ hq ↦ ?_) (fun h ↦ absurd (by simp [hj, hk]) h), hBa]
  rw [← hBa]
  rcases eq_or_ne j q.1 with h1 | h1
  · have h2 : q.2 ≠ k := fun h2 ↦ hq (Prod.ext h1.symm h2)
    rw [hP.apply_apply_of_ne h2, map_zero, map_zero, map_zero]
  · rw [hP.apply_apply_of_ne h1]

/-! ### The block-diagonal part -/

private theorem exists_pinching (Y : E →L[ℂ] E) :
    ∃ D : E →L[ℂ] E, ‖D‖ ≤ ‖Y‖ ∧ (∀ j, P j * D * P j = P j * Y * P j) ∧
      ∀ j k, j ≠ k → P j * D * P k = 0 := by
  classical
  have hid : ∀ j, P j * P j = P j := fun j ↦ (hP.isStarProjection j).isIdempotentElem
  have hn : ∀ j, ‖P j‖ ≤ 1 := fun j ↦ (hP.isStarProjection j).norm_le
  obtain ⟨D, h1, h2⟩ := hP.exists_of_blocks
    (B := fun j k ↦ if j = k then P j * Y * P j else 0) (m := fun j k ↦ if j = k then ‖Y‖ else 0)
    (fun j k ↦ by
      split_ifs with h
      · subst h
        rw [← mul_assoc, ← mul_assoc, hid, mul_assoc, hid]
      · rw [mul_zero, zero_mul])
    (fun j k ↦ by
      split_ifs
      · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn j)).trans ?_)
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn j))
      · rw [norm_zero]) (C := ‖Y‖)
    (fun j s ↦ by
      rw [Finset.sum_ite_eq]
      split_ifs
      exacts [le_rfl, norm_nonneg _])
    (fun k s ↦ by
      rw [Finset.sum_ite_eq']
      split_ifs
      exacts [le_rfl, norm_nonneg _]) (norm_nonneg _)
  exact ⟨D, h1, fun j ↦ (h2 j j).trans (ite_eq_left rfl),
    fun j k h ↦ (h2 j k).trans (ite_eq_right h)⟩

/-- **The block-diagonal part** `𝒟 Y = ∑ j, P_j Y P_j` of a bounded operator, for an arbitrary index
set; its blocks are `P_j Y P_j` on the diagonal and zero off it. For a finite index set it is
`ManyBody.pinching`, see `ManyBody.IsProjectionFamily.pinching_eq`. -/
noncomputable def pinching : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun Y ↦ (hP.exists_pinching Y).choose
      map_add' := fun Y Z ↦ hP.ext_blocks fun j k ↦ by
        have h1 := (hP.exists_pinching (Y + Z)).choose_spec.2
        have h2 := (hP.exists_pinching Y).choose_spec.2
        have h3 := (hP.exists_pinching Z).choose_spec.2
        rcases eq_or_ne j k with rfl | h
        · rw [h1.1, mul_add, add_mul, mul_add, add_mul, h2.1, h3.1]
        · rw [h1.2 j k h, mul_add, add_mul, h2.2 j k h, h3.2 j k h, add_zero]
      map_smul' := fun a Y ↦ hP.ext_blocks fun j k ↦ by
        have h1 := (hP.exists_pinching (a • Y)).choose_spec.2
        have h2 := (hP.exists_pinching Y).choose_spec.2
        rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
        rcases eq_or_ne j k with rfl | h
        · rw [h1.1, h2.1, mul_smul_comm, smul_mul_assoc]
        · rw [h1.2 j k h, h2.2 j k h, smul_zero] } 1
    fun Y ↦ ((hP.exists_pinching Y).choose_spec.1).trans_eq (one_mul _).symm

theorem norm_pinching_le (Y : E →L[ℂ] E) : ‖hP.pinching Y‖ ≤ ‖Y‖ :=
  (hP.exists_pinching Y).choose_spec.1

theorem pinching_block (Y : E →L[ℂ] E) (j : κ) :
    P j * hP.pinching Y * P j = P j * Y * P j := (hP.exists_pinching Y).choose_spec.2.1 j

theorem pinching_block_of_ne (Y : E →L[ℂ] E) {j k : κ} (h : j ≠ k) :
    P j * hP.pinching Y * P k = 0 := (hP.exists_pinching Y).choose_spec.2.2 j k h

/-- The characterization of the block-diagonal part. -/
theorem eq_pinching {Y D : E →L[ℂ] E} (h1 : ∀ j, P j * D * P j = P j * Y * P j)
    (h2 : ∀ j k, j ≠ k → P j * D * P k = 0) : D = hP.pinching Y := by
  refine hP.ext_blocks fun j k ↦ ?_
  rcases eq_or_ne j k with rfl | h
  · rw [h1, hP.pinching_block]
  · rw [h2 j k h, hP.pinching_block_of_ne Y h]

theorem star_pinching (Y : E →L[ℂ] E) : star (hP.pinching Y) = hP.pinching (star Y) := by
  have hs : ∀ j k, ∀ A : E →L[ℂ] E, P j * star A * P k = star (P k * A * P j) := fun j k A ↦ by
    rw [star_mul, star_mul, (hP.isStarProjection j).isSelfAdjoint.star_eq,
      (hP.isStarProjection k).isSelfAdjoint.star_eq, mul_assoc]
  refine hP.eq_pinching (fun j ↦ ?_) fun j k h ↦ ?_
  · rw [hs, hs, hP.pinching_block]
  · rw [hs, hP.pinching_block_of_ne Y h.symm, star_zero]

/-- The block-diagonal part commutes with the projections. -/
theorem commute_pinching (Y : E →L[ℂ] E) (l : κ) : Commute (P l) (hP.pinching Y) := by
  have hid : ∀ j, P j * P j = P j := fun j ↦ (hP.isStarProjection j).isIdempotentElem
  refine hP.ext_blocks fun j k ↦ ?_
  have h3 : P j * (P l * hP.pinching Y) * P k = P j * P l * (hP.pinching Y * P k) := by
    simp only [mul_assoc]
  have h4 : P j * (hP.pinching Y * P l) * P k = P j * hP.pinching Y * (P l * P k) := by
    simp only [mul_assoc]
  rw [h3, h4]
  rcases eq_or_ne j l with rfl | hj
  · rcases eq_or_ne j k with rfl | hk
    · rw [hid, mul_assoc]
    · rw [hid, hP.mul_eq_zero hk, mul_zero, ← mul_assoc, hP.pinching_block_of_ne Y hk]
  · rw [hP.mul_eq_zero hj, zero_mul]
    rcases eq_or_ne l k with rfl | hk
    · rw [hid, hP.pinching_block_of_ne Y hj]
    · rw [hP.mul_eq_zero hk, mul_zero]

/-- If `R` commutes with the projections and `R Y = Y' R`, then `R 𝒟 Y = 𝒟 Y' R`. -/
theorem mul_pinching_eq {R Y Y' : E →L[ℂ] E} (hR : ∀ j, Commute (P j) R) (h : R * Y = Y' * R) :
    R * hP.pinching Y = hP.pinching Y' * R := by
  have h1 : ∀ j k, ∀ A : E →L[ℂ] E, P j * (R * A) * P k = R * (P j * A * P k) := fun j k A ↦ by
    rw [← mul_assoc, (hR j).eq]
    simp only [mul_assoc]
  have h2 : ∀ j k, ∀ A : E →L[ℂ] E, P j * (A * R) * P k = P j * A * P k * R := fun j k A ↦ by
    simp only [mul_assoc, (hR k).eq]
  refine hP.ext_blocks fun j k ↦ ?_
  rw [h1, h2]
  rcases eq_or_ne j k with rfl | hk
  · rw [hP.pinching_block, hP.pinching_block, ← h1, ← h2, h]
  · rw [hP.pinching_block_of_ne Y hk, hP.pinching_block_of_ne Y' hk, mul_zero, zero_mul]

end IsProjectionFamily

end ManyBody
