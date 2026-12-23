/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The union bound for commuting projections

Let `K i`, `i ∈ ι`, be finitely many closed subspaces of a Hilbert space whose orthogonal
projections commute, and `K = ⨅ i, K i`. The part of a vector outside `K` is controlled by its
parts outside the `K i`:

* `ManyBody.norm_sub_starProjection_iInf_sq_le` —
  `‖z - P_K z‖² ≤ ∑_i ‖z - P_i z‖²`. This is lemma `lem:union_bound` of arXiv:2110.06942
  (`main_quantum.tex`, lines 1007–1026), the origin of the factor `√N` for `N` quantum numbers;
* `ManyBody.norm_inner_sub_starProjection_iInf_le` —
  `|⟪w, z - P_K z⟫| ≤ ∑_i ‖w - P_i w‖ ‖z - P_i z‖`, which pairs the part of `w` that leaves `K i`
  with the part of `z` outside the same `K i`. It lets the coupling between `K` and its complement
  be estimated for each quantum number separately.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem starProjection_congr {K L : Submodule ℂ E} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (h : K = L) (z : E) :
    K.starProjection z = L.starProjection z := by
  subst h; rfl

/-- For commuting projections the projection onto the intersection is the product. -/
theorem starProjection_inf_apply {K L : Submodule ℂ E} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] [(K ⊓ L).HasOrthogonalProjection]
    (h : ∀ z, K.starProjection (L.starProjection z) = L.starProjection (K.starProjection z))
    (z : E) : (K ⊓ L).starProjection z = K.starProjection (L.starProjection z) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨K.starProjection_apply_mem _, ?_⟩ fun w hw ↦ ?_
  · rw [SetLike.mem_coe, h]
    exact L.starProjection_apply_mem _
  · have h1 := K.starProjection_inner_eq_zero (L.starProjection z) w hw.1
    have h2 := L.starProjection_inner_eq_zero z w hw.2
    rw [← sub_add_sub_cancel z (L.starProjection z), inner_add_left, h1, h2, add_zero]

/-- The parts of a vector inside and outside a subspace are orthogonal. -/
theorem norm_add_sq_of_mem_of_mem_orthogonal {K : Submodule ℂ E} {u v : E} (hu : u ∈ K)
    (hv : v ∈ Kᗮ) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have := norm_add_sq (𝕜 := ℂ) u v
  rwa [hv u hu, map_zero, mul_zero, add_zero] at this

variable {ι : Type*} {K : ι → Submodule ℂ E} [∀ i, (K i).HasOrthogonalProjection]

theorem isClosed_iInf_finset (s : Finset ι) :
    IsClosed ((⨅ i ∈ s, K i : Submodule ℂ E) : Set E) := by
  simp only [Submodule.coe_iInf]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  rw [← (K i).orthogonal_orthogonal]
  exact (K i)ᗮ.isClosed_orthogonal

theorem hasOrthogonalProjection_iInf_finset [CompleteSpace E] (s : Finset ι) :
    (⨅ i ∈ s, K i).HasOrthogonalProjection :=
  haveI : CompleteSpace (⨅ i ∈ s, K i : Submodule ℂ E) :=
    (isClosed_iInf_finset s).completeSpace_coe
  inferInstance

instance hasOrthogonalProjection_iInf [CompleteSpace E] [Finite ι] :
    (⨅ i, K i).HasOrthogonalProjection := by
  cases nonempty_fintype ι
  simpa using hasOrthogonalProjection_iInf_finset (K := K) Finset.univ

section Finset

variable (hcomm : ∀ i j z, (K i).starProjection ((K j).starProjection z) =
  (K j).starProjection ((K i).starProjection z))

include hcomm

/-- The projection onto a finite intersection commutes with each projection, and one more subspace
multiplies it by one more projection. -/
theorem starProjection_iInf_insert [CompleteSpace E] [DecidableEq ι] (s : Finset ι) (j : ι) :
    letI := hasOrthogonalProjection_iInf_finset (K := K)
    (∀ z, (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) =
      (⨅ i ∈ s, K i).starProjection ((K j).starProjection z)) ∧
    ∀ z, (⨅ i ∈ insert j s, K i).starProjection z =
      (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) := by
  let := hasOrthogonalProjection_iInf_finset (K := K)
  have hins : ∀ (s : Finset ι) (j : ι),
      (∀ z, (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) =
        (⨅ i ∈ s, K i).starProjection ((K j).starProjection z)) →
      ∀ z, (⨅ i ∈ insert j s, K i).starProjection z =
        (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) := by
    intro s j h z
    have he : (⨅ i ∈ insert j s, K i) = K j ⊓ ⨅ i ∈ s, K i := Finset.iInf_insert _ _ _
    have : (K j ⊓ ⨅ i ∈ s, K i).HasOrthogonalProjection := he ▸ inferInstance
    rw [← starProjection_inf_apply h z]
    exact starProjection_congr he z
  have hc : ∀ (s : Finset ι) (j : ι) z, (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) =
      (⨅ i ∈ s, K i).starProjection ((K j).starProjection z) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro j z
      have h1 : ∀ z, (⨅ i ∈ (∅ : Finset ι), K i).starProjection z = z := fun z ↦
        Submodule.starProjection_eq_self_iff.2 (by simp)
      rw [h1, h1]
    | insert k s _ ih =>
      intro j z
      rw [hins s k (ih k), hins s k (ih k), hcomm, ih j]
  exact ⟨hc s j, hins s j (hc s j)⟩

/-- **The union bound**: `‖z - P_K z‖² ≤ ∑_i ‖z - P_i z‖²` for the intersection `K` of finitely
many closed subspaces with commuting projections (arXiv:2110.06942, `lem:union_bound`, lines
1007–1026). -/
theorem norm_sub_starProjection_iInf_sq_le [CompleteSpace E] [Fintype ι] (z : E) :
    ‖z - (⨅ i, K i).starProjection z‖ ^ 2 ≤ ∑ i, ‖z - (K i).starProjection z‖ ^ 2 := by
  classical
  let := hasOrthogonalProjection_iInf_finset (K := K)
  have key : ∀ s : Finset ι, ‖z - (⨅ i ∈ s, K i).starProjection z‖ ^ 2 ≤
      ∑ i ∈ s, ‖z - (K i).starProjection z‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (⨅ i ∈ (∅ : Finset ι), K i).starProjection z = z :=
        Submodule.starProjection_eq_self_iff.2 (by simp)
      rw [h1, sub_self]
      simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, (starProjection_iInf_insert hcomm s j).2 z]
      have hsplit : z - (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) =
          (K j).starProjection (z - (⨅ i ∈ s, K i).starProjection z) +
            (z - (K j).starProjection z) := by
        rw [map_sub]; abel
      rw [hsplit, norm_add_sq_of_mem_of_mem_orthogonal ((K j).starProjection_apply_mem _)
        ((K j).sub_starProjection_mem_orthogonal z), add_comm]
      gcongr
      refine le_trans ?_ ih
      gcongr
      exact (K j).norm_starProjection_apply_le _
  have h := key Finset.univ
  have he : (⨅ i ∈ (Finset.univ : Finset ι), K i) = ⨅ i, K i := by simp
  rwa [starProjection_congr he z] at h

/-- **The coupling to the complement of an intersection, one subspace at a time**:
`|⟪w, z - P_K z⟫| ≤ ∑_i ‖w - P_i w‖ ‖z - P_i z‖` for the intersection `K` of finitely many closed
subspaces with commuting projections. -/
theorem norm_inner_sub_starProjection_iInf_le [CompleteSpace E] [Fintype ι] (w z : E) :
    ‖⟪w, z - (⨅ i, K i).starProjection z⟫_ℂ‖ ≤
      ∑ i, ‖w - (K i).starProjection w‖ * ‖z - (K i).starProjection z‖ := by
  classical
  let := hasOrthogonalProjection_iInf_finset (K := K)
  have key : ∀ (s : Finset ι) (w : E), ‖⟪w, z - (⨅ i ∈ s, K i).starProjection z⟫_ℂ‖ ≤
      ∑ i ∈ s, ‖w - (K i).starProjection w‖ * ‖z - (K i).starProjection z‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w
      have h1 : (⨅ i ∈ (∅ : Finset ι), K i).starProjection z = z :=
        Submodule.starProjection_eq_self_iff.2 (by simp)
      rw [h1, sub_self]
      simp
    | insert j s hj ih =>
      intro w
      rw [Finset.sum_insert hj, (starProjection_iInf_insert hcomm s j).2 z]
      have hsplit : z - (K j).starProjection ((⨅ i ∈ s, K i).starProjection z) =
          (z - (K j).starProjection z) +
            (K j).starProjection (z - (⨅ i ∈ s, K i).starProjection z) := by
        rw [map_sub]; abel
      rw [hsplit, inner_add_right]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have h0 : ⟪(K j).starProjection w, z - (K j).starProjection z⟫_ℂ = 0 :=
          (K j).sub_starProjection_mem_orthogonal z _ ((K j).starProjection_apply_mem w)
        have : ⟪w, z - (K j).starProjection z⟫_ℂ =
            ⟪w - (K j).starProjection w, z - (K j).starProjection z⟫_ℂ := by
          rw [inner_sub_left, h0, sub_zero]
        rw [this]
        exact norm_inner_le_norm _ _
      · rw [← (K j).inner_starProjection_left_eq_right]
        refine (ih _).trans (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [hcomm i j, ← map_sub]
        exact (K j).norm_starProjection_apply_le _
  have h := key Finset.univ w
  have he : (⨅ i ∈ (Finset.univ : Finset ι), K i) = ⨅ i, K i := by simp
  rwa [starProjection_congr he z] at h

end Finset

end ManyBody

end
