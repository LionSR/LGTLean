/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality

/-!
# Assembling local Hamiltonians

Rules for adding components, bounding changes of scale and placing a family of projections at
distinct sites. This belongs with spectral flow in QICLean after the local net interface settles.
-/

open Finset

noncomputable section

namespace ManyBody.SpectralFlow.HasTerms

variable {V A : Type*} [Fintype V] [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {m : ℕ} {D M N : ℝ} {g : Geometry V D m} {H K : A}

theorem mono (h : HasTerms 𝔄 g M H) (hle : M ≤ N) : HasTerms 𝔄 g N H := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T, ⟨hT.selfAdjoint, hT.mem, fun x ↦ (hT.norm_le x).trans hle⟩, he⟩

theorem add (h : HasTerms 𝔄 g M H) (h' : HasTerms 𝔄 g N K) : HasTerms 𝔄 g (M + N) (H + K) := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨fun x ↦ T x + B x, ⟨fun x ↦ (hT.selfAdjoint x).add (hB.selfAdjoint x),
    fun x ↦ add_mem (hT.mem x) (hB.mem x), fun x ↦ (norm_add_le ..).trans
      (add_le_add (hT.norm_le x) (hB.norm_le x))⟩, sum_add_distrib.symm⟩

theorem smul (h : HasTerms 𝔄 g M H) (t : ℝ) : HasTerms 𝔄 g (|t| * M) (t • H) := by
  obtain ⟨T, hT, rfl⟩ := h
  refine ⟨fun x ↦ t • T x, ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩, smul_sum⟩
  · rw [IsSelfAdjoint, star_smul, star_trivial, (hT.selfAdjoint x).star_eq]
  · rw [← Complex.coe_smul]
    exact (𝔄.region _).smul_mem (hT.mem x) _
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hT.norm_le x) (abs_nonneg _)

/-- Distinct centres suffice. Sites outside the image contribute zero. -/
theorem of_injective {ι : Type*} [Fintype ι] {f : ι → V} (hf : Function.Injective f)
    {T : ι → A} (hM : 0 ≤ M) (hsa : ∀ i, IsSelfAdjoint (T i))
    (hmem : ∀ i, T i ∈ 𝔄.region (g.ball (f i) 1)) (hn : ∀ i, ‖T i‖ ≤ M) :
    HasTerms 𝔄 g M (∑ i, T i) := by
  let B := Function.extend f T (fun _ ↦ (0 : A))
  have hzero (x : V) (hx : ¬∃ i, f i = x) : B x = 0 := Function.extend_apply' _ _ x hx
  have h (x : V) : IsSelfAdjoint (B x) ∧ B x ∈ 𝔄.region (g.ball x 1) ∧ ‖B x‖ ≤ M := by
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [show B (f i) = T i from hf.extend_apply ..]
      exact ⟨hsa i, hmem i, hn i⟩
    · rw [hzero x hx, norm_zero]
      exact ⟨IsSelfAdjoint.zero _, zero_mem _, hM⟩
  refine ⟨B, ⟨fun x ↦ (h x).1, fun x ↦ (h x).2.1, fun x ↦ (h x).2.2⟩, ?_⟩
  exact sum_of_injOn f hf.injOn (fun _ _ ↦ mem_univ _) (fun x _ hx ↦ hzero x fun ⟨i, hi⟩ ↦
    hx ⟨i, mem_univ _, hi⟩) (fun i _ ↦ (hf.extend_apply T _ i).symm)

/-- A sum of complementary local projections, at most one per centre, has local bound one. -/
theorem of_projections {ι : Type*} [Fintype ι] {f : ι → V} (hf : Function.Injective f)
    {P : ι → A} (hp : ∀ i, IsStarProjection (P i))
    (hmem : ∀ i, P i ∈ 𝔄.region (g.ball (f i) 1)) :
    HasTerms 𝔄 g 1 (∑ i, (1 - P i)) :=
  of_injective hf zero_le_one (fun i ↦ (hp i).one_sub.isSelfAdjoint)
    (fun i ↦ sub_mem (one_mem _) (hmem i)) (fun i ↦ (hp i).one_sub.norm_le _)

end ManyBody.SpectralFlow.HasTerms

end
