/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Slices

/-!
# Two comparisons for a joint circuit output

Project onto the entire target tensor the environment. The best
vector attains the marginal weight. Its partner has zero overlap
and the same marginal on the environment.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

/-- Weight of the physical band after tracing out the environment. -/
def mass (e : T × R ≃ Z) (W : Submodule ℂ ℍ) (v : ℙ) :=
  ∑ r, ‖W.starProjection (slice e v r)‖ ^ 2

omit [Fintype R] in
/-- Orthogonal partner without enlarging the band. -/
theorem partner [Finite R] (hd : 1 < Module.finrank ℂ W) (hv : ∀ i, slice e v i ∈ W) :
    ∃ w, Partners e W v w ∧ ⟪v, w⟫_ℂ = 0 := by
  let _ := Fintype.ofFinite R
  let x : R → W := fun i ↦ ⟨slice e v i, hv i⟩
  obtain ⟨U, hu⟩ := twist hd x
  refine ⟨collect e fun i ↦ (U (x i)).val, ⟨hv, ?_, ?_⟩, ?_⟩
  · intro i
    rw [slice_collect]
    exact (U (x i)).property
  · intro i j
    rw [slice_collect, slice_collect]
    exact (U.inner_map_map (x i) (x j)).symm
  rw [split_inner e]
  simp only [slice_collect]
  exact hu

private theorem normalize {v x : ℙ} (hx : x ≠ 0) (he : ⟪v, x⟫_ℂ = ⟪x, x⟫_ℂ) :
    ‖⟪v, (‖x‖ : ℂ)⁻¹ • x⟫_ℂ‖ = ‖x‖ := by
  rw [inner_smul_right, he, inner_self_eq_norm_sq_to_K, norm_mul]
  change ‖(‖x‖ : ℂ)⁻¹‖ * ‖(‖x‖ : ℂ) ^ 2‖ = _
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- Maximal overlap with the band tensored with the environment.
Works also for a single target state. Orthogonality to the maximizing
vector within that subspace implies orthogonality to the input. -/
theorem maximizer (hp : 0 < mass e W v) :
    ∃ u, (∀ r, slice e u r ∈ W) ∧ ‖u‖ = 1 ∧ ‖⟪v, u⟫_ℂ‖ ^ 2 = mass e W v ∧
      ∀ w, (∀ r, slice e w r ∈ W) → ⟪u, w⟫_ℂ = 0 → ⟪v, w⟫_ℂ = 0 := by
  let x := collect e (fun r ↦ W.starProjection (slice e v r))
  have hm : ‖x‖ ^ 2 = mass e W v := collect_sq _ _
  have hx : x ≠ 0 := by
    rw [← hm] at hp
    exact fun h ↦ by simp [h] at hp
  have hi (y : ℙ) (hy : ∀ r, slice e y r ∈ W) : ⟪v, y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [split_inner e, split_inner e x]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [show slice e x r = _ from slice_collect _ _, ← sub_eq_zero, ← inner_sub_left]
    exact W.starProjection_inner_eq_zero _ _ (hy r)
  have hmem (r) : slice e x r ∈ W := by
    unfold x
    rw [slice_collect]
    exact W.starProjection_apply_mem _
  let u := (‖x‖ : ℂ)⁻¹ • x
  have hn : ‖u‖ = 1 := by simp [u, norm_smul, hx]
  refine ⟨u, fun r ↦ W.smul_mem _ (hmem r), hn,
    (congrArg (· ^ 2) (normalize hx (hi _ hmem))).trans hm, ?_⟩
  intro w hw ho
  rw [hi w hw]
  rw [show u = (‖x‖ : ℂ)⁻¹ • x from rfl, inner_smul_left, mul_eq_zero] at ho
  exact ho.resolve_left (by simp [hx])

/-- **Purification witnesses at the actual code weight**, even if
the physical marginal is mixed and has large rank. -/
theorem witnesses (hd : 1 < Module.finrank ℂ W) (hp : 0 < mass e W v) :
    ∃ u w, Partners e W u w ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖⟪v, u⟫_ℂ‖ ^ 2 = mass e W v ∧ ⟪v, w⟫_ℂ = 0 := by
  obtain ⟨u, hu, hn, hm, hv⟩ := maximizer hp
  obtain ⟨w, hw, ho⟩ := partner hd hu
  exact ⟨u, w, hw, hn, hw.norm_eq.symm.trans hn, hm, hv _ hw.right ho⟩

end ManyBody.Visibility.Dilation

end
