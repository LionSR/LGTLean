/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Weak limits of bounded families of operators

A bounded family of operators on a Hilbert space has a weak limit along every ultrafilter
(`ManyBody.exists_weakLimit`): for a family `S_n` with `‖S_n‖ ≤ C` and an ultrafilter `𝒰` of the
index set there is `S` with `‖S‖ ≤ C` and `⟨S_n x, y⟩ → ⟨S x, y⟩` for all vectors. This is the
compactness of the ball in the weak operator topology, in the form in which it is used to pass to
the limit in a linear equation.

The file states no gauge theory and belongs in QICLean.

Source: M. Reed and B. Simon, *Methods of Modern Mathematical Physics I*, Theorem VI.1 and section
IV.5 (the Banach–Alaoglu theorem).
-/

open Filter Topology
open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Weak limits of bounded families of operators** along an ultrafilter. -/
theorem exists_weakLimit {ν : Type*} (𝒰 : Ultrafilter ν) {S : ν → E →L[ℂ] E} {C : ℝ}
    (hS : ∀ n, ‖S n‖ ≤ C) :
    ∃ S₀ : E →L[ℂ] E, ‖S₀‖ ≤ C ∧
      ∀ x y, Tendsto (fun n ↦ ⟪S n x, y⟫_ℂ) 𝒰 (𝓝 ⟪S₀ x, y⟫_ℂ) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS (𝒰.neBot.nonempty_of_mem univ_mem).some)
  have hb : ∀ n x y, ‖⟪S n x, y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖ := fun n x y ↦
    (norm_inner_le_norm _ _).trans (by
      gcongr
      exact ((S n).le_opNorm x).trans (by gcongr; exact hS n))
  have h1 : ∀ x y, ∃ z : ℂ, Tendsto (fun n ↦ ⟪S n x, y⟫_ℂ) 𝒰 (𝓝 z) := fun x y ↦ by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖x‖ * ‖y‖)).ultrafilter_le_nhds
      (𝒰.map fun n ↦ ⟪S n x, y⟫_ℂ) (by
        rw [le_principal_iff]
        exact Ultrafilter.mem_map.mpr (Filter.univ_mem' fun n ↦
          mem_closedBall_zero_iff.mpr (hb n x y)))
    exact ⟨z, hz⟩
  choose F hF using h1
  have hFn : ∀ x y, ‖F x y‖ ≤ C * ‖x‖ * ‖y‖ := fun x y ↦
    le_of_tendsto (hF x y).norm (Eventually.of_forall fun n ↦ hb n x y)
  set B : E →L⋆[ℂ] E →L[ℂ] ℂ := LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := F x
          map_add' := fun y y' ↦ tendsto_nhds_unique (hF _ _) (by
            simpa only [inner_add_right] using (hF x y).add (hF x y'))
          map_smul' := fun a y ↦ tendsto_nhds_unique (hF _ _) (by
            simpa only [inner_smul_right] using! (hF x y).const_mul a) }
      map_add' := fun x x' ↦ LinearMap.ext fun y ↦ tendsto_nhds_unique (hF _ _) (by
        simpa only [map_add, inner_add_left] using! (hF x y).add (hF x' y))
      map_smul' := fun a x ↦ LinearMap.ext fun y ↦ tendsto_nhds_unique (hF _ _) (by
        simpa only [map_smul, inner_smul_left] using! (hF x y).const_mul _) } C hFn with hB
  have h2 : ∀ x y, ⟪InnerProductSpace.continuousLinearMapOfBilin B x, y⟫_ℂ = F x y := fun x y ↦
    InnerProductSpace.continuousLinearMapOfBilin_apply B x y
  refine ⟨InnerProductSpace.continuousLinearMapOfBilin B,
    ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_, fun x y ↦ by rw [h2]; exact hF x y⟩
  set u := InnerProductSpace.continuousLinearMapOfBilin B x
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu, norm_zero]
    positivity
  · have h3 := hFn x u
    rw [← h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.mpr hu)

end ManyBody
