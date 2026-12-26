/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Nearly invariant vectors are close to invariant vectors

Let a group, with or without a topology, act by isometries `U g` on a Hilbert space. If
`‖U g x - x‖ ≤ δ` for all `g`, then there is a vector `z` with `U g z = z` for all `g` and
`‖z - x‖ ≤ δ` (`ManyBody.exists_invariant_of_near`).

*Proof.* `z` is the vector of the smallest norm in the closed convex hull of the vectors `U g x`.
As in `LGTLean/Net/GroupProjection.lean`, no average over the group is needed.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A nearly invariant vector is close to an invariant vector.** -/
theorem exists_invariant_of_near [CompleteSpace E] {G : Type*} [Group G] {U : G → E →L[ℂ] E}
    (hU : ∀ g x, ‖U g x‖ = ‖x‖) (hmul : ∀ g h x, U (g * h) x = U g (U h x)) {x : E} {δ : ℝ}
    (hx : ∀ g, ‖U g x - x‖ ≤ δ) : ∃ z, (∀ g, U g z = z) ∧ ‖z - x‖ ≤ δ := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  set K := closure (convexHull ℝ (Set.range fun g ↦ U g x)) with hK
  have hKc : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hne : K.Nonempty := ⟨U 1 x, subset_closure (subset_convexHull ℝ _ ⟨1, rfl⟩)⟩
  have hball : K ⊆ Metric.closedBall x δ := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall x δ)) Metric.isClosed_closedBall
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx g
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete
    hKc 0
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hKc hz).1 hmin
  refine ⟨z, fun g ↦ ?_, by simpa [dist_eq_norm] using hball hz⟩
  have hinv : ∀ w ∈ K, U g w ∈ K := by
    have h2 : Set.MapsTo (U g) (convexHull ℝ (Set.range fun g ↦ U g x))
        (convexHull ℝ (Set.range fun g ↦ U g x)) := fun w hw ↦ by
      have h3 := ((U g).toLinearMap.restrictScalars ℝ).image_convexHull (Set.range fun g ↦ U g x)
      have h4 : U g w ∈ convexHull ℝ
          ((U g).toLinearMap.restrictScalars ℝ '' Set.range fun g ↦ U g x) := by
        rw [← h3]
        exact ⟨w, hw, rfl⟩
      refine convexHull_mono ?_ h4
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, hmul g h x⟩
    exact fun w hw ↦ h2.closure (U g).continuous hw
  have h5 := h1 _ (hinv z hz)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h5
  have h6 := norm_sub_sq_real (U g z) z
  rw [hU, real_inner_comm] at h6
  have h7 : ‖U g z - z‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h7 (sq_nonneg _))))

end ManyBody

end
