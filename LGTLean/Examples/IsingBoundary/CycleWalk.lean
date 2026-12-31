/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EndpointWalk
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Comparing simultaneous switches to local charges

Partition the common source mask into minimal common switches. The
Hilbert four-point inequality makes this partition free of any length
factor. The averaging over first vertices of each minimal mask then
pays for the length of its alternating walk.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ} {f : (V → ZMod 2) → X}
  {D F : Finset E}

omit [Fintype V] in
private theorem live_complement {a c : 𝕊} (hc : live P c ⊆ live P a) :
    live P (a+c) = live P a \ live P c := by
  ext x
  by_cases hx : x ∈ P
  · by_cases hz : c x = 0
    · simp [hx,hz]
    have hn := (mem_live.mp (hc (mem_live.mpr ⟨hx,hz⟩))).2
    have he : a x + c x = 0 := by
      rw [(Hypercube.zmod_two_eq_zero_or_one _).resolve_left
        hn,(Hypercube.zmod_two_eq_zero_or_one _).resolve_left hz]
      decide
    simp [hx,hz,he]
  simp [hx]

private theorem compare_common (hs : IsSwitchable src dst P w)
    (hw : ∀ D u, 0 ≤ w D u) (a : 𝕊) (ha : Common src dst P D F a) :
    remaining w h f D F a a ≤
    2 * ((∑ x ∈ live P a, fromVertex P w h f D F x) +
         (∑ x ∈ live P a, fromVertex P w h f F D x)) := by
  by_cases hz : a = 0
  · simp [hz,remaining_self,live]
  by_cases hm : MinimalSwitch src dst P D F (live P a)
  · exact hm.average hw hs ha hz
  unfold MinimalSwitch at hm
  push Not at hm
  obtain ⟨c,hc,hsub,hlt,hne⟩ := hm
  have hh := live_complement hsub
  have h₁ := compare_common hs hw c hc
  have h₂ := compare_common hs hw (a+c) (ha.add hc)
  have he := hs.split (f := f) (h := h) hw (ha.add hc) hc
  rw [cancel_pair] at he
  rw [hh] at h₂
  rw [← sum_sdiff (f := fromVertex P w h f D F) hsub,
    ← sum_sdiff (f := fromVertex P w h f F D) hsub]
  linarith only [he,h₁,h₂]
termination_by #(live P a)
decreasing_by
  · exact hlt
  rw [hh,card_sdiff_of_subset hsub]
  have := live_positive hc.1 hne
  omega

/-- For fixed edge differences, compare the cost of the full terminal
jump to the sum over possible individual updates. There is no factor
depending on the number of terminals. -/
theorem IsSwitchable.compare_walk (hs : IsSwitchable src dst P w)
    (hw : ∀ D u, 0 ≤ w D u) {a : 𝕊} (ha : Supported P a)
    (hD : bdry src dst D = a) (hF : bdry src dst F = a) :
    (∑ u, w D u * w F u * cost f u (u + a)) ≤ 2 *
      ((∑ x ∈ P, fromVertex P w h f D F x) + ∑ x ∈ P, fromVertex P w h f F D x) := by
  have ht := compare_common (h := h) (f := f) (D := D) (F := F)
    hs hw a ⟨ha,⟨D,Subset.rfl,hD⟩,⟨F,Subset.rfl,hF⟩⟩
  rw [remaining_self] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) two_pos.le) <;>
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ fromVertex_nonneg hw _ _ _)

end LGT.Ising.Boundary
