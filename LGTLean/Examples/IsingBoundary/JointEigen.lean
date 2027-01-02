/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointLimits

/-!
# Simultaneous eigenvectors in the two parity sectors

Both eigenvectors are limits of columns of a single boundary law.
The ordinary column will provide the long-distance ratios in the
odd column as well.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype E]
  {a : E → ℝ} {b : J → ℝ}

local notation "𝕁" => J → ZMod 2

theorem exists_joint_eigenvectors (src dst : E → J) (ha : ∀ i, 0 ≤ a i) (hb : ∀ x, 0 ≤ b x) :
    ∃ h g : 𝕁 → ℝ, IsJoint h g ∧ ∃ r t : ℝ,
      momentAction src dst a b h = r • h ∧ momentAction src dst a b g = t • g := by
  let G : E ⊕ J → Module.End ℝ (𝕁 → ℝ) :=
    Sum.elim (fun i ↦ shiftStep (pairCharge (src i) (dst i))) signStep
  let w := Sum.elim a b
  let S := {z : (𝕁 → ℝ) × (𝕁 → ℝ) | Joint z.1 z.2}
  have hw (i) : 0 ≤ w i := by
    rcases i with i | x
    · exact ha i
    exact hb x
  have he (x) : momentAction src dst a b x = ∑ i, w i • G i x := by
    rw [Fintype.sum_sum_type]
    simp only [momentAction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hg (i z) (hz : z ∈ S) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      ∃ v ∈ S, ∃ c d : ℝ, z.1 + s • G i z.1 = c • v.1 ∧ z.2 + s • G i z.2 = d • v.2 := by
    rcases i with i | x
    · obtain ⟨h, g, hj, hc⟩ := Joint.shift hz (src i) (dst i) hs hs'
      exact ⟨(h, g), hj, hc⟩
    obtain ⟨h, g, hj, hc⟩ := Joint.sign hz x hs hs'
    exact ⟨(h, g), hj, hc⟩
  obtain ⟨z, hz, hc⟩ := exists_joint_stationary S (isCompact_joint J) Joint.nonempty
    (fun z hz ↦ IsJoint.ne hz) (momentAction src dst a b)
    (momentAction_symm _ _ _ _) G w hw he hg
  exact ⟨z.1, z.2, hz, hc⟩

end LGT.Ising.Boundary
