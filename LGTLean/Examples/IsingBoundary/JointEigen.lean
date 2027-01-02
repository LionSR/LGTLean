/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointLimits

/-!
# Eigenvectors in the even and in the odd sector from one family of graphs

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero. `IsJoint h g` says that `(h, g)` is a
pointwise limit of such pairs.

Let `A = momentAction src dst a b` be minus the transverse-field Ising Hamiltonian on `J` in the
basis of spin products, without constants:
`(A h)(u) = ∑_i a_i h(u + δ_{src i} + δ_{dst i}) + (∑_x b_x (−1)^{u x}) h(u)`. For a nonempty set
`J` and nonnegative couplings and fields there is a pair with `IsJoint h g` such that `h` and `g`
are both eigenvectors of `A`, in general with different eigenvalues. So the ratio inequality
`g(u) h(v) ≤ g(u + v)` relates an eigenvector on odd functions to one on even functions.

## Main results

* `LGT.Ising.Boundary.exists_joint_eigenvectors`: the existence of such a pair.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype E]
  {a : E → ℝ} {b : J → ℝ}

local notation "𝕁" => J → ZMod 2

/-- For a nonempty finite set `J`, couplings `a_i ≥ 0` and transverse fields `b_x ≥ 0` there is a
limit `(h, g)` of pairs of an even and an odd column of finite ferromagnetic Ising graphs such that
`h` and `g` are eigenvectors of `momentAction src dst a b`. -/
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
