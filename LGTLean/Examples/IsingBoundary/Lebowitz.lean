/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Switching

/-!
# Lebowitz' inequality for loop sums

On a finite graph with edge weights `t_e ≥ 0` let `loopSum u = ∑_F ∏_{e ∈ F} t_e`, the sum being
over the edge sets `F` whose set of vertices of odd degree (`bdry F`) is `u`. Sets of vertices are
written as functions `V → ZMod 2`, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}`. For the
zero-field Ising model with weight `∏_e (1 + t_e σ_{src e} σ_{dst e})`, `loopSum u / loopSum 0` is
the expectation of the product of the spins in `u`. With this normalization the result is the
inequality `⟨σ_x σ_y σ_z σ_w⟩ ≤ ⟨σ_x σ_y⟩ ⟨σ_z σ_w⟩ + ⟨σ_x σ_z⟩ ⟨σ_y σ_w⟩ + ⟨σ_x σ_w⟩ ⟨σ_y σ_z⟩`.

In a pair of edge sets whose symmetric difference has the boundary `{x, y, z, w}`, the vertex `x` is
joined in this difference to one of the other three. Switching the two sets along this connection
gives one of the three products. The vertices need not be distinct.

## Main results

* `LGT.Ising.Boundary.loop_four`: the inequality for loop sums.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {t : E → ℝ} {D : Finset E}

local notation "𝕊" => V → ZMod 2

omit [Fintype E] [DecidableEq E] [Fintype V] in
private theorem choose_pair [Finite V] (x y z w : V) (hd : bdry src dst D =
    pairCharge x y + pairCharge z w) :
    CanSwitch src dst D (pairCharge x y) ∨ CanSwitch src dst D (pairCharge x z) ∨
      CanSwitch src dst D (pairCharge x w) := by
  by_cases hy : x = y
  · subst y
    exact .inl (canSwitch_refl _)
  by_cases hz : x = z
  · subst z
    exact .inr (.inl (canSwitch_refl _))
  by_cases hw : x = w
  · subst w
    exact .inr (.inr (canSwitch_refl _))
  have hx : bdry src dst D x ≠ 0 := by
    rw [hd, Pi.add_apply, pair_left hy, pair_other hz hw, add_zero]
    exact one_ne_zero
  obtain ⟨p, hp, hp', he⟩ := (canSwitch_bdry (D := D) (src := src) (dst := dst)).partner hx
  by_cases h : p = y
  · exact .inl (h ▸ he)
  by_cases h' : p = z
  · exact .inr (.inl (h' ▸ he))
  by_cases h'' : p = w
  · exact .inr (.inr (h'' ▸ he))
  rw [hd, Pi.add_apply, pair_other hp.symm h, pair_other h' h'', zero_add] at hp'
  contradiction

omit [DecidableEq E] in
/-- **Lebowitz' inequality.** For edge weights `t ≥ 0` and arbitrary vertices `x, y, z, w`,
`loopSum 0 * loopSum {x, y, z, w}` is at most the sum of the products of the loop sums for the three
ways to divide the four vertices into two pairs. If vertices coincide, the sets are sums modulo two.
-/
theorem loop_four (ht : ∀ i, 0 ≤ t i) (x y z w : V) :
    loopSum src dst t 0 * loopSum src dst t (pairCharge x y + pairCharge z w) ≤
      loopSum src dst t (pairCharge x y) * loopSum src dst t (pairCharge z w) +
      loopSum src dst t (pairCharge x z) * loopSum src dst t (pairCharge y w) +
      loopSum src dst t (pairCharge x w) * loopSum src dst t (pairCharge y z) := by
  classical
  let a := pairCharge x y + pairCharge z w
  have he (p : 𝕊) := sum_pairWeight (src := src) (dst := dst) (t := t) p a
  have h₁ : pairCharge x y + a = pairCharge z w := by unfold a; rw [← add_assoc, twice, zero_add]
  have h₂ : pairCharge x z + a = pairCharge y w := by
    unfold a
    rw [add_left_comm, pair_add, pair_comm x y, pair_add]
  have h₃ : pairCharge x w + a = pairCharge y z := by
    unfold a
    rw [add_left_comm, pair_comm z w, pair_add, pair_comm x y, pair_add]
  have h₀ := he 0
  rw [zero_add] at h₀
  have hy := he (pairCharge x y)
  have hz := he (pairCharge x z)
  have hw := he (pairCharge x w)
  rw [h₁] at hy
  rw [h₂] at hz
  rw [h₃] at hw
  rw [← h₀, ← hy, ← hz, ← hw, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun D hd ↦ ?_
  have hi {p} (hp : CanSwitch src dst D p) :
      pairWeight src dst t D p = pairWeight src dst t D 0 := by
    simpa only [zero_add] using hp.invariant (t := t) 0
  have hn (p) := pairWeight_nonneg (src := src) (dst := dst) ht D p
  rcases choose_pair x y z w (mem_filter.mp hd).2 with hc | hc | hc <;>
    linarith only [hi hc, hn (pairCharge x y), hn (pairCharge x z), hn (pairCharge x w)]

end LGT.Ising.Boundary
