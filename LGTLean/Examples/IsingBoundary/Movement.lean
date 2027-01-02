/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Alternating
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Updating after each matching edge

We use one matching edge at a time. At the start of a step the two sets differ
by xp. In the first copy we toggle xy, then interchange the roles.
The old first set, the unchanged set and the new first set are pairwise
at most one pair move apart. Consequently a move determines two of the
three terminals.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V : Type*} [DecidableEq V]
local notation "𝕊" => V → ZMod 2

def live (P : Finset V) (a : 𝕊) := P.filter fun x ↦ a x ≠ 0

omit [DecidableEq V] in
@[simp] theorem mem_live {P : Finset V} {a : 𝕊} {x : V} :
    x ∈ live P a ↔ x ∈ P ∧ a x ≠ 0 := mem_filter

omit [DecidableEq V] in
theorem live_le (P : Finset V) (a : 𝕊) : #(live P a) ≤ #P :=
  card_le_card (filter_subset _ _)

theorem live_removed {P : Finset V} {a : 𝕊} {x y : V}
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hne : x ≠ y) :
    live P (a + pairCharge x y) ⊆ (live P a).erase x := by
  intro z hz
  obtain ⟨hz,hv⟩ := mem_live.mp hz
  have h₀ : (1 : ZMod 2) + 1 = 0 := by decide
  have hzx : z ≠ x := by
    rintro rfl
    apply hv
    rw [Pi.add_apply,pair_left hne,(Hypercube.zmod_two_eq_zero_or_one _).resolve_left hx,h₀]
  have hzy : z ≠ y := by
    rintro rfl
    apply hv
    rw [Pi.add_apply,pair_comm,pair_left hne.symm,(Hypercube.zmod_two_eq_zero_or_one _).resolve_left
      hy,h₀]
  exact mem_erase.mpr ⟨hzx,mem_live.mpr ⟨hz,by
    rwa [Pi.add_apply,pair_other hzx hzy,add_zero] at hv⟩⟩

/-- Select the member of the pair with the larger spin moment. -/
def better (h : 𝕊 → ℝ) (u v : 𝕊) : 𝕊 := if h u < h v then v else u

omit [DecidableEq V] in
@[simp] theorem better_self (h : 𝕊 → ℝ) (u : 𝕊) : better h u u = u := by simp [better]

variable {X : Type*} [PseudoMetricSpace X]

def cost (f : 𝕊 → X) (u v : 𝕊) : ℝ := dist (f u) (f v) ^ 2

omit [DecidableEq V] in
theorem cost_nonneg (f : 𝕊 → X) (u v : 𝕊) : 0 ≤ cost f u v := sq_nonneg _

omit [DecidableEq V] in
@[simp] theorem cost_self (f : 𝕊 → X) (u : 𝕊) : cost f u u = 0 := by simp [cost]

omit [DecidableEq V] in
theorem cost_step (f : 𝕊 → X) (u v w : 𝕊) {n : ℝ} (hn : 0 ≤ n) :
    n * cost f u w ≤ (n + 1) * (n * cost f u v + cost f v w) := by
  unfold cost
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle (f u) (f v) (f w)) 2
  linarith only [mul_le_mul_of_nonneg_left h hn,
    sq_nonneg (n * dist (f u) (f v) - dist (f v) (f w))]

end LGT.Ising.Boundary
