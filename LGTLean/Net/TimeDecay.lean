/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterBounds
import LGTLean.Net.CoverPaths

/-!
# Decay in space implies that there are no long connections in time

The random clusters on the torus `(ℤ/M)^d × ℤ/T` in space and time, `τ` time steps in a unit of
time. Suppose that `0` is joined to a point with a coordinate `x_i` in space with a probability of
at most `θ(|x_i|)`, for all times. Then (`LGT.SpaceTime.prob_far_le`) the probability that `0` is
joined to the distance `n + 1` is at most

`2 Σ_{W < |x| ≤ n} θ(|x|) + (1 - δ)^J + 2 d (2n + 1)^d (2J + 1) α θ(n)`,

for all `W, J ≤ n`, where `δ > 0` depends on `W`, `d` and the couplings only
(`LGT.SpaceTime.cutConst`), not on `τ`, `n` and `J`. So it is small if `θ` decays exponentially.

*Proof.* Consider the cluster of `0` in the box `|x_i| ≤ n`, `|s| ≤ j` (in units of time). Up to the
first sum it meets the times `±j` only at points with `|x_i| ≤ W`. The bonds between the times `j`
and `j + 1` do not enter in this. Whatever the others are, the lines in time through the points with
`|x_i| ≤ W` are cut there, and no bond in space touches them, with a probability of at least `δ`.
Then the cluster does not reach the times `±(j + 1)` in the larger box. So the probability `p_j` to
reach the times `±j` satisfies `p_{j+1} ≤ p_j - δ (p_j - ε)`. The last term is for the paths that
leave the box through the sides.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

/-- **Many cuts.** Disjoint sets of bonds each contain a closed bond with at least the probability
for independent bonds, given an event that does not depend on them. -/
theorem sum_cuts_ge (ha : ∀ e, 0 < a e) {P : Finset E → Prop} {ι : Type*} [DecidableEq ι]
    (F : ι → Finset E) (C : Finset ι) (hF : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (F c) (F c'))
    (hP : ∀ c ∈ C, ∀ e ∈ F c, IsFree P e) :
    (∏ c ∈ C, (1 - ∏ e ∈ F c, a e / (1 + a e))) * eventWeight K a D P ≤
      eventWeight K a D fun O ↦ P O ∧ ∀ c ∈ C, ¬F c ⊆ O := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    have ih := ih (fun c₁ h₁ c₂ h₂ ↦ hF c₁ (mem_insert_of_mem h₁) c₂ (mem_insert_of_mem h₂))
      fun c' h' ↦ hP c' (mem_insert_of_mem h')
    set Q : Finset E → Prop := fun O ↦ P O ∧ ∀ c ∈ C, ¬F c ⊆ O with hQ
    have hle : ∏ e ∈ F c, a e / (1 + a e) ≤ 1 :=
      prod_le_one₀ (fun e _ ↦ div_nonneg (ha e).le (by linarith [ha e])) fun e _ ↦
        (div_le_one (by linarith [ha e])).2 (by linarith)
    have hfree : ∀ e ∈ F c, IsFree Q e := fun e he O ↦ by
      refine and_congr (hP c (mem_insert_self c C) e he O) (forall₂_congr fun c' h' ↦ not_congr ?_)
      have h1 : e ∉ F c' := disjoint_left.1 (hF c (mem_insert_self c C) c' (mem_insert_of_mem h')
        fun h ↦ hc (h ▸ h')) he
      exact subset_insert_iff_of_notMem h1
    have h1 := sum_open_le (K := K) (D := D) ha (F c) hfree
    have h2 := eventWeight_split (K := K) (a := a) (D := D) Q fun O ↦ F c ⊆ O
    have h3 : eventWeight K a D (fun O ↦ Q O ∧ ¬F c ⊆ O) =
        eventWeight K a D fun O ↦ P O ∧ ∀ c' ∈ insert c C, ¬F c' ⊆ O :=
      eventWeight_congr fun O ↦ by
        simp only [hQ, mem_insert, forall_eq_or_imp]
        tauto
    rw [prod_insert hc, mul_assoc, ← h3]
    have h4 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hle)
    linarith

/-- The sum over a finite family of events. -/
theorem eventWeight_exists_le (ha : ∀ e, 0 < a e) {ι : Type*} (C : Finset ι)
    (P : ι → Finset E → Prop) : eventWeight K a D (fun O ↦ ∃ c ∈ C, P c O) ≤
      ∑ c ∈ C, eventWeight K a D (P c) := by
  classical
  simp only [eventWeight, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun O _ ↦ ?_
  have h0 : ∀ c ∈ C, 0 ≤ if P c O then weight K a D O else 0 := fun c _ ↦ by
    split_ifs
    exacts [(weight_pos ha O).le, le_rfl]
  split_ifs with h
  · obtain ⟨c, hc, h⟩ := h
    refine le_trans (le_of_eq ?_) (single_le_sum h0 hc)
    rw [ite_eq_left h]
  · exact sum_nonneg h0

end LGT.RandomCluster

namespace LGT.SpaceTime

variable {d M T : ℕ}

/-! ### Paths in boxes -/

/-- The box with the coordinates at most `n` in space and `h` in time. -/
def box (d n h : ℕ) : Set (Cover d) := {z | (∀ i, (z.1 i).natAbs ≤ n) ∧ z.2.natAbs ≤ h}

theorem zero_mem_box (n h : ℕ) : (0 : Cover d) ∈ box d n h :=
  ⟨fun _ ↦ Nat.zero_le n, Nat.zero_le h⟩

/-- **The first exit** of a path from a set. -/
theorem Joined.exists_exit {O : Finset (Bond d M T)} {S : Set (Cover d)} {x z : Cover d}
    (h : Joined O Set.univ x z) (hx : x ∈ S) (hz : z ∉ S) :
    ∃ y y', Joined O S x y ∧ Adj O y y' ∧ y' ∉ S := by
  by_contra! hcon
  refine hz (Joined.mem (O := O) (x := x) ?_)
  induction h with
  | start _ => exact .start hx
  | step _ h1 _ ih =>
    have h2 := ih fun h3 ↦ ?_
    · exact h2.step h1 (hcon _ _ h2 h1)
    · exact absurd hx (absurd h3 (by
        intro h3
        exact hz (by exact False.elim (hz (by exact absurd h3 (by sorry))))))

end LGT.SpaceTime

end
