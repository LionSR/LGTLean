/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LightCone
import QICLean.Algebra.Combinatorics.OverlapGraph

/-!
# Balls in the graph of the terms of an interaction

Let the terms of an interaction be indexed by `ι`, the term `a` touching the finite set `A a` of
sites. Two terms are neighbours in the overlap graph (`SimpleGraph.overlapGraph`) if they touch a
common site. Let the sites lie in a graph `Γ` such that any two sites of one term are equal or
neighbours. Then the balls in the graph of the terms are at most as large as those in `Γ`, up to the
number `m` of terms at a site: if a ball of radius `r` of `Γ` has at most `(2 r + 1)^d` sites, as in
a lattice in `d` dimensions, a ball of radius `r` around a term has at most `3^d m (1 + r)^d` terms.

These numbers enter the bounds on the errors of product formulas for local observables
(`LGTLean.Net.ProductFormula.LightConeObservable`) through the volume of the light cone.

The statements mention no gauge theory and belong in QICLean, next to
`QICLean.Algebra.Combinatorics.OverlapGraph`.

## Main results

* `ManyBody.edist_le_of_walk_overlapGraph` — a walk of `n` steps between terms moves the sites by at
  most `n + 1` steps.
* `ManyBody.hasBallGrowth_overlapGraph` — the growth of the balls around a term.
* `ManyBody.coneVolume_one_le` — the volume of the light cone at the decay rate `1`.
-/

open Finset SimpleGraph

namespace ManyBody

variable {ι V W : Type*} [DecidableEq V] {A : ι → Finset V} {Γ : SimpleGraph W} {pos : V → W}
  (hA : ∀ a, ∀ x ∈ A a, ∀ y ∈ A a, pos x = pos y ∨ Γ.Adj (pos x) (pos y))
include hA

/-- **A walk between terms moves the sites little.** If any two sites of one term are equal or
neighbours, a walk of `n` steps from the term `a` to the term `b` in the overlap graph gives a
distance of at most `n + 1` between the sites of `a` and those of `b`. -/
theorem edist_le_of_walk_overlapGraph {a b : ι} (p : (overlapGraph A).Walk a b) {x y : V}
    (hx : x ∈ A a) (hy : y ∈ A b) : Γ.edist (pos x) (pos y) ≤ p.length + 1 := by
  have h1 : ∀ c, ∀ x ∈ A c, ∀ y ∈ A c, Γ.edist (pos x) (pos y) ≤ 1 := fun c x hx y hy ↦ by
    rcases hA c x hx y hy with h | h
    · rw [h, SimpleGraph.edist_self]
      exact zero_le_one
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr h).le
  induction p generalizing x with
  | nil => simpa using h1 _ x hx y hy
  | cons h q ih =>
    obtain ⟨-, z, hz⟩ := overlapGraph_adj.mp h
    rw [mem_inter] at hz
    refine (SimpleGraph.edist_triangle (v := pos z)).trans ?_
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm (_ + 1 : ℕ∞)]
    exact add_le_add (h1 _ x hx z hz.1) (ih hz.2 hy)

variable [Fintype ι] [Fintype W] (hpos : Function.Injective pos)
  (hne : ∀ a, (A a).Nonempty) {m : ℕ} (hm : ∀ x, #{a | x ∈ A a} ≤ m)
include hpos hne hm

/-- **The balls around a term**: with at most `m` terms at a site, a ball of radius `r` around a
term has at most `m` times as many terms as the ball of radius `r + 1` around one of its sites has
sites. -/
theorem card_graphBall_overlapGraph_le {a : ι} {x : V} (hx : x ∈ A a) (r : ℕ) :
    #(graphBall (overlapGraph A) a r) ≤ m * #(graphBall Γ (pos x) (r + 1)) := by
  classical
  have := Fintype.ofInjective pos hpos
  have h1 : graphBall (overlapGraph A) a r ⊆
      ({z | pos z ∈ graphBall Γ (pos x) (r + 1)} : Finset V).biUnion fun z ↦ {b | z ∈ A b} := by
    intro b hb
    rw [mem_graphBall] at hb
    have hb' : (overlapGraph A).edist a b ≠ ⊤ := fun h ↦ by
      rw [h] at hb
      exact absurd hb (by simp)
    obtain ⟨p, hp⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp hb').exists_walk_length_eq_edist
    obtain ⟨z, hz⟩ := hne b
    refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, mem_graphBall.mpr ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    refine (edist_le_of_walk_overlapGraph hA p hx hz).trans ?_
    rw [hp, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left hb 1
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ m
    fun z _ ↦ hm z).trans ?_))
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card_of_injOn pos (fun z hz ↦ (mem_filter.mp hz).2)
    hpos.injOn)

/-- **The growth of the balls in the graph of the terms.** If a ball of radius `r` in the graph of
the sites has at most `(2 r + 1)^d` sites and at most `m` terms touch a site, then at most
`3^d m (1 + r)^d` terms are within distance `r` of a given one. -/
theorem hasBallGrowth_overlapGraph {d : ℕ} (hball : ∀ x r, #(graphBall Γ x r) ≤ (2 * r + 1) ^ d)
    (S₀ : Finset ι) : HasBallGrowth (overlapGraph A) S₀ (3 ^ d * m) d := by
  refine hasBallGrowth_of_graphBall fun a _ r ↦ ?_
  obtain ⟨x, hx⟩ := hne a
  have h1 := (card_graphBall_overlapGraph_le hA hpos hne hm hx r).trans
    (Nat.mul_le_mul_left m ((hball (pos x) (r + 1)).trans
      (Nat.pow_le_pow_left (show 2 * (r + 1) + 1 ≤ 3 * (1 + r) by omega) d)))
  refine (Nat.cast_le.mpr h1).trans_eq ?_
  push_cast
  rw [mul_pow]
  ring

omit hA hpos hne hm

/-- **The volume of the light cone at the decay rate `1`**:
`C d! (2 + ρ)^d (1 - e^{-1})^{-(d + 1)} ≤ C d! (8/5)^{d + 1} (2 + ρ)^d`. -/
theorem coneVolume_one_le {C : ℝ} (hC : 0 ≤ C) (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coneVolume C 1 d ρ ≤ C * d.factorial * (8 / 5) ^ (d + 1) * (2 + ρ) ^ d := by
  have h1 : (5 / 8 : ℝ) ≤ 1 - Real.exp (-1) := by
    have h2 : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  rw [coneVolume, div_eq_mul_inv, mul_right_comm]
  have h3 : ((1 - Real.exp (-1)) ^ (d + 1))⁻¹ ≤ (8 / 5 : ℝ) ^ (d + 1) := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) ?_ _
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  gcongr

end ManyBody
