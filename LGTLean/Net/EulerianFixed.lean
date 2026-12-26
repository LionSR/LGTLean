/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EulerianRank

/-!
# Independence of the valence bond states that contain a fixed singlet

On a 4-edge-connected 4-regular multigraph the states of the Eulerian orientations are linearly
dependent. They become independent when one of the singlets is fixed: the states of the orientations
in which two given edge ends at one vertex are the incoming ones are linearly independent
(`ManyBody.EulerianState.linearIndependent_ket_of_fixed`).

For the checkerboard lattice on a torus this means that the coverings that contain one given singlet
are independent (`ManyBody.EulerianState.linearIndependent_ket_torus_of_fixed`). In
arXiv:2607.15813v1 this is shown for a fixed covering of a patch of plaquettes, "as low as 4"
(`combined_RVB.tex`, line 417), by an argument that uses three statements checked by computer (the
"Numerical Results", the first two in lines 662–676). None of them is needed here.

## Proof

A relation is `ε S f(S)` with an affine function `f`, by `ManyBody.EulerianState.isExact`. Let `f`
vanish outside of a set `P` of orientations that does not contain an orientation together with its
reversal. If `T` and its reversal are both outside of `P`, the constant of `f` is zero, since
`f(T)` and `f` of the reversal add up to twice the constant. So `f` is odd under reversal, and it
vanishes on `P` as well.

A single fixed arrow is not enough: `1 + s_e(S)` is a relation between the states with a fixed
direction of the edge `e`.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.linearIndependent_ket_of_fixed`.
* `ManyBody.EulerianState.linearIndependent_ket_torus_of_fixed`.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {ends : E → Bool → V}

/-- **Independence on a set of orientations** that contains no orientation together with its
reversal, if some orientation and its reversal are both outside of the set. -/
theorem linearIndependent_ket_of_forall_not [LinearOrder E] [Nonempty V] (h4 : IsFourRegular ends)
    (hc : IsFourEdgeConnected ends) (P : (E → Bool) → Prop)
    (hP : ∀ S, P S → ¬ P fun e ↦ !S e)
    (hT : ∃ T, IsBalanced ends T ∧ ¬ P T ∧ ¬ P fun e ↦ !T e) :
    LinearIndependent ℂ fun S : {S // IsBalanced ends S ∧ P S} ↦ ket ends S.val := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hcr
  obtain ⟨ε, hε⟩ := exists_isGauge ends
  have hrel : IsRelation ends fun S ↦ if hS : IsBalanced ends S ∧ P S then c ⟨S, hS⟩ else 0 := by
    unfold IsRelation
    rw [← hcr, ← sum_subset (s₁ := univ.filter fun S ↦ IsBalanced ends S ∧ P S)
      (fun S hS ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩) fun S hS hS' ↦ by
        have h : ¬ (IsBalanced ends S ∧ P S) := fun h ↦ hS' (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp only [h, dite_false, zero_smul],
      sum_subtype (p := fun S ↦ IsBalanced ends S ∧ P S) _ (by simp)]
    exact sum_congr rfl fun S _ ↦ by simp [S.2.1, S.2.2]
  obtain ⟨α, β, h1⟩ := isExact _ V E ends rfl h4 hc ε hε _ hrel
  have h0 (S : E → Bool) (hS : IsBalanced ends S) (hp : ¬ P S) : affine α β S = 0 := by
    have h2 := h1 S hS
    rw [dite_eq_right fun h ↦ hp h.2] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (by rcases hε.1 S with h | h <;> simp [h])
  obtain ⟨T, bT, h2, h3⟩ := hT
  have e1 := h0 T bT h2
  have e2 := h0 _ (bT.not h4) h3
  rw [affine_not] at e2
  rw [affine] at e1
  have hα : α = 0 := by linear_combination (e1 + e2) / 2
  rintro ⟨S, hS, hp⟩
  have e3 := h0 _ (hS.not h4) (hP S hp)
  have e4 := h1 S hS
  rw [affine_not] at e3
  rw [dite_eq_left ⟨hS, hp⟩, affine] at e4
  rw [e4, hα]
  linear_combination ε S * (hα - e3)

/-- **The states that contain a given singlet are linearly independent**: `d` and `d'` are two edge
ends at one vertex, and the orientations are those for which both point to it. -/
theorem linearIndependent_ket_of_fixed [LinearOrder E] (h4 : IsFourRegular ends)
    (hc : IsFourEdgeConnected ends) {d d' : E × Bool} (hd : d ≠ d')
    (hat : at' ends d = at' ends d') :
    LinearIndependent ℂ fun S : {S // IsBalanced ends S ∧ S d.1 = d.2 ∧ S d'.1 = d'.2} ↦
      ket ends S.val := by
  have : Nonempty V := ⟨at' ends d⟩
  have key (S : E → Bool) (d : E × Bool) : (!S d.1) = d.2 ↔ ¬ S d.1 = d.2 := by
    cases S d.1 <;> cases d.2 <;> simp
  refine linearIndependent_ket_of_forall_not h4 hc (fun S ↦ S d.1 = d.2 ∧ S d'.1 = d'.2)
    (fun S hS h ↦ (key S d).mp h.1 hS.1) ?_
  obtain ⟨T, bT, h1⟩ := exists_isBalanced_ne h4 hd hat
  refine ⟨T, bT, fun h ↦ h1.mp h.1 h.2, fun h ↦ ?_⟩
  exact (key T d).mp h.1 (h1.mpr ((key T d').mp h.2))

/-- **The checkerboard lattice.** On an `a × b` torus with `a, b ≥ 2` the coverings with one singlet
on every crossed plaquette that contain a given singlet are linearly independent. -/
theorem linearIndependent_ket_torus_of_fixed (a b : ℕ) [NeZero a] [NeZero b] (ha : 2 ≤ a)
    (hb : 2 ≤ b) [LinearOrder ((ZMod a × ZMod b) × Bool)]
    {d d' : ((ZMod a × ZMod b) × Bool) × Bool} (hd : d ≠ d')
    (hat : at' (torusEnds a b) d = at' (torusEnds a b) d') :
    LinearIndependent ℂ fun S : {S // IsBalanced (torusEnds a b) S ∧ S d.1 = d.2 ∧
      S d'.1 = d'.2} ↦ ket (torusEnds a b) S.val :=
  linearIndependent_ket_of_fixed (isFourRegular_torus a b) (isFourEdgeConnected_torus a b ha hb) hd
    hat

end ManyBody.EulerianState
