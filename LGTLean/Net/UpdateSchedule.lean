/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReversibleUpdate

/-!
# Compiling in-place reversible updates

The clock determines sequential order, the slot determines simultaneous blocks.
An update may read a site scheduled in the same or a later layer. If two updates
in one layer share an input, they belong to the same block. A separate triangular
order certifies reversibility, allowing a whole chain to become a single block gate.

This belongs with the unitary circuit model in QICLean once its block gate
interface settles.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : QuantumCircuit.Geometry V}
  {F : Config X → Config X} {R S T : Finset V} {D : V → Finset V}
  [∀ v, Nonempty (X v)] {P : Finset V → Prop} {rank time slot : V → ℕ} {d : ℕ} {n : ℕ → ℕ}

/-- Writes with clock `t` in block `j`. -/
def tile (time slot : V → ℕ) (t j : ℕ) := univ.filter fun v ↦ time v = t ∧ slot v = j

omit [DecidableEq V] in
@[simp]
theorem mem_tile {t j : ℕ} {v : V} : v ∈ tile time slot t j ↔ time v = t ∧ slot v = j := by
  simp [tile]

/-- The first `d` layers, with at most `n t` gates in layer `t`.
Sites with clock `d` or larger are never changed. -/
structure Schedule (F : Config X → Config X) (D : V → Finset V) (time slot : V → ℕ)
    (d : ℕ) (n : ℕ → ℕ) (P : Finset V → Prop) : Prop where
  reads : Reads F D
  idle : ∀ v, d ≤ time v → ∀ x, F x v = x v
  bound : ∀ v, time v < d → slot v < n (time v)
  later : ∀ v, time v < d → ∀ u ∈ D v, time v ≤ time u
  merge : ∀ u v, time u < d → time u = time v →
    ∀ z ∈ D u, z ∈ D v → slot u = slot v
  allowed : ∀ t < d, ∀ j < n t, P ((tile time slot t j).biUnion D)

namespace Schedule

private theorem row (h : Schedule F D time slot d n P) (hF : Triangular F rank)
    (hΓ : HasBlocks Γ P) {t : ℕ} (ht : t < d) {m : ℕ} (hm : m ≤ n t) :
    let A := univ.filter fun v ↦ time v = t ∧ slot v < m
    ∃ c : UnitaryCircuit Γ X, c.IsIn (A.biUnion D) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ m ∧
      Implements c.op (write F A) := by
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, and_false, filter_false]
    refine ⟨UnitaryCircuit.id Γ X, isIn_id _, by simp, by simp, ?_⟩
    rw [op_id, show write F ∅ = id from funext fun x ↦ funext fun v ↦ by simp [write]]
    exact implements_one
  | succ m ih =>
    let A := univ.filter fun v ↦ time v = t ∧ slot v < m
    let B := tile time slot t m
    have he : (univ.filter fun v ↦ time v = t ∧ slot v < m + 1) = A ∪ B := by
      ext v
      simp only [A, B, mem_filter, mem_tile, mem_univ, true_and, mem_union]
      omega
    have hd : Disjoint (A.biUnion D) (B.biUnion D) := by
      refine disjoint_left.2 fun z hz hz' ↦ ?_
      obtain ⟨u, hu, hzu⟩ := mem_biUnion.1 hz
      obtain ⟨v, hv, hzv⟩ := mem_biUnion.1 hz'
      obtain ⟨htu, hsu⟩ := (mem_filter.1 hu).2
      obtain ⟨htv, hsv⟩ := mem_tile.1 hv
      have := h.merge u v (htu.trans_lt ht) (htu.trans htv.symm) z hzu hzv
      omega
    obtain ⟨a, ha, da, ga, ea⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨b, hb, db, gb, eb⟩ := h.reads.gate hF hΓ (h.allowed t ht m hm)
    have hdep (v) (hv : v ∈ B) : Disjoint (D v) A := by
      exact disjoint_left.2 fun u hu hu' ↦ disjoint_left.1 hd
        (mem_biUnion.2 ⟨u, hu', h.reads.self u⟩) (mem_biUnion.2 ⟨v, hv, hu⟩)
    dsimp only
    rw [he, union_biUnion, union_comm (A.biUnion D)]
    refine ⟨b.par a hb ha hd.symm, isIn_par hd.symm hb ha,
      (depth_par_le hd.symm hb ha).trans (max_le db da), ?_, ?_⟩
    · rw [gateCount_par hd.symm hb ha hΓ.nonempty, add_comm]
      exact Nat.add_le_add ga gb
    · rw [op_par hd.symm hb ha hΓ.nonempty, h.reads.write_union hdep]
      exact eb.mul ea

private theorem upTo (h : Schedule F D time slot d n P) (hF : Triangular F rank)
    (hΓ : HasBlocks Γ P) {t : ℕ} (ht : t ≤ d) :
    ∃ c : UnitaryCircuit Γ X, c.depth ≤ t ∧ c.gateCount ≤ ∑ i ∈ range t, n i ∧
      Implements c.op (write F (univ.filter fun v ↦ time v < t)) := by
  induction t with
  | zero =>
    refine ⟨UnitaryCircuit.id Γ X, by simp, by simp, ?_⟩
    simp only [Nat.not_lt_zero, filter_false, op_id,
      show write F ∅ = id from funext fun x ↦ funext fun v ↦ by simp [write]]
    exact implements_one
  | succ t ih =>
    let S := univ.filter fun v ↦ time v < t
    let T := univ.filter fun v ↦ time v = t ∧ slot v < n t
    have he : (univ.filter fun v ↦ time v < t + 1) = S ∪ T := by
      ext v
      simp only [S, T, mem_union, mem_filter, mem_univ, true_and]
      have hv : time v = t → slot v < n t := fun hv ↦ hv ▸ h.bound v (hv.trans_lt ht)
      omega
    have hdep (v) (hv : v ∈ T) : Disjoint (D v) S := by
      have hv' := (mem_filter.1 hv).2.1
      refine disjoint_left.2 fun u hu hu' ↦ ?_
      have := h.later v (hv'.trans_lt ht) u hu
      have := (mem_filter.1 hu').2
      omega
    obtain ⟨a, da, ga, ea⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨b, -, db, gb, eb⟩ := h.row hF hΓ (t := t) ht le_rfl
    refine ⟨a.comp b, ?_, ?_, ?_⟩
    · rw [depth_comp]
      exact Nat.add_le_add da db
    · rw [gateCount_comp, sum_range_succ]
      exact Nat.add_le_add ga gb
    · rw [op_comp, he, h.reads.write_union hdep]
      exact eb.mul ea

/-- **Simulation with no workspace.** Depth is at most the number of clock values
and gate count at most the sum of the numbers of slots. Both bounds refer to the
same circuit, which realizes the exact permutation on all basis labels. -/
theorem compile (h : Schedule F D time slot d n P) (hF : Triangular F rank)
    (hΓ : HasBlocks Γ P) :
    ∃ c : UnitaryCircuit Γ X, c.depth ≤ d ∧ c.gateCount ≤ ∑ t ∈ range d, n t ∧
      Implements c.op F := by
  obtain ⟨c, hd, hg, hc⟩ := h.upTo hF hΓ le_rfl
  have he : write F (univ.filter fun v ↦ time v < d) = F := by
    funext x v
    by_cases hv : time v < d
    · simp [write, hv]
    · simp [write, hv, h.idle v (le_of_not_gt hv) x]
  exact ⟨c, hd, hg, he ▸ hc⟩

end Schedule

end ManyBody.Reversible

end
