/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReversibleUpdate

/-!
# Circuits for reversible updates from a schedule

Let `V` be a finite set of sites with finite sets `X v` of labels, and let `F` be a map of the
configurations `(x v)_v` to themselves. Suppose that the new value `F x v` depends only on the
coordinates in a finite set `D v ∋ v` (`ManyBody.Reversible.Reads F D`), and that for a rank
function on the sites `x v` is determined by `F x v` and the coordinates of smaller rank
(`ManyBody.Reversible.Triangular F rank`). Then every partial update, which replaces only the
coordinates in a set of sites (`ManyBody.Reversible.write`), is a permutation of the configurations.

A schedule gives every site `v` a clock value `time v` and a number `slot v`. The sites with the
same clock value are updated in one layer of a circuit, and those with the same clock value and the
same slot by one gate. The conditions (`Schedule`) are that `F` changes no site with `time v ≥ d`,
that a site is updated before or together with the sites it reads, that two sites of one layer with
a common input belong to one gate, and that the set of inputs of every gate has a property `P` for
which a one-step gate exists (`ManyBody.SpectralFlow.Regional.HasBlocks`).

The main theorem says that the permutation matrix `|y⟩ ↦ |F y⟩` is then realized exactly, with no
additional sites, by a unitary circuit whose depth is at most the number `d` of clock values and
which has at most `∑_{t < d} n t` gates, where `n t` bounds the slots at the time `t`. The proof is
an induction over the clock: because the inputs of a site are updated no earlier than the site, the
composition of the partial updates of the layers is the partial update of their union.

## Main definitions

* `ManyBody.Reversible.tile`: the sites with a given clock value and a given slot.
* `ManyBody.Reversible.Schedule`: the conditions on a schedule.

## Main results

* `ManyBody.Reversible.Schedule.compile`: the circuit with depth `≤ d` and `≤ ∑_{t < d} n t` gates.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : QuantumCircuit.Geometry V}
  {F : Config X → Config X} {R S T : Finset V} {D : V → Finset V}
  [∀ v, Nonempty (X v)] {P : Finset V → Prop} {rank time slot : V → ℕ} {d : ℕ} {n : ℕ → ℕ}

/-- The set of the sites `v` with `time v = t` and `slot v = j`, which one gate updates together. -/
def tile (time slot : V → ℕ) (t j : ℕ) := univ.filter fun v ↦ time v = t ∧ slot v = j

omit [DecidableEq V] in
@[simp]
theorem mem_tile {t j : ℕ} {v : V} : v ∈ tile time slot t j ↔ time v = t ∧ slot v = j := by
  simp [tile]

/-- The conditions under which the update `F`, whose coordinate `v` reads the sites `D v`, is
carried out in `d` layers with at most `n t` gates in layer `t`. The site `v` is updated in the
layer `time v` by the gate with the number `slot v`; sites with `d ≤ time v` are not changed by `F`.
The property `P` describes the sets of sites on which a gate may act. -/
structure Schedule (F : Config X → Config X) (D : V → Finset V) (time slot : V → ℕ)
    (d : ℕ) (n : ℕ → ℕ) (P : Finset V → Prop) : Prop where
  /-- `F x v` depends only on the coordinates of `x` in `D v`, and `v ∈ D v`. -/
  reads : Reads F D
  /-- Sites with a clock value of at least `d` are not changed. -/
  idle : ∀ v, d ≤ time v → ∀ x, F x v = x v
  /-- The slots of the layer `t` are smaller than `n t`. -/
  bound : ∀ v, time v < d → slot v < n (time v)
  /-- No site that `v` reads is updated in an earlier layer than `v`. -/
  later : ∀ v, time v < d → ∀ u ∈ D v, time v ≤ time u
  /-- Two sites of one layer that read a common site have the same slot. -/
  merge : ∀ u v, time u < d → time u = time v →
    ∀ z ∈ D u, z ∈ D v → slot u = slot v
  /-- The set of all sites read by one gate has the property `P`. -/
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

/-- **Circuit of a schedule.** Let `F` be triangular for some rank function, let `h` be a schedule
with `d` layers and at most `n t` gates in layer `t`, and suppose that every nonempty set of sites
with the property `P` is a cell of `Γ` of cost at most one. Then a single unitary circuit on `Γ`,
acting on the same sites, has depth at most `d`, at most `∑_{t < d} n t` gates, and maps every basis
vector `|y⟩` to `|F y⟩`. -/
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
