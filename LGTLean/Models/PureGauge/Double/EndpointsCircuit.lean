/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Endpoints

/-!
# A circuit for the gauge transformation off the spanning tree

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The spanning tree with the root `(0, 0)` consists of the horizontal links that do
not end in the column `x = 0` and the vertical links of this column that do not end in the row
`y = 0`. As in `LGTLean.Models.PureGauge.TreeRegisters`, a configuration `z` is a set of
coordinates: the value on the tree link that enters a vertex `v` is the gauge at `v` (`gauges z`,
equal to `1` at the root), and `unpack z` is the gauge transform by `gauges z` of the configuration
that is `1` on the tree and `z` off the tree.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`. The hypothesis `HasBlocks Γ (Pair (near t))` allows gates of cost
at most one on any two links whose starting points have `ℓ¹` distance at most `t` on the torus.

Off the tree, `unpack` multiplies the value on each link by the gauges at its two ends, and the
gauge at a vertex is the value on the tree link that enters it. The two ends are treated one after
the other (`LGT.QuantumDouble.TreeRegisters.Dyadic.half`). For each end the horizontal links and
then the vertical links are updated, each in one layer, since two links of the same direction use
different tree links. This gives four layers of gates on pairs at distance at most `2`, and a gate
count of `2 (L² + 1)`, as there are `L² + 1` links off the tree.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.half_cost`: depth `2` and `L² + 1` gates for one end.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.unpack_cost`: a circuit for `unpack` from a circuit for
  its values on the tree.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- For `t ≥ 2` the one-sided transformation at a link uses at most two registers, at distance
at most `t`. -/
theorem end_pair (ht : 2 ≤ t) (b : Bool) (e : ℰ) :
    Pair (near t) (endReads b e) := by
  by_cases hv : endpoint b e = 0
  · refine ⟨e, e, ((linkGeometry L).refl e).trans_le (Nat.zero_le _), ?_⟩
    simp [endReads, hv, control]
  have he : parent (endpoint b e) ∈ endReads b e :=
    mem_insert_of_mem (mem_control.2 ⟨hv, rfl⟩)
  exact ⟨_, _, (reads_dist (mem_endReads he)).trans ht, by simp [endReads, control, hv]⟩

/-- For `t ≥ 2` the updates of the links off the tree at one end can be ordered in two layers,
first the horizontal and then the vertical links, such that updates in the same layer use
disjoint registers. -/
theorem half_time (ht : 2 ≤ t) (b : Bool) :
    Timed (treeSet L)ᶜ (endReads b) (fun e ↦ e.2.toNat) 2 (Pair (near t)) := by
  have hx (e f : ℰ) (he : e ∈ (treeSet L)ᶜ) (hc : e ∈ control (endpoint b f)) : False := by
    obtain ⟨hv, eq⟩ := mem_control.1 hc
    exact (mem_compl.1 he) (mem_treeSet.2 (eq.symm ▸ parent_mem hv))
  constructor
  · exact fun e _ ↦ end_pair ht b e
  · intro e _
    cases e.2 <;> decide
  · intro v _ u hu h
    rcases mem_insert.1 h with rfl | he
    · exact le_rfl
    exact (hx u v hu he).elim
  intro e he f hf eq u hu hu'
  rcases mem_insert.1 hu with rfl | h <;> rcases mem_insert.1 hu' with rfl | h'
  · rfl
  · exact (hx _ _ he h').elim
  · exact (hx _ _ hf h).elim
  refine end_inj (b := b) eq ?_
  have hh := congrArg (squareTorus L).dst ((mem_control.1 h).2.symm.trans (mem_control.1 h').2)
  rwa [parent_dst, parent_dst] at hh

variable [Fintype G] [DecidableEq G]

/-- For `t ≥ 2` the gauge transformation at one end of the links off the tree is realized in
depth `2` with `L² + 1` gates on pairs at distance at most `t`. -/
theorem half_cost (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t) (b : Bool) :
    Costed Γ 2 (L ^ 2 + 1) (half (L := L) (G := G) b) := by
  have he : write (half (L := L) (G := G) b) (treeSet L)ᶜ = half b := by
    funext x e
    by_cases h : e ∈ treeSet L <;> simp only [write, mem_compl, half, h, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]
  rw [← outside_card, ← he]
  exact (half_time ht b).compile (half_reads _) (half_triangular _) hΓ

/-- Let `t ≥ 2`. If the map that is `unpack` on the tree and the identity off it has a circuit
of depth `d` with `w` gates, then `unpack` has one of depth `4 + d` with `2 (L² + 1) + w`
gates. -/
theorem unpack_cost {d w : ℕ} (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t)
    (hd : Costed Γ d w (write (unpack (L := L) (G := G)) (treeSet L))) :
    Costed Γ (4 + d) (2 * (L ^ 2 + 1) + w) (unpack (L := L) (G := G)) := by
  have he : write (unpack (L := L) (G := G)) (treeSet L) ∘ (half true ∘ half false) =
      unpack := by
    funext x e
    simp only [Function.comp_apply, write]
    by_cases h : e ∈ treeSet L
    · rw [ite_eq_left h, unpack, unpack, half_gauges, half_gauges]
      simp only [gaugeAct, background, mem_treeSet.1 h, ↓reduceIte]
    rw [ite_eq_right h, halves, ite_eq_right h]
  rw [two_mul, ← he]
  exact ((half_cost hΓ ht false).then_do (half_cost hΓ ht true)).then_do hd

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
