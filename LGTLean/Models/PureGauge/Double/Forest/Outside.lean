/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Reads

/-!
# A circuit for the links outside the forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`. The hypothesis `HasBlocks Γ (Pair (near t))` allows gates of cost
at most one on any two links whose starting points have `ℓ¹` distance at most `t` on the torus.

On the links outside the forest the gauge transformation multiplies the value by the gauges at both
ends. For one end and one direction of the links, different links use different registers, so that
these updates form one layer of gates on pairs of links at distance at most one. This gives depth
`4` for the two ends and the two directions, and `2 (L² + |roots|)` gates.

The remaining part of `encode r` is the update of the forest links at their targets, first the
horizontal and then the vertical ones. Circuits of depth `d` with `w` and `u` gates for these two
steps give a circuit for `encode r` of depth `4 + 2 d` with `2 (L² + |roots|) + w + u` gates.

## Main results

* `LGT.QuantumDouble.Forest.outside_cost`: the links outside the forest.
* `LGT.QuantumDouble.Forest.combine`: the circuit for `encode r`.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- For two links of the same direction outside the forest, the updates at the same end use disjoint
sets of registers, unless the links are equal. -/
theorem separated {b c : Bool} {e f z : ℰ} (he : e ∈ dirs (forest L r)ᶜ c)
    (hf : f ∈ dirs (forest L r)ᶜ c) (hz : z ∈ deps r b e) (hz' : z ∈ deps r b f) : e = f := by
  obtain ⟨he, hc⟩ := mem_filter.1 he
  obtain ⟨hf, hd⟩ := mem_filter.1 hf
  rcases centers hz hz' with h | h | h
  · exact end_inj (congrArg Bool.toNat (hc.trans hd.symm)) h
  · exact (outside he h).elim
  · exact (outside hf h).elim

/-- For `t ≥ 1` the update of a link at one end uses at most two registers, at distance at most
`t`. -/
theorem pair_allowed (ht : 0 < t) (r : ℕ) (b : Bool) (e : ℰ) : Pair (near t) (deps r b e) := by
  by_cases h : endpoint b e ∈ roots L r
  · exact ⟨e, e, ((linkGeometry L).refl e).trans_le (Nat.zero_le _), by simp [deps, useAt, h]⟩
  exact ⟨e, _, (deps_dist (mem_insert_of_mem (mem_useAt.2 ⟨h, rfl⟩) :
    reg r (endpoint b e) ∈ deps r b e)).trans ht, by simp [deps, useAt, h]⟩

variable [Fintype G] [DecidableEq G]

/-- For `r, t ≥ 1` the updates at one end of all links outside the forest are realized in depth
`2` with `L² + |roots|` gates on pairs of links at distance at most `t`. -/
theorem outside_cost (hr : 0 < r) (ht : 0 < t) (hΓ : HasBlocks Γ (Pair (near t))) (b : Bool) :
    Costed Γ 2 (L ^ 2 + (roots L r).card)
      (write (push (G := G) r b) (forest L r)ᶜ) := by
  have h (c : Bool) : Timed (dirs (forest L r)ᶜ c) (deps r b) (fun _ ↦ 0) 1 (Pair (near t)) :=
    ⟨fun e _ ↦ pair_allowed ht r b e, fun _ _ ↦ by decide, fun _ _ _ _ _ ↦ le_rfl,
      fun _ he _ hf _ _ ↦ separated he hf⟩
  have hh (c) := (h c).compile (push_reads r b) (reversible hr b (G := G)) hΓ
  have he := (hh false).then_do (hh true)
  rw [← outside_split, dir_card, forest_compl] at he
  exact he

variable {n d w u : ℕ}

/-- If the updates of the links outside the forest at either end have circuits of depth `2` with `n`
gates, and the updates of the horizontal and of the vertical forest links at their targets have
circuits of depth `d` with `w` and `u` gates, then `encode r` has a circuit of depth `4 + 2 d` with
`2 n + (w + u)` gates. -/
theorem combine (ho : ∀ b, Costed Γ 2 n (write (push (G := G) r b) (forest L r)ᶜ))
    (hh : Costed Γ d w (write (push (G := G) r true) (dirs (forest L r) false)))
    (hv : Costed Γ d u (write (push (G := G) r true) (dirs (forest L r) true))) :
    Costed Γ (4 + 2 * d) (2 * n + (w + u)) (encode (G := G) r) := by
  have hs := hh.then_do hv
  rw [← tree_split] at hs
  have he : push (L := L) (G := G) r true =
      write (push r true) (forest L r) ∘ write (push r true) (forest L r)ᶜ := by
    rw [← (push_reads r true).write_union, union_comm, union_compl]
    · funext x e
      simp [write]
    intro e he
    refine disjoint_left.2 fun f hf hf' ↦ ?_
    rcases mem_insert.1 hf with rfl | h
    · exact (mem_compl.1 hf') he
    exact outside hf' h
  rw [encode_eq, he, Function.comp_assoc, two_mul, two_mul]
  exact ((ho false).then_do (ho true)).then_do hs

end LGT.QuantumDouble.Forest

end
