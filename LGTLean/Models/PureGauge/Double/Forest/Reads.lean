/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Unpack
import LGTLean.Net.Routing.Parallel

/-!
# The dependencies in the gauge transformation with gauges on a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

The gauge transformation is done in two steps, `push r false` at the sources and `push r true` at
the targets of the links. The new value on a link `e` depends on `e` and on the forest link that
leaves the chosen end of `e` (`deps r b e`). The circuits for these steps use the following facts.

* Order the forest links by decreasing sum of the coordinates of their source, and put all other
  links last (`priority`). Then the register used by an update comes before the updated one, so that
  the values can be restored link by link and the steps are bijections (`reversible`).
* The registers of one update have distance at most one (`deps_dist`).
* If the updates at two links use a common register, then both use the same gauge, or one of the
  links carries the gauge used by the other (`centers`).
* The updates of the links of one direction can be separated from those of the other direction
  (`outside_split`, `tree_split`).

## Main results

* `LGT.QuantumDouble.Forest.reversible`, `LGT.QuantumDouble.Forest.deps_dist`,
  `LGT.QuantumDouble.Forest.centers`, `LGT.QuantumDouble.Forest.outside_split`,
  `LGT.QuantumDouble.Forest.tree_split`.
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

variable {S : Finset ((ZMod L × ZMod L) × Bool)} {b c : Bool} {e f z : (ZMod L × ZMod L) × Bool}

/-- The links in `S` with the direction `c`, horizontal for `false` and vertical for `true`. -/
def dirs (S : Finset ℰ) (c : Bool) := S.filter fun e ↦ e.2 = c

omit [NeZero L] in
/-- A set of links is the union of its horizontal and its vertical links. -/
theorem dir_union (S : Finset ℰ) : dirs S false ∪ dirs S true = S := by
  ext e
  cases he : e.2 <;> simp [dirs, he]

omit [NeZero L] in
/-- The numbers of horizontal and of vertical links in a set add up to the number of all links. -/
theorem dir_card (S : Finset ℰ) : (dirs S false).card + (dirs S true).card = S.card := by
  have hd : Disjoint (dirs S false) (dirs S true) := by
    refine disjoint_left.2 fun e he he' ↦ ?_
    exact Bool.noConfusion ((mem_filter.1 he).2.symm.trans (mem_filter.1 he').2)
  rw [← card_union_of_disjoint hd, dir_union]

/-- The order in which values can be restored: forest links come first, those whose source has the
larger sum of coordinates before the others, and links outside the forest come last. -/
def priority (r : ℕ) (e : ℰ) := if e ∈ forest L r then 2 * L - level e.1 else 2 * L + 1

/-- For `r ≥ 1` the register with the gauge used by an update comes before the updated link,
except for the step at the sources on a forest link, where nothing is updated. -/
theorem earlier (hr : 0 < r) (h : b = true ∨ e ∉ forest L r)
    (hf : f ∈ useAt r (endpoint b e)) : priority r f < priority r e := by
  rw [priority, ite_eq_left (useAt_sub r _ hf), priority]
  split
  next he =>
    obtain rfl := h.resolve_right (not_not.2 he)
    rw [(mem_useAt.1 hf).2]
    change 2 * L - level ((squareTorus L).dst e) < _
    have := level_lt ((squareTorus L).dst e)
    have := level_inc hr he
    omega
  omega

/-- For `r ≥ 1` the value on a link before the step `push r b` is determined by the value after
it and the values on the links that come earlier in the order `priority`. -/
theorem reversible (hr : 0 < r) (b : Bool) :
    Triangular (push (L := L) (G := G) r b) (priority r) := by
  intro e x y h he
  have hs (hc : b = true ∨ e ∉ forest L r) :
      key r x (endpoint b e) = key r y (endpoint b e) :=
    key_congr fun _ hf ↦ h _ (earlier hr hc hf)
  cases b
  · by_cases ht : e ∈ forest L r
    · simpa [push, ht] using he
    have hk : key r x e.1 = key r y e.1 := hs (.inr ht)
    simpa [push, ht, hk] using he
  have hk : key r x ((squareTorus L).dst e) = key r y ((squareTorus L).dst e) := hs (.inl rfl)
  simpa [push, hk] using he

/-- The registers used by the update at `e` have distance at most one from `e`. -/
theorem deps_dist (hf : f ∈ deps r b e) : (linkGeometry L).dist e f ≤ 1 := by
  rcases mem_insert.1 hf with rfl | h
  · rw [(linkGeometry L).refl]
    decide
  rw [(mem_useAt.1 h).2, (linkGeometry L).symm]
  cases b
  · exact ((linkGeometry L).refl e).trans_le (by decide)
  exact unit_step e

/-- If the updates at `e` and `f` use a common register, then both use the gauge at the same
vertex, or `e` carries the gauge used at `f`, or `f` the one used at `e`. -/
theorem centers (he : z ∈ deps r b e) (hf : z ∈ deps r b f) :
    endpoint b e = endpoint b f ∨ e ∈ useAt r (endpoint b f) ∨ f ∈ useAt r (endpoint b e) := by
  rcases mem_insert.1 he with rfl | h <;> rcases mem_insert.1 hf with rfl | h'
  · exact .inl rfl
  · exact .inr (.inl h')
  · exact .inr (.inr h)
  exact .inl (reg_inj ((mem_useAt.1 h).2.symm.trans (mem_useAt.1 h').2))

/-- A link outside the forest does not carry a gauge. -/
theorem outside {v : 𝒱} (he : e ∈ (forest L r)ᶜ) (hf : e ∈ useAt r v) : False :=
  (mem_compl.1 he) (useAt_sub r v hf)

/-- The step at one end of the links, for all links outside the forest, is the one for the
horizontal links followed by the one for the vertical links. -/
theorem outside_split (r : ℕ) (b : Bool) :
    write (push (L := L) (G := G) r b) (forest L r)ᶜ =
      write (push r b) (dirs (forest L r)ᶜ true) ∘ write (push r b) (dirs (forest L r)ᶜ false) := by
  conv_lhs => rw [← dir_union (forest L r)ᶜ]
  apply (push_reads r b).write_union
  intro e he
  refine disjoint_left.2 fun f hf hf' ↦ ?_
  rcases mem_insert.1 hf with rfl | h
  · exact Bool.noConfusion ((mem_filter.1 hf').2.symm.trans (mem_filter.1 he).2)
  exact outside (mem_filter.1 hf').1 h

/-- The step at the targets, for all links of the forest, is the one for the horizontal links
followed by the one for the vertical links. -/
theorem tree_split (r : ℕ) :
    write (push (L := L) (G := G) r true) (forest L r) =
      write (push r true) (dirs (forest L r) true) ∘
        write (push r true) (dirs (forest L r) false) := by
  conv_lhs => rw [← dir_union (forest L r)]
  apply (push_reads r true).write_union
  rintro ⟨⟨x, y⟩, c⟩ he
  obtain ⟨hc, rfl⟩ := mem_filter.1 he
  refine disjoint_left.2 fun f hf hf' ↦ ?_
  have hd := (mem_filter.1 hf').2
  rcases mem_insert.1 hf with rfl | h
  · exact Bool.noConfusion hd
  simp [endpoint, (mem_useAt.1 h).2, reg, (vertical.1 hc).1] at hd

end LGT.QuantumDouble.Forest

end
