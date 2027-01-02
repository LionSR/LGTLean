/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Outside
import LGTLean.Models.PureGauge.Double.GroupDifference
import LGTLean.Net.Routing.Stride

/-!
# The links of the forest as chains of registers

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

The updates of the forest links at their targets replace the value on each link by its product with
the inverse of the gauge at the target, which is the value on the next link of the forest. The
structure `Lines r c a m` describes the forest links of one direction `c` as disjoint lines: for
each `i` in an index set, `a i 0, …, a i (m i)` are vertices, `m i ≤ r - 1`, the forest link that
leaves `a i (j + 1)` leads to `a i j`, and all forest links of the direction `c` arise in this way.
The registers of the outgoing links of these vertices then form chains, to which the circuits for
differences along chains apply (`Chain.Segments`). If the first vertex `a i 0` is a root, its gauge
is `1`, and the value in its register is not used (`boundary`).

## Main definitions

* `LGT.QuantumDouble.Forest.Lines`, `LGT.QuantumDouble.Forest.wire`,
  `LGT.QuantumDouble.Forest.boundary`.

## Main results

* `LGT.QuantumDouble.Forest.Lines.place`: the registers form chains in which near positions have
  small distance.
* `LGT.QuantumDouble.Forest.Lines.size`: the sum of the lengths is the number of links.
* `LGT.QuantumDouble.Forest.Lines.input`: the gauges along a line.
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

variable {I : Type} {c : Bool} {a : I → ℕ → ZMod L × ZMod L} {m : I → ℕ}

/-- The forest links of the direction `c`, for rectangles of side `r`, as disjoint lines of vertices
`a i 0, …, a i (m i)`. -/
structure Lines (r : ℕ) (c : Bool) (a : I → ℕ → 𝒱) (m : I → ℕ) : Prop where
  /-- Each line has at most `r - 1` links. -/
  length : ∀ i, m i ≤ r - 1
  /-- The vertices at different positions are different. -/
  inj : ∀ {i j u v}, u ≤ m i → v ≤ m j → a i u = a j v → i = j ∧ u = v
  /-- The outgoing link of the vertex at the position `j + 1` is a forest link of the direction
  `c` and leads to the vertex at the position `j`. -/
  step : ∀ i j, j < m i → reg r (a i (j + 1)) ∈ dirs (forest L r) c ∧
    (squareTorus L).dst (reg r (a i (j + 1))) = a i j
  /-- Every forest link of the direction `c` leaves the vertex at a position `j + 1` of some
  line. -/
  onto : ∀ e ∈ dirs (forest L r) c, ∃ i j, j < m i ∧ reg r (a i (j + 1)) = e

/-- The register at the position `j` of the line `i`: the outgoing link of the vertex `a i j`. -/
def wire (r : ℕ) (a : I → ℕ → 𝒱) (i : I) (j : ℕ) := reg r (a i j)

/-- For `2 ^ k ≤ t` the registers of the lines form disjoint chains in which positions differing
by at most `2 ^ k` have distance at most `t`. -/
theorem Lines.place (h : Lines r c a m) (ht : 2 ^ k ≤ t) :
    Chain.Segments (wire r a) m k (near t) := by
  refine ⟨fun hu hv he ↦ h.inj hu hv (reg_inj he), ?_⟩
  intro i u v hv hu hk
  suffices h' : (linkGeometry L).dist (wire r a i u) (wire r a i v) ≤ u - v from
    h'.trans (hk.trans ht)
  clear hk
  induction u, hv using Nat.le_induction with
  | base => rw [(linkGeometry L).refl, Nat.sub_self]
  | succ u hv ih =>
    refine ((linkGeometry L).triangle _ (wire r a i u) _).trans ?_
    have hs : (linkGeometry L).dist (wire r a i (u + 1)) (wire r a i u) ≤ 1 := by
      rw [(linkGeometry L).symm]
      have := unit_step (reg r (a i (u + 1)))
      rw [(h.step i u hu).2] at this
      exact this
    have := ih (by omega)
    omega

/-- The sum of the lengths `m i` is the number of forest links of the direction `c`. -/
theorem Lines.size [Fintype I] (h : Lines r c a m) :
    ∑ i, m i = (dirs (forest L r) c).card := by
  let S := (univ : Finset I).sigma fun i ↦ range (m i)
  let f (p : Σ _ : I, ℕ) := reg r (a p.1 (p.2 + 1))
  have hinj : Set.InjOn f S := by
    rintro ⟨i, u⟩ hp ⟨j, v⟩ hq he
    have hi : u < m i := mem_range.1 (mem_sigma.1 hp).2
    have hj : v < m j := mem_range.1 (mem_sigma.1 hq).2
    obtain ⟨rfl, hh⟩ := h.inj hi hj (reg_inj he)
    rw [show u = v from Nat.succ.inj hh]
  have hs : S.image f = dirs (forest L r) c := by
    ext e
    rw [mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h.step p.1 p.2 (mem_range.1 (mem_sigma.1 hp).2)).1
    intro he
    obtain ⟨i, j, hj, hh⟩ := h.onto _ he
    exact ⟨⟨i, j⟩, mem_sigma.2 ⟨mem_univ _, mem_range.2 hj⟩, hh⟩
  rw [← hs, card_image_of_injOn hinj, card_sigma]
  simp only [card_range]

/-- The gauge at the first vertex of the line `i` if its register contains `x`: `1` if the
vertex is a root, and `x` otherwise. -/
def boundary (r : ℕ) (a : I → ℕ → 𝒱) (i : I) (x : G) :=
  if a i 0 ∈ roots L r then 1 else x

/-- The gauge at the vertex `a i j` is the value in the register at the position `j`, replaced
by `1` if `j = 0` and the vertex is a root. -/
theorem Lines.input (h : Lines r c a m) (x : ℰ → G) (i : I) (j : ℕ) (hj : j ≤ m i) :
    key r x (a i j) = Chain.operand (boundary r a) i j (x (wire r a i j)) := by
  cases j
  · simp [Chain.operand, key, boundary, wire]
  next j =>
    have ht := reg_mem.1 (mem_filter.1 (h.step i j hj).1).1
    simp [Chain.operand, key, ht, wire]

end LGT.QuantumDouble.Forest

end
