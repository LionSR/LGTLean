/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroupDifference

/-!
# A row and a column of the torus

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them.

The marked links are the horizontal links that start in the column of `r` and the vertical links
that start in its row. They are the links on which a flat configuration can keep its windings when
all other links are made trivial by a gauge transformation.

For `2 ^ k ≤ t` both the longitudinal and the transverse links form chains of registers
(`Chain.Fits`): different positions are different links, and positions at distance at most `2 ^ k`
are links at distance at most `t`.

## Main definitions

* `LGT.QuantumDouble.Cross.region`, `LGT.QuantumDouble.Cross.marked`,
  `LGT.QuantumDouble.Cross.axis`, `LGT.QuantumDouble.Cross.line`, `LGT.QuantumDouble.Cross.bar`.

## Main results

* `LGT.QuantumDouble.Cross.line_fit`, `LGT.QuantumDouble.Cross.bar_fit`: the chains.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

/-- The cross at `r`: all links that start in the column or in the row of `r`. -/
def region (r : 𝒱) : Finset ℰ := univ.filter fun e ↦ e.1.1 = r.1 ∨ e.1.2 = r.2

theorem mem_region {e : ℰ} : e ∈ region r ↔ e.1.1 = r.1 ∨ e.1.2 = r.2 := by simp [region]

/-- The horizontal links that start in the column of `r` and the vertical links that start in
its row. -/
def marked (r : 𝒱) (e : ℰ) : Prop := if e.2 then e.1.2 = r.2 else e.1.1 = r.1

/-- The vertex `j` steps below `r` in its column for `b = true`, and `j` steps to the left of
`r` in its row for `b = false`. -/
def axis (r : 𝒱) (b : Bool) (j : ℕ) : 𝒱 :=
  if b then (r.1, r.2 - j) else (r.1 - j, r.2)

/-- The link that starts at `axis r b j` and has the direction of this axis. -/
def line (r : 𝒱) (b : Bool) (j : ℕ) : ℰ := (axis r b j, b)

/-- The link that starts at `axis r b j` and is transverse to this axis. -/
def bar (r : 𝒱) (b : Bool) (j : ℕ) : ℰ := (axis r b j, !b)

omit [NeZero L] in
@[simp] theorem axis_zero (r : 𝒱) (b : Bool) : axis r b 0 = r := by
  cases b <;> simp [axis]

omit [NeZero L] in
/-- The longitudinal link at the position `j + 1` of an axis leads to the vertex at the position
`j`. -/
theorem line_dst (r : 𝒱) (b : Bool) (j : ℕ) :
    (squareTorus L).dst (line r b (j + 1)) = axis r b j := by
  cases b <;> simp [line, axis] <;> abel

omit [NeZero L] in
/-- The longitudinal links at the positions `1, …, L - 1` are not marked. -/
theorem line_unmarked (r : 𝒱) (b : Bool) {j : ℕ} (h : j < L - 1) :
    ¬marked r (line r b (j + 1)) := by
  cases b <;> simp [marked, line, axis, cast_ne h]

omit [NeZero L] in
/-- The transverse links are marked. -/
theorem bar_marked (r : 𝒱) (b : Bool) (j : ℕ) : marked r (bar r b j) := by
  cases b <;> simp [marked, bar, axis]

omit [NeZero L] in
theorem axis_ne (r : 𝒱) (b : Bool) {j : ℕ} (h : j < L - 1) :
    axis r b (j + 1) ≠ r := by
  intro he
  apply line_unmarked r b h
  rw [line, he]
  simp [marked]

theorem line_mem (r : 𝒱) (b : Bool) (j : ℕ) : line r b j ∈ region r := by
  cases b <;> simp [mem_region, line, axis]

theorem bar_mem (r : 𝒱) (b : Bool) (j : ℕ) : bar r b j ∈ region r := by
  cases b <;> simp [mem_region, bar, axis]

omit [NeZero L] in
/-- A marked link starts in the column or in the row of `r`. -/
theorem marked_mem {e : ℰ} (h : marked r e) : e.1.1 = r.1 ∨ e.1.2 = r.2 := by
  rw [marked] at h
  split at h <;> tauto

/-- For `2 ^ k ≤ t` the longitudinal links of the two axes form two disjoint chains of `L`
registers, in which positions differing by at most `2 ^ k` have distance at most `t`. -/
theorem line_fit (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (line r) (L - 1) k (near t) := by
  apply step_fits ht
  · intro b c u v hu hv he
    obtain ⟨h, rfl⟩ := Prod.mk.inj he
    have hx : (u : ZMod L) = v := by cases b <;> simpa [axis] using h
    exact ⟨rfl, cast_inj hu hv hx⟩
  intro b j _
  have h := unit_step (line r b (j + 1))
  rw [line_dst] at h
  rw [near, (linkGeometry L).symm]
  exact h

/-- For `2 ^ k ≤ t` the transverse links of the two axes form two disjoint chains of `L`
registers, in which positions differing by at most `2 ^ k` have distance at most `t`. -/
theorem bar_fit (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (bar r) (L - 1) k (near t) := by
  apply step_fits ht
  · intro b c u v hu hv he
    have hb : b = c := by simpa [bar] using congrArg Prod.snd he
    exact (line_fit (k := k) r ht).inj hu hv (Prod.ext (Prod.mk.inj he).1 hb)
  intro b j hj
  exact (line_fit (k := 0) r (by decide : 2 ^ 0 ≤ 1)).near b _ _ (Nat.le_succ _) hj
    (by rw [Nat.add_sub_cancel_left]; decide)

end LGT.QuantumDouble.Cross

end
