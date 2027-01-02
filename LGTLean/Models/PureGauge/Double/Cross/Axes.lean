/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroupDifference

/-!
# A movable cross for nonabelian readout

The retained region consists of the links based on one row and one
column. Mark the transverse edges. The two lines along those axes
share a corner, whose two links are both marked.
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

/-- Every link based on either axis, in both directions. -/
def region (r : 𝒱) : Finset ℰ := univ.filter fun e ↦ e.1.1 = r.1 ∨ e.1.2 = r.2

theorem mem_region {e : ℰ} : e ∈ region r ↔ e.1.1 = r.1 ∨ e.1.2 = r.2 := by simp [region]

/-- A link that carries a winding in the translated tree gauge. -/
def marked (r : 𝒱) (e : ℰ) : Prop := if e.2 then e.1.2 = r.2 else e.1.1 = r.1

/-- A vertex on an axis, going backwards from the corner. -/
def axis (r : 𝒱) (b : Bool) (j : ℕ) : 𝒱 :=
  if b then (r.1, r.2 - j) else (r.1 - j, r.2)

/-- A longitudinal link. -/
def line (r : 𝒱) (b : Bool) (j : ℕ) : ℰ := (axis r b j, b)

/-- A transverse link on the same axis. -/
def bar (r : 𝒱) (b : Bool) (j : ℕ) : ℰ := (axis r b j, !b)

omit [NeZero L] in
@[simp] theorem axis_zero (r : 𝒱) (b : Bool) : axis r b 0 = r := by
  cases b <;> simp [axis]

omit [NeZero L] in
theorem line_dst (r : 𝒱) (b : Bool) (j : ℕ) :
    (squareTorus L).dst (line r b (j + 1)) = axis r b j := by
  cases b <;> simp [line, axis] <;> abel

omit [NeZero L] in
theorem line_unmarked (r : 𝒱) (b : Bool) {j : ℕ} (h : j < L - 1) :
    ¬marked r (line r b (j + 1)) := by
  cases b <;> simp [marked, line, axis, cast_ne h]

omit [NeZero L] in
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
theorem marked_mem {e : ℰ} (h : marked r e) : e.1.1 = r.1 ∨ e.1.2 = r.2 := by
  rw [marked] at h
  split at h <;> tauto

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
