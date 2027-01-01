/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Slots
import LGTLean.Models.PureGauge.SeamCoordinates

/-!
# Gauge coordinates adapted to a cross

The seam factors may be arbitrary group elements. The transverse
difference removes them in pairs away from the corner. Fixing one
gauge at the corner removes the last conjugation ambiguity.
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

open scoped Classical in
def seed (r : 𝒱) (i : Bool → G) (e : ℰ) : G := if marked r e then i e.2 else 1

def field (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) : 𝕐 :=
  gaugeAct (Λ := squareTorus L) u (seed r i)

open scoped Classical in
/-- First stage. Recover the individual gauges along the two axes. -/
def lifted (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e ∈ region r ∧ ¬marked r e then u e.1 else field r u i e

open scoped Classical in
/-- Second stage. Remove the gauge at the source of each transverse link. -/
def reduced (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if marked r e then i e.2 * (u ((squareTorus L).dst e))⁻¹ else lifted r u i e

open scoped Classical in
/-- The part of the answer independent of the two winding variables.
Only off-corner entries are used. -/
def residue (r : 𝒱) (u : 𝒱 → G) (e : ℰ) : G :=
  if marked r e then u ((squareTorus L).dst (Seam.step e)) * (u ((squareTorus L).dst e))⁻¹
  else lifted r u 1 e

/-- Third stage. The differences leave the corner still to be corrected. -/
def shortened (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e.1 = r then i e.2 * (u ((squareTorus L).dst e))⁻¹ else residue r u e

/-- The logical variables occupy exactly the corner register. -/
def visible (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e.1 = r then i e.2 else residue r u e

variable {u : ZMod L × ZMod L → G} {i : Bool → G}

theorem lifted_line (hu : u r = 1) (i : Bool → G) (b : Bool) {j : ℕ} (hj : j ≤ L - 1) :
    Chain.operand (fun _ _ ↦ 1) b j (lifted r u i (line r b j)) = u (axis r b j) := by
  cases j with
  | zero => simp [Chain.operand, hu]
  | succ j =>
    rw [Chain.operand, ite_eq_right (Nat.succ_ne_zero _), lifted,
      ite_eq_left ⟨line_mem .., line_unmarked r b hj⟩]
    rfl

theorem lifted_unmarked {e : ℰ} (h : ¬marked r e) :
    lifted r u i e = lifted r u 1 e := by
  simp only [lifted, field, gaugeAct, seed, h, ↓reduceIte]

theorem line_cover {e : ℰ} (h : e ∈ region r) (hm : ¬marked r e) :
    ∃ b j, j < L - 1 ∧ e = line r b (j + 1) := by
  let f := (e.1, !e.2)
  have hf : marked r f := by
    rw [mem_region] at h
    unfold f
    simp only [marked] at hm ⊢
    cases hd : e.2 <;> simp_all
  have hne : f.1 ≠ r := by
    intro he
    apply hm
    change e.1 = r at he
    simp [marked, he]
  obtain ⟨b, j, hj, he⟩ := bar_other hf hne
  have hh := congrArg (fun z : ℰ ↦ (z.1, !z.2)) he
  exact ⟨b, j, hj, by simpa [f, line, bar] using hh⟩

omit [NeZero L] in
theorem bar_step (r : 𝒱) (b : Bool) (j : ℕ) :
    Seam.step (bar r b (j + 1)) = bar r b j := by
  cases b <;> simp [bar, Seam.step, axis] <;> abel

end LGT.QuantumDouble.Cross

end
