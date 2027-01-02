/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Flat

/-!
# Physical winding tests on every row and column

A cycle contains just the longitudinal edges on the chosen line.
Its based holonomy is available even on fields of nonzero curvature.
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

/-- The longitudinal cycle, with no transverse links. -/
def cycle (b : Bool) (a : ZMod L) : Finset ℰ :=
  univ.image fun j : ZMod L ↦ (if b then (a, j) else (j, a), b)

def slice (e : ℰ) : Bool × ZMod L := (e.2, if e.2 then e.1.1 else e.1.2)

theorem mem_cycle {e : ℰ} {b : Bool} {a : ZMod L} :
    e ∈ cycle b a ↔ slice e = (b, a) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d <;> cases b <;> simp [cycle, slice, eq_comm]

theorem card_cycle (b : Bool) (a : ZMod L) : (cycle b a).card = L := by
  unfold cycle
  rw [card_image_of_injective _ (by
    intro i j h
    cases b <;> simpa using h), card_univ, ZMod.card]

/-- Shift so that the requested cycle runs through the new base point. -/
def origin (a : ZMod L) : 𝒱 := (a - 1, a - 1)

omit [NeZero L] [Group G] in
theorem shift_apply (x : 𝕐) (a : ZMod L) (v : 𝒱) (b : Bool) :
    shift (origin a) x (v, b) = x ((a, a) + v, b) := by
  simp [shift, origin]

omit [NeZero L] in
theorem shift_gauge (x : 𝕐) (r : 𝒱) (u : 𝒱 → G) :
    shift r (gaugeAct (Λ := squareTorus L) u x) =
      gaugeAct (Λ := squareTorus L) (fun v ↦ u (r + (1, 1) + v)) (shift r x) := by
  funext e
  rw [shift, gaugeAct, gaugeAct, shift]
  rcases e with ⟨⟨j, y⟩, b⟩
  rcases r with ⟨p, q⟩
  cases b <;> simp [add_assoc]

omit [NeZero L] in
theorem shift_flat_iff {x : 𝕐} :
    IsFlat (squareTorusPlaquettes L) (shift r x) ↔ IsFlat (squareTorusPlaquettes L) x := by
  refine ⟨fun h ↦ ?_, shift_flat⟩
  let s : 𝒱 := -(r + (1, 1)) - (1, 1)
  have he : shift s (shift r x) = x := by
    funext e
    change x (r + (1, 1) + (s + (1, 1) + e.1), e.2) = _
    rw [show r + (1, 1) + (s + (1, 1) + e.1) = e.1 by unfold s; abel]
  exact he ▸ shift_flat (r := s) h

/-- A based holonomy, on a translate of either generating cycle. -/
def loop (b : Bool) (a : ZMod L) (x : 𝕐) :=
  if b then (winding (shift (origin a) x)).2 else (winding (shift (origin a) x)).1

omit [NeZero L] in
theorem loop_gauge (b : Bool) (a : ZMod L) (x : 𝕐) (u : 𝒱 → G) :
    loop b a (gaugeAct (Λ := squareTorus L) u x) =
      u (a, a) * loop b a x * (u (a, a))⁻¹ := by
  cases b <;> simp [loop, shift_gauge, winding_gaugeAct, origin]

theorem loop_local (b : Bool) (a : ZMod L) (x y : 𝕐)
    (h : ∀ e ∈ cycle b a, x e = y e) : loop b a x = loop b a y := by
  cases b
  · suffices he : ∀ n, rowHol (shift (origin a) x) 0 n =
        rowHol (shift (origin a) y) 0 n from he L
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rowHol_succ, rowHol_succ, ih, shift_apply, shift_apply, h _ (by simp [mem_cycle, slice])]
  suffices he : ∀ n, colHol (shift (origin a) x) n =
      colHol (shift (origin a) y) n from he L
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colHol_succ, colHol_succ, ih, shift_apply, shift_apply, h _ (by simp [mem_cycle, slice])]

theorem loop_seed (b : Bool) (a : ZMod L) (i : Bool → G) :
    loop b a (seed (origin a) i) = i b := by
  cases b <;> simp [loop, shift_seed, winding_windingConfig]

end LGT.QuantumDouble.Cross

end
