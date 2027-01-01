/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Slots

/-!
# The diagonal schedule inside a rectangle

Partition into small tiles of side `p`, then into squares of `b` tiles
per side. A forest edge either stays in one tile or advances the
clock strictly. This remains true in the last, partial rectangle.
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

variable {p b : ℕ} {e f z : (ZMod L × ZMod L) × Bool} {c : Bool}

def tick {n : ℕ} (b : ℕ) (i : Fin n × Fin n) := i.1.val % b + i.2.val % b

def whenRight (p b : ℕ) (e : ℰ) := tick b (block p true e)

theorem tick_lt (p : ℕ) (hb : 0 < b) (e : ℰ) : whenRight p b e < 2 * b - 1 := by
  have := Nat.mod_lt (block p true e).1.val hb
  have := Nat.mod_lt (block p true e).2.val hb
  unfold whenRight tick
  omega

private theorem change_tile (hp : 0 < p) (hb : 0 < b) {x : ZMod L}
    (hx : ¬ tip (p * b) x) :
    bucket p x = bucket p (x + 1) ∨ (bucket p x).val % b < (bucket p (x + 1)).val % b := by
  obtain ⟨he, hh⟩ := interior (Nat.mul_pos hp hb) hx
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hh
  have h₁ := Nat.div_add_mod (x.val / p) b
  have h₂ := Nat.div_add_mod ((x + 1).val / p) b
  rw [hh] at h₂
  have hl : x.val / p ≤ (x + 1).val / p := Nat.div_le_div_right (by omega)
  rcases hl.eq_or_lt with h | h
  · exact .inl (Fin.ext h)
  right
  change x.val / p % b < (x + 1).val / p % b
  omega

theorem advance (hp : 0 < p) (hb : 0 < b) (he : e ∈ forest L (p * b)) :
    address p e.1 = block p true e ∨ tick b (address p e.1) < whenRight p b e := by
  rcases e with ⟨⟨x, y⟩, c⟩
  cases c
  · rcases change_tile hp hb (horizontal.1 he) with h | h
    · exact .inl (Prod.ext h rfl)
    exact .inr (Nat.add_lt_add_right h _)
  rcases change_tile hp hb (vertical.1 he).2 with h | h
  · exact .inl (Prod.ext rfl h)
  exact .inr (Nat.add_lt_add_left h _)

theorem follows (hp : 0 < p) (hb : 0 < b) (hf : f ∈ useAt (p * b) (endpoint true e)) :
    block p true e = block p true f ∨ whenRight p b e < whenRight p b f := by
  have ha := advance hp hb (useAt_sub _ _ hf)
  have hh : f.1 = endpoint true e := congrArg Prod.fst (mem_useAt.1 hf).2
  rw [hh] at ha
  exact ha

end LGT.QuantumDouble.Forest

end
