/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Registers

/-!
# Reversible forest coordinates

The forest slots contain independent vertex variables. All complementary
registers survive in a connection which is trivial on the forest.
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

/-- The gauge is pinned simultaneously at all the roots. -/
def key (r : ℕ) (x : ℰ → G) (v : 𝒱) : G := if v ∈ roots L r then 1 else x (reg r v)

def residual (r : ℕ) (x : ℰ → G) (e : ℰ) : G := if e ∈ forest L r then 1 else x e

/-- Restore the connection in the original link variables. -/
def encode (r : ℕ) (x : ℰ → G) : ℰ → G :=
  gaugeAct (Λ := squareTorus L) (key r x) (residual r x)

/-- Right multiplication by the inverse destination gauge or left
multiplication by the source gauge. On the forest, the latter
multiplication is already done by the choice of register. -/
def push (r : ℕ) (b : Bool) (x : ℰ → G) (e : ℰ) : G :=
  if b then x e * (key r x ((squareTorus L).dst e))⁻¹
  else if e ∈ forest L r then x e else key r x e.1 * x e

def useAt (r : ℕ) (v : 𝒱) : Finset ℰ := if v ∈ roots L r then ∅ else {reg r v}

def deps (r : ℕ) (b : Bool) (e : ℰ) : Finset ℰ := insert e (useAt r (endpoint b e))

theorem mem_useAt {v : 𝒱} {e : ℰ} : e ∈ useAt r v ↔ v ∉ roots L r ∧ e = reg r v := by
  by_cases h : v ∈ roots L r <;> simp [useAt, h]

theorem useAt_sub (r : ℕ) (v : 𝒱) : useAt r v ⊆ forest L r := by
  intro e he
  obtain ⟨hv, rfl⟩ := mem_useAt.1 he
  exact reg_mem.2 hv

theorem key_congr {x y : ℰ → G} {v : 𝒱} (h : ∀ e ∈ useAt r v, x e = y e) :
    key r x v = key r y v := by
  by_cases hv : v ∈ roots L r
  · simp [key, hv]
  simpa [key, hv] using h _ (mem_useAt.2 ⟨hv, rfl⟩)

theorem push_reads (r : ℕ) (b : Bool) : Reads (push (G := G) (L := L) r b) (deps r b) := by
  refine ⟨fun _ ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  have hk : key r x (endpoint b e) = key r y (endpoint b e) :=
    key_congr fun u hu ↦ h u (mem_insert_of_mem hu)
  have he := h e (mem_insert_self ..)
  cases b
  · change key r x e.1 = key r y e.1 at hk
    simp [push, he, hk]
  change key r x ((squareTorus L).dst e) = key r y ((squareTorus L).dst e) at hk
  simp [push, he, hk]

theorem key_on_forest {e : ℰ} (he : e ∈ forest L r) (x : ℰ → G) :
    key r x e.1 = x e := by
  rw [key, ite_eq_right (mem_forest.1 he).1, (mem_forest.1 he).2]

theorem encode_eq :
    encode (L := L) (G := G) r = push r true ∘ write (push r false) (forest L r)ᶜ := by
  have h (x : ℰ → G) : key r (write (push r false) (forest L r)ᶜ x) = key r x := by
    funext v
    exact key_congr fun e he ↦ ite_eq_right (notMem_compl.2 (useAt_sub r v he))
  funext x e
  rw [encode, gaugeAct, Function.comp_apply, push, ite_eq_left rfl, h]
  change key r x e.1 * residual r x e * _ = _
  by_cases he : e ∈ forest L r
  · simp [write, residual, he, key_on_forest he]
  simp [write, residual, he, push]

end LGT.QuantumDouble.Forest

end
