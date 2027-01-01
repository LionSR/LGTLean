/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Outside
import LGTLean.Models.PureGauge.Double.GroupDifference
import LGTLean.Net.Routing.Stride

/-!
# Forest chains in either direction

Number the slots backwards from the tip. Each edge lands in the slot
of its source vertex and reads the preceding slot. Only slot zero can
be a pinned root.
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

/-- Disjoint lines covering the forest registers in one direction. -/
structure Lines (r : ℕ) (c : Bool) (a : I → ℕ → 𝒱) (m : I → ℕ) : Prop where
  length : ∀ i, m i ≤ r - 1
  inj : ∀ {i j u v}, u ≤ m i → v ≤ m j → a i u = a j v → i = j ∧ u = v
  step : ∀ i j, j < m i → reg r (a i (j + 1)) ∈ dirs (forest L r) c ∧
    (squareTorus L).dst (reg r (a i (j + 1))) = a i j
  onto : ∀ e ∈ dirs (forest L r) c, ∃ i j, j < m i ∧ reg r (a i (j + 1)) = e

def wire (r : ℕ) (a : I → ℕ → 𝒱) (i : I) (j : ℕ) := reg r (a i j)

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

/-- The read at the start of a line may deliberately ignore its input. -/
def boundary (r : ℕ) (a : I → ℕ → 𝒱) (i : I) (x : G) :=
  if a i 0 ∈ roots L r then 1 else x

theorem Lines.input (h : Lines r c a m) (x : ℰ → G) (i : I) (j : ℕ) (hj : j ≤ m i) :
    key r x (a i j) = Chain.operand (boundary r a) i j (x (wire r a i j)) := by
  cases j
  · simp [Chain.operand, key, boundary, wire]
  next j =>
    have ht := reg_mem.1 (mem_filter.1 (h.step i j hj).1).1
    simp [Chain.operand, key, ht, wire]

end LGT.QuantumDouble.Forest

end
