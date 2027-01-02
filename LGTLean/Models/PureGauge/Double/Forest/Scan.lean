/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Chains

/-!
# The geometry and work of forest differences

A sequential pass needs one gate per edge. Any number of dyadic
halvings costs at most two gates per edge in total.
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

/-- Uniform cost per active target. -/
def perEdge (k : ℕ) := if k = 0 then 1 else 2

theorem perEdge_le (k : ℕ) : perEdge k ≤ 2 := by
  unfold perEdge
  split <;> decide

theorem Lines.work [Fintype I] (h : Lines r c a m) (k : ℕ) :
    (∑ i, Chain.work (m i) k) ≤ perEdge k * (dirs (forest L r) c).card := by
  rw [← h.size, mul_sum]
  by_cases hk : k = 0
  · simp [hk, perEdge]
  exact sum_le_sum fun i _ ↦ by simpa [perEdge, hk] using Chain.work_le (m i) k

variable [Fintype G] [DecidableEq G]

theorem Lines.cost [Finite I] (h : Lines r c a m) (ht : 2 ^ k ≤ t)
    (hΓ : HasBlocks Γ (Pair (near t))) :
    Costed Γ (Chain.depth (r - 1) k) (perEdge k * (dirs (forest L r) c).card)
      (write (push (G := G) r true) (dirs (forest L r) c)) := by
  let := Fintype.ofFinite I
  refine Costed.mono ((h.place ht).refine_cost h.length hΓ (wrapDiff G) (boundary r a)
    ?_ ?_) le_rfl (h.work k)
  · intro x i j hj
    obtain ⟨he, hd⟩ := h.step i j hj
    unfold wire
    rw [write, ite_eq_left he, push, ite_eq_left rfl, hd, h.input x i j hj.le]
    rfl
  intro x e he
  apply ite_eq_right
  intro hm
  obtain ⟨i, j, hj, hh⟩ := h.onto _ hm
  exact he i j hj hh.symm

end LGT.QuantumDouble.Forest

end
