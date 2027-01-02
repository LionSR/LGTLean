/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Endpoints

/-!
# Four pair layers off the spanning tree

Only an endpoint and its incoming tree edge can interact. The two
directions take separate time slots in each pass.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

theorem end_pair (ht : 2 ≤ t) (b : Bool) (e : ℰ) :
    Pair (near t) (endReads b e) := by
  by_cases hv : endpoint b e = 0
  · refine ⟨e, e, ((linkGeometry L).refl e).trans_le (Nat.zero_le _), ?_⟩
    simp [endReads, hv, control]
  have he : parent (endpoint b e) ∈ endReads b e :=
    mem_insert_of_mem (mem_control.2 ⟨hv, rfl⟩)
  exact ⟨_, _, (reads_dist (mem_endReads he)).trans ht, by simp [endReads, control, hv]⟩

theorem half_time (ht : 2 ≤ t) (b : Bool) :
    Timed (treeSet L)ᶜ (endReads b) (fun e ↦ e.2.toNat) 2 (Pair (near t)) := by
  have hx (e f : ℰ) (he : e ∈ (treeSet L)ᶜ) (hc : e ∈ control (endpoint b f)) : False := by
    obtain ⟨hv, eq⟩ := mem_control.1 hc
    exact (mem_compl.1 he) (mem_treeSet.2 (eq.symm ▸ parent_mem hv))
  constructor
  · exact fun e _ ↦ end_pair ht b e
  · intro e _
    cases e.2 <;> decide
  · intro v _ u hu h
    rcases mem_insert.1 h with rfl | he
    · exact le_rfl
    exact (hx u v hu he).elim
  intro e he f hf eq u hu hu'
  rcases mem_insert.1 hu with rfl | h <;> rcases mem_insert.1 hu' with rfl | h'
  · rfl
  · exact (hx _ _ he h').elim
  · exact (hx _ _ hf h).elim
  refine end_inj (b := b) eq ?_
  have hh := congrArg (squareTorus L).dst ((mem_control.1 h).2.symm.trans (mem_control.1 h').2)
  rwa [parent_dst, parent_dst] at hh

variable [Fintype G] [DecidableEq G]

theorem half_cost (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t) (b : Bool) :
    Costed Γ 2 (L ^ 2 + 1) (half (L := L) (G := G) b) := by
  have he : write (half (L := L) (G := G) b) (treeSet L)ᶜ = half b := by
    funext x e
    by_cases h : e ∈ treeSet L <;> simp only [write, mem_compl, half, h, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]
  rw [← outside_card, ← he]
  exact (half_time ht b).compile (half_reads _) (half_triangular _) hΓ

theorem unpack_cost {d w : ℕ} (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t)
    (hd : Costed Γ d w (write (unpack (L := L) (G := G)) (treeSet L))) :
    Costed Γ (4 + d) (2 * (L ^ 2 + 1) + w) (unpack (L := L) (G := G)) := by
  have he : write (unpack (L := L) (G := G)) (treeSet L) ∘ (half true ∘ half false) =
      unpack := by
    funext x e
    simp only [Function.comp_apply, write]
    by_cases h : e ∈ treeSet L
    · rw [ite_eq_left h, unpack, unpack, half_gauges, half_gauges]
      simp only [gaugeAct, background, mem_treeSet.1 h, ↓reduceIte]
    rw [ite_eq_right h, halves, ite_eq_right h]
  rw [two_mul, ← he]
  exact ((half_cost hΓ ht false).then_do (half_cost hΓ ht true)).then_do hd

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
