/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Field
import LGTLean.Net.Routing.ChainRegion

/-!
# Recovering both lines of gauges in place

The inverse difference scan computes all gauges with the corner
gauge fixed to one. Both corner links are left untouched, even
though they occur as the initial slots of the chains.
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

/-- Only pairs in the cross, with a hard range limit. -/
def allowed (r : 𝒱) (t : ℕ) (e f : ℰ) : Prop :=
  e ∈ region r ∧ f ∈ region r ∧ near t e f

theorem line_allowed (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (line r) (L - 1) k (allowed r t) where
  inj := (line_fit r ht).inj
  near b _ _ hl hu hk :=
    ⟨line_mem .., line_mem .., (line_fit r ht).near b _ _ hl hu hk⟩

theorem bar_allowed (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (bar r) (L - 1) k (allowed r t) where
  inj := (bar_fit r ht).inj
  near b _ _ hl hu hk :=
    ⟨bar_mem .., bar_mem .., (bar_fit r ht).near b _ _ hl hu hk⟩

variable [Fintype G] [DecidableEq G]

variable (G) in
theorem recover (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 2 ^ k ≤ t) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) (Chain.depth (L - 1) k)
      (2 * Chain.work (L - 1) k) F ∧
      ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (field r u i) = lifted r u i := by
  obtain ⟨H, hc, he⟩ := (line_allowed r ht).localized hΓ (wrapDiff G) (fun _ _ ↦ 1)
    (fun _ _ _ ↦ line_mem ..)
  rw [Fintype.card_bool] at hc
  obtain ⟨F, hd, hf⟩ := hc.inverse
  refine ⟨F, hd, fun u hu i ↦ ?_⟩
  suffices h : H (lifted r u i) = field r u i by rw [← h, hf _]
  funext e
  by_cases hl : e ∈ region r ∧ ¬marked r e
  · obtain ⟨b, j, hj, rfl⟩ := line_cover hl.1 hl.2
    rw [he.set _ b j (mem_range.2 hj), Chain.Difference.edge, lifted_line hu i b hj.le]
    change lifted r u i _ * _ = _
    rw [lifted, ite_eq_left hl, field, gaugeAct, seed, ite_eq_right hl.2,
      mul_one, line_dst]
  rw [he.keep, lifted, ite_eq_right hl]
  intro b j hj h
  exact hl (h.symm ▸ And.intro (line_mem ..) (line_unmarked _ _ (mem_range.1 hj)))

end LGT.QuantumDouble.Cross

end
