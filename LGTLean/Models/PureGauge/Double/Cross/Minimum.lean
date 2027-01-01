/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Distance
import LGTLean.Net.Readout.TraceError

/-!
# Every useful reader needs at least two side lengths of data

If the reader misses even one longitudinal cycle, two orthogonal
ground states have exactly the same reduced matrix. The worst-case
trace distance is then at least one half, even if the reconstruction
rule need not be a quantum channel.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Registers
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G]

variable {K : Finset ((ZMod L × ZMod L) × Bool)} [Nontrivial G]

theorem missing_cycle (hk : K.card < 2 * L) :
    ∃ b a, Disjoint K (cycle b a) := by
  have he : K.image slice ≠ univ := by
    intro h
    have hh : (K.image slice).card ≤ K.card := card_image_le
    rw [h, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hh
    exact hk.not_ge hh
  obtain ⟨⟨b, a⟩, hh⟩ := not_forall.1 (mt eq_univ_of_forall he)
  exact ⟨b, a, disjoint_left.2 fun e hk hc ↦ hh (mem_image.2 ⟨e, hk, mem_cycle.1 hc⟩)⟩

variable (G) in
theorem cycle_collision {b : Bool} {a : ZMod L} (h : Disjoint K (cycle b a)) :
    ∃ x ∈ 𝓦, ‖x‖ = 1 ∧ ∃ y ∈ 𝓦, ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧
      retain 𝕏 K (density x) = retain 𝕏 K (density y) := by
  obtain ⟨v, hv, vn, ev, w, hw, wn, ew, ho⟩ := signs G b a
  exact collision (test_unitary G b a) (test_mem G b a) h hv hw vn wn ho ev ew

/-- **A size lower bound robust to error.** It applies also to
an adaptive reader whose entire accessible set is fixed in advance. -/
theorem readout_lower (hk : K.card < 2 * L)
    (R : Matrix (RegionConfig 𝕏 K) (RegionConfig 𝕏 K) ℂ → Matrix 𝕐 𝕐 ℂ) :
    ∃ x ∈ 𝓦, ‖x‖ = 1 ∧ 1 / 2 ≤ traceDistance (R (retain 𝕏 K (density x))) (density x) := by
  obtain ⟨_, _, h⟩ := missing_cycle hk
  exact worst_error _ (cycle_collision G h) R

end LGT.QuantumDouble.Cross

end
