/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Distance
import LGTLean.Models.PureGauge.Double.Cross.Coverage
import LGTLean.Net.Visibility.Basis

/-!
# Strong depth obstruction for finite-group quantum doubles

All crosses decode, so the number missed by a forward cone bounds
the squared infidelity. This works uniformly in the group and on
the entire ground space, without choosing a preferred ground state.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Visibility QuantumCircuit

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

variable (L G) in
theorem readouts : Family 𝕏 𝓦 region (fun _ ↦ 0) :=
  fun _ _ hd _ ho _ ↦ exact_detection hd ho

variable [Nontrivial G] {a m : ℕ}
  {v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

variable (L G) in
theorem rank : 1 < Module.finrank ℂ 𝓦 := by
  obtain ⟨x, hx, nx, _, y, hy, ny, _, ho⟩ := signs G false (0 : ZMod L)
  exact rank_of_pair hx hy nx ny ho

/-- On any geometry with a lower bound on the number of missed
crosses, the depth constrains the entire projected norm. -/
theorem missed_weight (c : UnitaryCircuit Γ 𝕏)
    (hc : ∀ d : UnitaryCircuit Γ 𝕏, d.depth = c.depth → ∀ i,
      m ≤ (missed region (cone d.adjoint.layers {i})).card)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    (m : ℝ) ≤ (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  have h := (readouts L G).projection (rank L G) c hc p α he hv
  simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq, sum_const_zero, mul_zero,
    add_zero] using h

/-- **Infidelity at bounded fan-in.** Even if the two-site gates
have unlimited range and arbitrary phases, the overlap tends to
zero if the depth is below the logarithmic scale. -/
theorem fan_weight (h : Fan Γ a) (c : UnitaryCircuit Γ 𝕏)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    ((L - a ^ c.depth : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  rw [← Nat.cast_pow]
  refine missed_weight c (fun d hd i ↦ missed_card ?_) p α he hv
  exact (h.growth d i).trans_eq (by rw [hd])

/-- Finite range gives an independent constraint even at unbounded arity. -/
theorem range_weight (h : RangeBound Γ (linkGeometry L) t) (c : UnitaryCircuit Γ 𝕏)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    ((L - (2 * (t * c.depth) + 1) : ℕ) : ℝ) ^ 2 ≤
      (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  rw [← Nat.cast_pow]
  refine missed_weight c (fun d hd i ↦ missed_ball i ?_) p α he hv
  intro e he'
  exact (h.growth d he').trans_eq (by rw [hd])

end LGT.QuantumDouble.Cross

end
