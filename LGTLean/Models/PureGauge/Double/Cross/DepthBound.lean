/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Visibility
import LGTLean.Net.Visibility.Dilation.Square
import LGTLean.Net.Visibility.Pairs

/-!
# Depth versus success probability for an arbitrary target sector

Both lower bounds are uniform over separable inputs, arbitrary
nontrivial finite groups and every subspace of the ground sector.
The gates can be nonadaptive quantum channels with unrestricted
local work spaces.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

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
variable [Fintype G] [DecidableEq G] [Nontrivial G] {a m d : ℕ} {F : ℝ}
  {W : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}

private theorem translate (hw : W ≤ 𝓦) (hf : Achieves Γ 𝕏 W F d)
    (hc : Coverage Γ region d ((L - m) ^ 2)) : Constraint L m F := by
  have he (r : 𝒱) : Private 𝕏 𝓦 (region r) 0 :=
    Private.of_scalar fun _ hs _ ho ↦ exact_detection hs ho
  simpa only [sub_zero] using
    hf.square (rank L G) hw (by simp [sq]) hc le_rfl he

private theorem missed_limit (L m : ℕ) [NeZero L] :
    (L - m) ^ 2 ≤ Fintype.card (ZMod L × ZMod L) := by
  rw [Fintype.card_prod, ZMod.card, ← sq]
  exact Nat.pow_le_pow_left (Nat.sub_le ..) _

theorem arity (h : Fan Γ a) (hw : W ≤ 𝓦) (hf : Achieves Γ 𝕏 W F d) :
    Constraint L (a ^ d) F :=
  translate hw hf (size_coverage h (missed_limit ..) fun _ hs ↦ missed_card hs)

theorem radius (h : RangeBound Γ (linkGeometry L) t) (hw : W ≤ 𝓦)
    (hf : Achieves Γ 𝕏 W F d) : Constraint L (2 * (t * d) + 1) F :=
  translate hw hf (range_coverage h (missed_limit ..) fun i _ hs ↦ missed_ball i hs)

/-- Joint bounds for the binary geometry. -/
theorem both (hw : W ≤ 𝓦) (hf : Achieves (couplings (near t)) 𝕏 W F d) :
    Constraint L (2 ^ d) F ∧ Constraint L (2 * (t * d) + 1) F :=
  ⟨arity (fan_couplings _) hw hf, radius (range_couplings fun _ _ h ↦ h) hw hf⟩

/-- Exact preparation forces both cones to span a full coordinate. -/
theorem exact_lower (hw : W ≤ 𝓦) (hf : Achieves (couplings (near t)) 𝕏 W 1 d) :
    Nat.clog 2 L ≤ d ∧ L ≤ 2 * (t * d) + 1 := by
  obtain ⟨ha, hr⟩ := both hw hf
  exact ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 ha.perfect, hr.perfect⟩

end LGT.QuantumDouble.Cross

end
