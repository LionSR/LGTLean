/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.DepthBound
import LGTLean.Models.PureGauge.Double.DepthUpper

/-!
# Matching depth laws at fixed nonzero weight

For weight at least one half the bounds below are absolute. The
necessity argument counts recoverable crosses and applies to every
separable input, even for nonadaptive channels and changing local
register dimensions. The two optima are channel depth and unitary
depth on the physical registers. The matching upper bound comes from the reversible
parallel scan and prepares with weight one.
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

/-- Log depth is necessary already for half the mass in the code. -/
theorem log_lower (h : Fan Γ 2) (hw : W ≤ 𝓦)
    (hl : 1 / 2 ≤ F) (hf : Achieves Γ 𝕏 W F d) : Nat.log 2 L ≤ d + 1 := by
  have hc := (arity h hw hf).half hl
  have hx : L < 2 ^ (d + 2) := by rw [pow_add]; omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (NeZero.ne _) hx)

omit [NeZero L] in
theorem combine (hL : 4 ≤ L) (ht : 2 ≤ t)
    (ha : 2 * L < 7 * (2 ^ d)) (hr : 2 * L < 7 * (2 * (t * d) + 1)) :
    depthScale L t ≤ 9 * d := by
  unfold depthScale
  have hx : min L t < 2 ^ (d + 2) := by rw [pow_add]; omega
  have hh := Nat.log_lt_of_lt_pow' (by omega) hx
  have hd : 0 < d := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at ha
    omega
  have hsmall : (L - 1) / t < L := (Nat.div_lt_iff_lt_mul (by omega)).2
    ((Nat.sub_lt (by omega) one_pos).trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  by_cases h : d < 3
  · have hu : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : d = 1 → L ≤ 6 := by
      rintro rfl
      omega
    omega
  have hy : (L - 1) / t < 7 * d + 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), add_mul, mul_assoc, mul_comm d t]
    omega
  omega

/-- **Optimal depth up to constants, uniformly in the interaction
range**. The target may be any single ground state, a degenerate
subspace, or the full code. -/
theorem optimum_depth (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hL : 4 ≤ L) (ht : 2 ≤ t)
    (hl : 1 / 2 ≤ F) (hF : F ≤ 1) :
    ∃ d u, IsLeast {k | Achieves (couplings (near t)) 𝕏 W F k} d ∧
      IsLeast {k | Attains (couplings (near t)) 𝕏 W F k} u ∧
      depthScale L t ≤ 9 * d ∧ d ≤ u ∧ u ≤ 6 * depthScale L t + 2 := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, hd, _, p, he⟩ := fast_prepare (hasCouplings _) ht (hW hv)
  have hg := Attains.of_unitary hF hv (by simp [norm_smul, hn]) c hd p he
  refine depth_window hg (P := fun d ↦ depthScale L t ≤ 9 * d) fun d hf ↦ ?_
  obtain ⟨ha, hr⟩ := both hW hf
  exact combine hL ht (ha.half hl) (hr.half hl)

/-- Unlimited-range binary gates. The lower bound loses just one
layer relative to the floor logarithm even for approximate preparation. -/
theorem optimum_log (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hl : 1 / 2 ≤ F) (hF : F ≤ 1) :
    ∃ d u, IsLeast {k | Achieves (pairs ℰ) 𝕏 W F k} d ∧
      IsLeast {k | Attains (pairs ℰ) 𝕏 W F k} u ∧
      Nat.log 2 L ≤ d + 1 ∧ d ≤ u ∧ u ≤ 6 * Nat.log 2 L + 8 := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, hd, _, p, he⟩ := log_prepare (hW hv)
  have hg := Attains.of_unitary hF hv (by simp [norm_smul, hn]) c hd p he
  exact depth_window hg (P := fun d ↦ Nat.log 2 L ≤ d + 1) fun _ ↦ log_lower (fan_pairs _) hW hl

end LGT.QuantumDouble.Cross

end
