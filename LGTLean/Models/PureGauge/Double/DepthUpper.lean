/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairEncoder

/-!
# Logarithmic-depth preparation with binary gates

Take the largest power of two not exceeding the interaction range
or the side length. The construction uses `O(log L + L/t)` layers
and `O(L²)` gates. No extra wires or divisibility assumptions.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters ManyBody.Routing ManyBody.Reversible
open Matrix QuantumCircuit ManyBody LGT.AbelianDuality ManyBody.SpectralFlow.Regional
open LGT.QuantumDouble.TreeRegisters.Seam LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] {k t : ℕ}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- Joint scale for range and fan-in. -/
def depthScale (L t : ℕ) := Nat.log 2 (min L t) + (L - 1) / t + 1

theorem stride (L : ℕ) [NeZero L] (ht : 0 < t) :
    2 ^ Nat.log 2 (min L t) ≤ t :=
  (Nat.pow_log_le_self _ (lt_min (NeZero.pos L) ht).ne').trans (min_le_right _ _)

theorem rounded_depth (L : ℕ) [NeZero L] (ht : 0 < t) :
    pairDepth L (Nat.log 2 (min L t)) + 1 ≤ 6 * depthScale L t + 2 := by
  have hp := NeZero.pos L
  let a := (L - 1) / t + 1
  have ha : L - 1 < t * a := by
    have := Nat.mod_lt (L - 1) ht
    have := Nat.div_add_mod (L - 1) t
    rw [show t * a = t * ((L - 1) / t) + t from Nat.mul_succ _ _]
    omega
  have hb : L - 1 < L * a := (Nat.sub_lt hp one_pos).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm : L - 1 < min L t * a := by
    rcases le_total L t with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (min L t)
  rw [pow_succ] at hx
  have hs : (L - 1) / 2 ^ Nat.log 2 (min L t) < 2 * a := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [mul_comm (2 * a), ← mul_assoc]
    exact hm.trans_le (Nat.mul_le_mul_right _ hx.le)
  unfold pairDepth Chain.depth depthScale
  unfold a at hs
  omega

/-- Simultaneous linear work and interpolating depth. -/
theorem fast_prepare (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t)
    {v : 𝓚} (hv : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit Γ 𝕏, c.depth ≤ 6 * depthScale L t + 2 ∧
      c.gateCount + 3 ≤ 4 * L ^ 2 + 4 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hd, hg, he⟩ := pair_prepare hΓ ht (stride L (by omega)) hv
  have := pairWork_le L (Nat.log 2 (min L t))
  exact ⟨c, hd.trans (rounded_depth L (by omega)), by omega, he⟩

/-- **Logarithmic-depth, linear-work exact preparation** from a
product state for any finite-group quantum double. -/
theorem log_prepare {v : 𝓚} (hv : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕏, c.depth ≤ 6 * Nat.log 2 L + 8 ∧
      c.gateCount + 3 ≤ 4 * L ^ 2 + 4 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hd, h⟩ := fast_prepare (t := max L 2) (hasPairs _) (le_max_right ..) hv
  have hp := NeZero.pos L
  rw [depthScale, min_eq_left (le_max_left ..), Nat.div_eq_of_lt (by omega)] at hd
  exact ⟨c, by omega, h⟩

end LGT.QuantumDouble

end
