/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Detector
import LGTLean.Models.PureGauge.Double.Cross.Sparse

/-!
# Exact distance at every nontrivial tolerance

A sign test supported on one cycle has norm one and both eigenvalues
on the code. It is maximally far from scalar. Below that cardinality
every compression is exactly scalar.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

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

variable [Nontrivial G] {ε : ℝ}

variable (G) in
/-- The two outcomes have nonzero orthogonal sectors. -/
theorem signs (b : Bool) (a : ZMod L) :
    ∃ v ∈ 𝓦, ‖v‖ = 1 ∧ toEuclideanLin (test G b a) v = v ∧
      ∃ w ∈ 𝓦, ‖w‖ = 1 ∧ toEuclideanLin (test G b a) w = -w ∧ ⟪v, w⟫_ℂ = 0 := by
  have h (s : ℂ) (g : G) (hs : (if g = 1 then (1 : ℂ) else -1) = s) :
      ∃ v ∈ 𝓦, ‖v‖ = 1 ∧ toEuclideanLin (test G b a) v = s • v := by
    have hn := sector_ne b a s g hs
    refine ⟨_, (𝓦).smul_mem (‖sector G b a s‖ : ℂ)⁻¹ (sector_mem G b a s),
      by simp [norm_smul, hn], ?_⟩
    rw [map_smul, sector_eigen, smul_comm]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨v, hv, vn, ev⟩ := h 1 1 (by simp)
  obtain ⟨w, hw, wn, ew⟩ := h (-1) g (by simp [hg])
  rw [one_smul] at ev
  rw [neg_one_smul] at ew
  refine ⟨v, hv, vn, ev, w, hw, wn, ew, ?_⟩
  have he := inner_unitary (test_unitary G b a) v w
  rw [ev, ew, inner_neg_right] at he
  linear_combination -he / 2

variable (G) in
theorem test_fails (b : Bool) (a : ZMod L) (hε : ε < 1) :
    ¬ScalarCompression 𝓦 (test G b a) ε := by
  obtain ⟨v, hv, vn, ev, w, hw, wn, ew, _⟩ := signs G b a
  rintro ⟨z, hz⟩
  have ha := hz v hv v hv
  have hb := hz w hw w hw
  rw [ev, inner_self_eq_norm_sq_to_K, vn] at ha
  rw [ew, inner_neg_right, inner_self_eq_norm_sq_to_K, wn] at hb
  norm_num at ha hb
  have he := (norm_sub_le _ _).trans (add_le_add ha hb)
  rw [sub_sub_sub_cancel_right] at he
  norm_num at he
  linarith

variable (G L) in
/-- **Distance exactly `L`**, including for nonabelian groups and
for every accuracy parameter in `[0,1)`. -/
theorem distance (hε : 0 ≤ ε) (hε' : ε < 1) : detectionDistance 𝕏 𝓦 ε = L := by
  have h : L ∈ failureSizes 𝕏 𝓦 ε :=
    ⟨_, card_cycle false 0, _, test_mem G false 0,
      CStarRing.norm_le_one_of_mem_unitary (test_unitary G false 0), test_fails G _ _ hε'⟩
  refine le_antisymm (Nat.sInf_le h) ?_
  obtain ⟨S, hs, O, hO, _, he⟩ := Nat.sInf_mem (show (failureSizes 𝕏 𝓦 ε).Nonempty from ⟨_, h⟩)
  rw [detectionDistance, ← hs]
  exact le_of_not_gt fun hh ↦ he ((sparse_detection hh hO).mono hε)

end LGT.QuantumDouble.Cross

end
