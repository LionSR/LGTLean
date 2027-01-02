/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Models.PureGauge.Double.LogicalPair
import LGTLean.Models.PureGauge.DoubleDecoder

/-!
# The logical space of the finite-group quantum double

Use the group-element basis of the existing tensor-product model. On decoding,
all tree links are uniform, all other links except the two at the corner are
fixed to the identity, and the corner state is any class function of a commuting
pair. This is a description of the whole subspace in circuit coordinates.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit
open LGT.QuantumDouble.TreeRegisters.Seam

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G]

variable [Fintype G] [DecidableEq G]

/-- The group-element coordinates of the tensor-product state. The only
matter configuration is suppressed. -/
def amplitudes : PureState ℂ G 𝒱 ℰ ≃ₗ[ℂ] ((ℰ → G) → ℂ) :=
  linkAmplitudes 𝒱 ℰ G

omit [Group G] [DecidableEq G] in
theorem amplitudes_repr (ψ : PureState ℂ G 𝒱 ℰ) (p : (𝒱 → Unit) × (ℰ → G)) :
    (pureBasis ℂ G 𝒱 ℰ).repr ψ p = amplitudes ψ p.2 :=
  linkAmplitudes_repr ψ p

theorem ground_iff (ψ : PureState ℂ G 𝒱 ℰ) :
    ψ ∈ quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L) ↔
      IsGround (amplitudes ψ) :=
  ground_iff_wave ψ

/-- Vary only the corner registers. The tree is in a uniform superposition,
with one common scalar normalization left in the input function. -/
def cornerWave (L : ℕ) [NeZero L] (f : G × G → ℂ) (y : ((ZMod L × ZMod L) × Bool) → G) :=
  if background y = pins L (pair y) then f (pair y) else 0

omit [Fintype G] in
theorem cornerWave_flat (f : G × G → ℂ) {g : ℰ → G}
    (h : IsFlat (squareTorusPlaquettes L) g) :
    cornerWave L f (decode g) = f (winding g) := by
  rw [cornerWave, pair_decode h, decode_flat h, ite_eq_left rfl]

omit [Fintype G] in
theorem cornerWave_support {f : G × G → ℂ} (hf : IsLogical f) {g : ℰ → G}
    (h : cornerWave L f (decode g) ≠ 0) : IsFlat (squareTorusPlaquettes L) g := by
  rw [cornerWave] at h
  split at h
  · rename_i he
    exact (flat_iff_decode g).2 ⟨he, hf.support _ h⟩
  · contradiction

omit [Fintype G] in
theorem cornerWave_ground {f : G × G → ℂ} (hf : IsLogical f) :
    IsGround (cornerWave L f ∘ decode) := by
  refine ⟨fun _ ↦ cornerWave_support hf, fun k g ↦ ?_⟩
  simp only [Function.comp_apply]
  by_cases h : IsFlat (squareTorusPlaquettes L) g
  · rw [cornerWave_flat _ ((isFlat_gaugeAct_iff _ _ _).2 h), cornerWave_flat _ h,
      winding_gaugeAct, hf.conjugate]
  · have h' := mt (isFlat_gaugeAct_iff _ k g).1 h
    rw [not_ne_iff.1 (mt (cornerWave_support hf) h'),
      not_ne_iff.1 (mt (cornerWave_support hf) h)]

omit [Fintype G] in
theorem IsGround.encode {v : (ℰ → G) → ℂ} (h : IsGround v) :
    v = cornerWave L (fun i : G × G ↦ v (windingConfig i.1 i.2)) ∘ decode := by
  funext g
  rw [Function.comp_apply]
  by_cases hg : IsFlat (squareTorusPlaquettes L) g
  · rw [cornerWave_flat _ hg, ← gaugeAct_treeGauge hg, h.gauge]
  · rw [not_ne_iff.1 (mt (h.flat g) hg), not_ne_iff.1 (mt (cornerWave_support h.logical) hg)]

end LGT.QuantumDouble.TreeRegisters

end
