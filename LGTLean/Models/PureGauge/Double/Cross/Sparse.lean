/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Decode
import LGTLean.Net.Readout.Detection

/-!
# Geometric and sparse erasures in all finite-group quantum doubles

A surviving cross is sufficient. The erased set can have any number
of components or local cycles. Fewer than `L` erased links always
leave such a cross.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Registers
open ManyBody.SpectralFlow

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
local notation "𝒜" => RegionConfig 𝕏 (tips r)
local notation "𝒝" => ComplConfig 𝕏 (tips r)
local notation "𝒆" => cutEquiv 𝕏 (tips r)

variable [Fintype G] [DecidableEq G]
  {U : Matrix (((ZMod L × ZMod L) × Bool) → G) (((ZMod L × ZMod L) × Bool) → G) ℂ}

variable {D : Finset ((ZMod L × ZMod L) × Bool)}

theorem avoiding (hd : D.card < L) : ∃ r, Disjoint D (region r) := by
  have miss (f : ℰ → ZMod L) : ∃ x, x ∉ D.image f := by
    by_contra! hh
    have he : D.image f = univ := eq_univ_of_forall hh
    have hs : (D.image f).card ≤ D.card := card_image_le
    rw [he, card_univ, ZMod.card] at hs
    exact hd.not_ge hs
  obtain ⟨x, hx⟩ := miss (fun e ↦ e.1.1)
  obtain ⟨y, hy⟩ := miss (fun e ↦ e.1.2)
  refine ⟨(x, y), disjoint_left.2 fun e he h ↦ ?_⟩
  rcases mem_region.1 h with h | h
  · exact hx (mem_image.2 ⟨e, he, h⟩)
  · exact hy (mem_image.2 ⟨e, he, h⟩)

theorem exact_detection (hr : Disjoint D (region r))
    {O : Matrix 𝕐 𝕐 ℂ} (hO : O ∈ supportedOperators 𝕏 D) :
    ScalarCompression 𝓦 O 0 := by
  obtain ⟨U, hU⟩ := exists_extract G r
  exact hU.exposes.detection hO hr

theorem sparse_detection (hd : D.card < L)
    {O : Matrix 𝕐 𝕐 ℂ} (hO : O ∈ supportedOperators 𝕏 D) :
    ScalarCompression 𝓦 O 0 := by
  obtain ⟨_, hr⟩ := avoiding hd
  exact exact_detection hr hO

variable (G) in
/-- The selected reader does not depend on the encoded state. Its
location can be chosen after learning the positions of erased sites. -/
theorem sparse_recovery (hd : D.card < L) :
    ∃ r, Disjoint D (region r) ∧
      ∃ R : Matrix (RegionConfig 𝕏 (region r)) (RegionConfig 𝕏 (region r)) ℂ →ₗ[ℂ]
          Matrix 𝕐 𝕐 ℂ, IsChannel R ∧
        ∀ {A : Type} (ρ : Matrix (A × 𝕐) (A × 𝕐) ℂ), ρ.IsHermitian →
          (∀ a y, WithLp.toLp 2 (fun x ↦ ρ (a, x) y) ∈ 𝓦) →
          idTensorMap R (idTensorMap (retain 𝕏 (region r)) ρ) = ρ := by
  obtain ⟨r, hr⟩ := avoiding hd
  obtain ⟨U, h⟩ := exists_extract G r
  exact ⟨r, hr, _, h.recovery⟩

end LGT.QuantumDouble.Cross

end
