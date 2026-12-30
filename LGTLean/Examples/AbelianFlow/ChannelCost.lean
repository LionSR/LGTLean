/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ChannelScale
import LGTLean.Examples.AbelianFlow.OptimalPreparation
import LGTLean.Net.Visibility.Blocks

/-!
# Depth envelope across physical unitaries and noisy protocols

For each target inside the band, compare unrestricted nonadaptive
channels with unitaries on the original links. The same physical
construction also controls the number of gates.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {g M ε s F : ℝ} {r n d t a : ℕ}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

theorem range_linkBlocks (L t : ℕ) [NeZero L] :
    RangeBound (linkBlocks L t) (linkGeometry L) t :=
  range_blocks _ _

theorem PreparedWithin.attains {x : 𝓚} (hp : PreparedWithin x t d n ε)
    (hx : x ∈ Y) (hn : ‖x‖ = 1) (hF : F ≤ 1 - ε ^ 2) :
    Attains (linkBlocks L t) 𝕏 Y F d := by
  obtain ⟨y, hy, he, c, hd, _, p, hc⟩ := hp.overlap hn
  refine .of_projection (le_trans ?_ (he.trans (Visibility.overlap hx hn y))) hy c hd p hc
  rcases le_total 0 (1 - ε ^ 2 / 2) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (ε ^ 2)]
  exact (show F ≤ 0 by linarith).trans (sq_nonneg _)

variable [CommGroup G] {u b J h : ℝ}

/-- A finite size statement with the same upper bound on both
optima and the same lower bound on both. The noisy model allows
unbounded ancillary dimensions. -/
theorem HasDressedCode.channel_depth (H : HasDressedCode W u b J h g M)
    (hY : Y ≤ W) (hne : Y ≠ ⊥) (hF : F < 1)
    (ht : min L (44 * dressingRadius (g / 4) M (Real.sqrt (1 - F)) L) ≤ t)
    (ht' : t ≤ L) :
    ∃ d v, IsLeast {k | Achieves (linkBlocks L t) 𝕏 Y F k} d ∧
      IsLeast {k | Attains (linkBlocks L t) 𝕏 Y F k} v ∧
      required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L ∧ d ≤ v ∧ v * t ≤ 34 * L := by
  obtain ⟨x, hx, hn⟩ := Y.exists_mem_ne_zero_of_ne_bot hne
  have hy := Y.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨D, _, hp, hd, _⟩ := H.preparation_upper (hY hy) (Real.sqrt_pos.2 (sub_pos.2 hF)) ht ht'
  have ha := hp.attains hy (by simp [norm_smul, hn])
    (F := F) (by rw [Real.sq_sqrt (sub_nonneg.2 hF.le), sub_sub_cancel])
  obtain ⟨d, v, h₁, h₂, h₃, h₄, h₅⟩ := depth_window ha
    (P := fun d ↦ required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L)
    (fun _ hf ↦ H.minimum_reach hY hf (range_linkBlocks ..))
  exact ⟨d, v, h₁, h₂, h₃, h₄, (Nat.mul_le_mul_right _ h₅).trans hd⟩

end LGT.AbelianFields

end
