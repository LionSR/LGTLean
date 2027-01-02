/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Match

/-!
# Finite-size optima at fixed depth

The median permits half the mass above the threshold. The physical
upper bound puts the entire output below the cutoff. In particular
the bounds also hold for every fixed quantile between one half and one.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility
open ManyBody.Visibility.Dilation LGT.QuantumDouble.Annular

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d w : ℕ} {c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)}

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝓗" => twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) 0 1 1 0
local notation "ψ" => Pinned.state G (squareTorus L)
local notation "ρ" => Pinned.density G (squareTorus L)

variable [Nontrivial G] {n : ℕ} {F : ℝ}
  {Y : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}

local notation "q" => Fintype.card G
local notation "𝕄" => blocks (linkGeometry L) t
local notation "ℙ" => (fun j : ℕ ↦ spectralSubspace 𝓗 (Set.Iic (j : ℝ)))

/-- **Defects versus depth and range.** The best noisy median
cannot be more than an absolute factor below the guaranteed energy
at the same depth, after adding one to both to handle the ground state. -/
theorem optimum_cutoff (ht : 0 < t) (hd : 2 ≤ d) (hf : 1 / 2 ≤ F) (hf' : F ≤ 1) :
    ∃ k u, IsLeast {j | Achieves 𝕄 𝕏 (ℙ j) F d} k ∧
      IsLeast {j | Attains 𝕄 𝕏 (ℙ j) 1 d} u ∧
      areaCount L (t * d) < 4 * (k + 1) ∧ k ≤ u ∧ u ≤ chunks L (spacing t d) ^ 2 := by
  classical
  have ht' := certain (G := G) (L := L) (spacing_pos t hd)
    (within ht hd (hasBlocks _ _)) (.inr le_rfl)
  have lower (j : ℕ) (hj : Attains 𝕄 𝕏 (ℙ j) 1 d) : Achieves 𝕄 𝕏 (ℙ j) F d := by
    obtain ⟨c, hc, A, hp, hn, he⟩ := hj
    exact .of_unitary ⟨c, hc, A, hp, hn, hf'.trans he⟩
  have hu : ∃ j, Attains 𝕄 𝕏 (ℙ j) 1 d := ⟨_, ht'⟩
  have hk : ∃ j, Achieves 𝕄 𝕏 (ℙ j) F d := ⟨_, lower _ ht'⟩
  exact ⟨_, _, ⟨Nat.find_spec hk, fun _ h ↦ Nat.find_min' hk h⟩,
    ⟨Nat.find_spec hu, fun _ h ↦ Nat.find_min' hu h⟩,
    confidence (n := 0) (range_blocks _ _) (Nat.find_spec hk) (by simpa [one_div] using hf),
    Nat.find_min' hk (lower _ (Nat.find_spec hu)), Nat.find_min' hu ht'⟩

/-- Comparing the *depth* optima for a given energy. The noisy circuit
only needs half the mass, while the unitary must succeed with certainty. -/
theorem optimum_median (ht : 0 < t) (k : ℕ) :
    ∃ a b, IsLeast {j | Achieves 𝕄 𝕏 (ℙ k) (1 / 2) j} a ∧
      IsLeast {j | Attains 𝕄 𝕏 (ℙ k) 1 j} b ∧ a ≤ b ∧ b ≤ 192 * a + 42 := by
  classical
  have h₁ : chunks L L = 1 := by
    unfold chunks
    rw [Nat.div_eq_of_lt (Nat.sub_lt (NeZero.pos L) one_pos)]
  have hΓ : HasBlocks 𝕄 (Pair (near 1)) :=
    pairs_of_blocks (hasBlocks _ _) fun _ _ h ↦ h.trans ht
  have hh := certain (k := k) (G := G) (NeZero.pos L) (nearest (NeZero.pos L) hΓ)
    (.inl (by simp [h₁]))
  have lower (j : ℕ) (hj : Attains 𝕄 𝕏 (ℙ k) 1 j) : Achieves 𝕄 𝕏 (ℙ k) (1 / 2) j := by
    obtain ⟨c, hc, A, hp, hn, he⟩ := hj
    exact .of_unitary ⟨c, hc, A, hp, hn, le_trans (by norm_num) he⟩
  have hb : ∃ j, Attains 𝕄 𝕏 (ℙ k) 1 j := ⟨_, hh⟩
  have ha : ∃ j, Achieves 𝕄 𝕏 (ℙ k) (1 / 2) j := ⟨_, lower _ hh⟩
  exact ⟨_, _, ⟨Nat.find_spec ha, fun _ h ↦ Nat.find_min' ha h⟩,
    ⟨Nat.find_spec hb, fun _ h ↦ Nat.find_min' hb h⟩, Nat.find_min' ha (lower _ (Nat.find_spec hb)),
    Nat.find_min' hb (median ht (range_blocks _ _) (Nat.find_spec ha) le_rfl)⟩

end LGT.QuantumDouble.Forest

end
