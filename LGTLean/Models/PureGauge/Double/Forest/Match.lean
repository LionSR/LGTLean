/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Amplification
import LGTLean.Models.PureGauge.Double.Annulus.Area

/-!
# Comparing shallow protocols with physical unitaries on the code

The conversion has no success threshold. It applies even if the
channel succeeds only with probability exponentially small in area.
The price for changing the exponential base is a factor of order
`√(1 + log |G|)` in depth.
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

/-- At any prescribed depth at least two, the optimum for the full code
lies between two exponentials in the number of propagation cells. -/
theorem window (ht : 0 < t) (hd : 2 ≤ d) :
    Attains 𝕄 𝕏 𝓦 ((q : ℝ)⁻¹ ^ (chunks L (spacing t d) ^ 2 - 1)) d ∧
      ∀ F, Achieves 𝕄 𝕏 𝓦 F d → F ≤ (2 / 3 : ℝ) ^ areaCount L (t * d) :=
  ⟨attains (spacing_pos t hd) (within ht hd (hasBlocks _ _)) le_rfl,
    fun _ ↦ area (range_blocks _ _) le_rfl⟩

/-- The new forest accepts with at least the original probability.
Its gate count is bounded by `budget L t`, independently of depth. -/
theorem match_grid (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hy : Y ≤ 𝓦) (h : Achieves Γ 𝕏 Y F d) :
    let r := spacing t (overhead (2 * radix q) d)
    F ≤ (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1) :=
  (area hΓ hy h).trans (attenuate Fintype.card_pos
    (compare_area (spacing_overhead ht (2 * radix q) d) (by omega)))

/-- **Match any success level on the entire code.** The original
target may be any subspace. The constructed state is in the vacuum
sector after successful projection. -/
theorem match_code (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hy : Y ≤ 𝓦) (h : Achieves Γ 𝕏 Y F d) :
    Attains 𝕄 𝕏 𝓦 F (overhead (2 * radix q) d) :=
  attains (spacing_pos t (overhead_two _ _)) (within ht (overhead_two _ _) (hasBlocks _ _))
    (match_grid ht hΓ hy h)

omit [Nontrivial G] in
theorem full (ht : 0 < t) (hF : F ≤ 1) :
    Attains 𝕄 𝕏 𝓦 F (2 * L + 2) := by
  have hh : chunks L L = 1 := by
    unfold chunks
    rw [Nat.div_eq_of_lt (Nat.sub_lt (NeZero.pos L) one_pos)]
  have hΓ : HasBlocks 𝕄 (Pair (near 1)) :=
    pairs_of_blocks (hasBlocks _ _) fun _ _ h ↦ h.trans ht
  exact attains (NeZero.pos L) (nearest (NeZero.pos L) hΓ) (by simpa [hh] using hF)

/-- Optimal unitary and noisy depths are comparable for *all*
thresholds, with no restriction to order-one fidelity. -/
theorem optimum_code (ht : 0 < t) (hF : F ≤ 1) :
    ∃ a b, IsLeast {j | Achieves 𝕄 𝕏 𝓦 F j} a ∧ IsLeast {j | Attains 𝕄 𝕏 𝓦 F j} b ∧
      a ≤ b ∧ b ≤ overhead (2 * radix q) a := by
  obtain ⟨a, b, ha, hb, _, hab, -⟩ := depth_window (full (G := G) (L := L) ht hF)
    (P := fun _ ↦ True) (fun _ _ ↦ trivial)
  exact ⟨a, b, ha, hb, hab, hb.2 (match_code ht (range_blocks _ _) le_rfl ha.1)⟩

end LGT.QuantumDouble.Forest

end
