/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Guarantees
import LGTLean.Models.PureGauge.Double.Forest.Confidence
import LGTLean.Models.PureGauge.Double.Annulus.Energy

/-!
# From noisy success to a deterministic low-energy circuit

Compare a nonadaptive channel of any local dimensions with a new
unitary circuit on the physical links alone. This is a comparison
of attainable probabilities, with no access to the channel output.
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

/-- The footprint of nonadaptive success at any energy threshold.
Every extra bit of confidence trades against one unit of energy. -/
theorem confidence (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    areaCount L (t * d) < 4 * (k + n + 1) := by
  cases h with
  | protocol hc hp hn hF =>
    exact half_bound (hf.trans (hF.trans (low_energy hΓ hc hp hn k)))

/-- A concrete forest achieving the deterministic cutoff at the larger depth. -/
theorem boosted_grid (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    let r := spacing t (overhead 4 d)
    chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k + n :=
  compare_median (spacing_overhead ht 4 d) (by omega) (confidence hΓ h hf)

/-- **Deterministic energy amplification.** Probability at least
`2^(-n-1)` of energy at most `k` implies the existence of a physical
unitary preparation with energy at most `k+n` with certainty.
The new depth is at most `192*d+42`, at the original range. -/
theorem boost (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    Attains 𝕄 𝕏 (ℙ (k + n)) 1 (overhead 4 d) :=
  certain (spacing_pos t (overhead_two _ _)) (within ht (overhead_two _ _) (hasBlocks _ _))
    (boosted_grid ht hΓ h hf)

/-- A median bound becomes a hard cutoff with no loss of energy. -/
theorem median (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : 1 / 2 ≤ F) :
    Attains 𝕄 𝕏 (ℙ k) 1 (192 * d + 42) := by
  have he := boost (n := 0) ht hΓ h (by simpa [one_div] using hf)
  rwa [show overhead 4 d = 192 * d + 42 by unfold overhead; omega] at he

end LGT.QuantumDouble.Forest

end
