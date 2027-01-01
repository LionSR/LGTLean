/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Regions

/-!
# Energy lower bounds and spectral tails for noisy preparation

Couplings are one for each vertex and plaquette violation, zero for
the two fields. The Hamiltonian acts before imposing the Gauss law.
All energy statements use the output of the actual protocol.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquarePatch LGT.AbelianDuality LGT.Annulus
open ManyBody.Visibility ManyBody.Visibility.Dilation ManyBody.ThreeRegions
open ManyBody.Syndrome QuantumCircuit

noncomputable section

namespace LGT.QuantumDouble.Annular

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G] {x : ((ZMod L × ZMod L) × Bool) → G}
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] [Nontrivial G] {d t : ℕ} {F : ℝ}
  {W Y : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

variable {B : ((ZMod L × ZMod L) × Bool) → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ]
    Matrix (((ZMod L × ZMod L) × Bool) → G) (((ZMod L × ZMod L) × Bool) → G) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ}

local notation "𝓗" => twoFieldHamiltonian (G := G) (squareTorus L)
  (squareTorusPlaquettes L) 0 1 1 0

/-- Number of tests available at propagation radius `r`. -/
def areaCount (L r : ℕ) := (L / (8 * r + 5)) ^ 2

/-- **Mean and lower-tail energy obstruction.** No aspect of the
bounds depends on the group order, the dimension of the low-energy
space, the ancillas, or the choice of local noise. -/
theorem energy (hΓ : RangeBound Γ (linkGeometry L) t) (h : IsProtocol Γ d Φ)
    (hp : Crossing.ProductMixture B ρ) (ht : ρ.trace = 1) :
    (areaCount L (t * d) : ℝ) / 3 ≤ (toEuclideanLin.symm 𝓗 * Φ ρ).trace.re ∧
      ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      z ^ k * ((spectralSubspace 𝓗 (Set.Iic (k : ℝ))).starProjectionMatrix * Φ ρ).trace.re ≤
        ((2 + z) / 3) ^ areaCount L (t * d) := by
  let s := 2 * (t * d) + 1
  have hh := (checks G (squareTorusPlaquettes L)).channel
    (D := fun i : Tile L (pitch s) ↦ tests (origin i) s)
    (a := 2 / 3) hamiltonian_eq_count h hp ht
    (tests_disjoint le_rfl (Nat.succ_pos _))
    (fun T _ hT ↦ clean_bound le_rfl (Nat.lt_succ_self _) hΓ T hT)
  rw [card_tile, show pitch s = 8 * (t * d) + 5 by unfold pitch s; omega] at hh
  unfold areaCount
  constructor
  · linarith only [hh.1]
  intro k z hz hz'
  rw [show (2 + z) / 3 = (1 - z) * (2 / 3) + z by ring]
  exact hh.2 k z hz hz'

/-- Example with no free parameter. The low-energy space may be
exponentially large. The estimate already decays exponentially
for `k` up to one sixth of the number of tiles. -/
theorem low_energy (hΓ : RangeBound Γ (linkGeometry L) t) (h : IsProtocol Γ d Φ)
    (hp : Crossing.ProductMixture B ρ) (ht : ρ.trace = 1) (k : ℕ) :
    ((spectralSubspace 𝓗 (Set.Iic (k : ℝ))).starProjectionMatrix * Φ ρ).trace.re ≤
      2 ^ k * (5 / 6 : ℝ) ^ areaCount L (t * d) := by
  have he := (energy hΓ h hp ht).2 k (1 / 2) (by norm_num) (by norm_num)
  rw [show (2 + 1 / 2 : ℝ) / 3 = 5 / 6 by norm_num, one_div, inv_pow, inv_mul_le_iff₀
    (by positivity : (0 : ℝ) < 2 ^ k)] at he
  exact he

end LGT.QuantumDouble.Annular

end
