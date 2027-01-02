/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Regions

/-!
# The energy of states prepared by shallow circuits

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The Hamiltonian `twoFieldHamiltonian Λ plaq 0 1 1 0` counts violated constraints:
it is the sum of `1 - Q_p` over the plaquettes, `Q_p` the projection onto trivial holonomy, and of
`1 - R_v` over the vertices, `R_v` the average over the gauge transformations at `v`. It acts on all
functions of the link configurations, without a constraint of gauge invariance.

Let `G` be a nontrivial finite group, and let `Φ ρ` be the output of a protocol of depth `d` with
gates of diameter at most `t`: a circuit of trace-preserving maps without feedforward
(`IsProtocol Γ d Φ`), applied to a mixture `ρ` of product states with trace one. Put
`A = ⌊L / (8 t d + 5)⌋ ^ 2` (`areaCount L (t * d)`). Then

    Re tr (H Φ(ρ)) ≥ A / 3,
    z ^ k * Re tr (P_{H ≤ k} Φ(ρ)) ≤ ((2 + z) / 3) ^ A   for 0 ≤ z ≤ 1 and k ∈ ℕ,

where `P_{H ≤ k}` is the spectral projection. The torus contains `A` tiles with disjoint sets of
checks, and each set is satisfied with probability at most `2 / 3`, jointly in the sense of
`LGT.QuantumDouble.Annular.clean_bound`. The two bounds follow by
`ManyBody.Syndrome.Checks.channel`.

## Main definitions

* `LGT.QuantumDouble.Annular.areaCount`: the number of tiles.

## Main results

* `LGT.QuantumDouble.Annular.energy`: the two displayed bounds.
* `LGT.QuantumDouble.Annular.low_energy`: the second one for `z = 1 / 2`.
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

/-- The number `⌊L / (8 r + 5)⌋ ^ 2` of square tiles of side `8 r + 5` in the torus. In the
bounds below `r` is the product of the range and the depth of a protocol. -/
def areaCount (L r : ℕ) := (L / (8 * r + 5)) ^ 2

/-- **Lower bounds on the energy.** Let `A = areaCount L (t * d)`. The output of a protocol of
depth `d` and range `t` on a mixture of product states of trace one has mean energy at least
`A / 3`, and its weight `p` in the spectral subspace of energies at most `k` satisfies
`z ^ k * p ≤ ((2 + z) / 3) ^ A` for `0 ≤ z ≤ 1`. -/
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

/-- The output of a protocol of depth `d` and range `t` on a mixture of product states of trace
one has weight at most `2 ^ k * (5 / 6) ^ areaCount L (t * d)` in the spectral subspace of
energies at most `k`. -/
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
