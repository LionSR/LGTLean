/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Guarantees
import LGTLean.Models.PureGauge.Double.Forest.Confidence
import LGTLean.Models.PureGauge.Double.Annulus.Energy

/-!
# From low energy with small probability to low energy with certainty

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The Hamiltonian `twoFieldHamiltonian Λ plaq 0 1 1 0` counts violated constraints:
it is the sum of `1 - Q_p` over the plaquettes, `Q_p` the projection onto trivial holonomy, and of
`1 - R_v` over the vertices, `R_v` the average over the gauge transformations at `v`. Here `G` is a
nontrivial finite group.

`Achieves Γ X Y F d` (`ManyBody.Visibility.Dilation.Achieves`) says that a protocol of depth at most
`d`, a circuit of trace-preserving maps on the cells of `Γ` without feedforward and with arbitrary
auxiliary registers, turns some mixture of product states into a state of weight at least `F` in the
subspace `Y`. `Attains Γ X Y F d` (`ManyBody.Visibility.Attains`) is the same for a unitary circuit
on the link registers alone.

Let the cells of `Γ` have diameter at most `t`, `t ≥ 1`. If a protocol of depth `d` gives an energy
at most `k` with probability at least `2 ^ (-(n + 1))`, then a unitary circuit of depth
`192 d + 42`, whose gates act on sets of links of diameter at most `t`, prepares from product states
a state in the spectral subspace of energies at most `k + n`. For probability `1 / 2` one has
`n = 0`. The statement compares what can be prepared; the circuit does not use the output of the
protocol.

By `LGT.QuantumDouble.Annular.low_energy` the hypothesis bounds the number of tiles of side
`8 t d + 5` by `4 (k + n + 1)`. At the larger depth a forest with at most `k + n` rectangles, or
with a single one, can be used, and the energy of the state prepared with it is at most the number
of rectangles, and zero for a single one.

## Main results

* `LGT.QuantumDouble.Forest.confidence`: the bound on the number of tiles.
* `LGT.QuantumDouble.Forest.boost`: the circuit.
* `LGT.QuantumDouble.Forest.median`: the case of probability `1 / 2`.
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

/-- If a protocol of depth `d` and range `t` reaches a weight `F ≥ 2 ^ (-(n + 1))` in the spectral
subspace of energies at most `k`, then `areaCount L (t * d) < 4 (k + n + 1)`. -/
theorem confidence (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    areaCount L (t * d) < 4 * (k + n + 1) := by
  cases h with
  | protocol hc hp hn hF =>
    exact half_bound (hf.trans (hF.trans (low_energy hΓ hc hp hn k)))

/-- Under the hypotheses of `confidence` and `t ≥ 1`, the number of rectangles for circuits of depth
`overhead 4 d` and range `t` is at most `1` or at most `k + n`. -/
theorem boosted_grid (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    let r := spacing t (overhead 4 d)
    chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k + n :=
  compare_median (spacing_overhead ht 4 d) (by omega) (confidence hΓ h hf)

/-- **Low energy with certainty.** Let `t ≥ 1`. If a protocol of depth `d` with gates of diameter at
most `t` reaches a weight `F ≥ 2 ^ (-(n + 1))` in the spectral subspace of energies at most `k`,
then a unitary circuit on the links with gates of diameter at most `t`, of depth
`overhead 4 d = 192 d + 42`, reaches weight `1` in the spectral subspace of energies at most
`k + n`. -/
theorem boost (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ F) :
    Attains 𝕄 𝕏 (ℙ (k + n)) 1 (overhead 4 d) :=
  certain (spacing_pos t (overhead_two _ _)) (within ht (overhead_two _ _) (hasBlocks _ _))
    (boosted_grid ht hΓ h hf)

/-- Let `t ≥ 1`. If a protocol of depth `d` with gates of diameter at most `t` reaches a weight
`F ≥ 1 / 2` in the spectral subspace of energies at most `k`, then a unitary circuit on the
links with gates of diameter at most `t`, of depth `192 d + 42`, reaches weight `1` in the
same subspace. -/
theorem median (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (h : Achieves Γ 𝕏 (ℙ k) F d) (hf : 1 / 2 ≤ F) :
    Attains 𝕄 𝕏 (ℙ k) 1 (192 * d + 42) := by
  have he := boost (n := 0) ht hΓ h (by simpa [one_div] using hf)
  rwa [show overhead 4 d = 192 * d + 42 by unfold overhead; omega] at he

end LGT.QuantumDouble.Forest

end
