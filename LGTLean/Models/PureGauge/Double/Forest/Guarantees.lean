/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Preparation
import LGTLean.Models.PureGauge.Double.Pinned.Cutoff
import LGTLean.Gauge.Lattices.SquareTorusWindings

/-!
# Energy and ground-space weight of the states prepared with a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

Let `q = |G|` and `s = chunks L r ^ 2`, the number of roots. If `encode r` has a circuit of depth
`d` with `w` gates, then a unitary circuit with the same bounds, without additional registers,
prepares from a mixture of product states a state `B` with the following properties.

* Its weight in the ground space of the quantum double is `q ^ (-(s - 1))`.
* Its mean energy is `0` for `s ≤ 1` and `s (1 - 1 / q)` otherwise.
* Its weight at the energy `k` is `q ^ (-s) * C(s, k) * ((q - 1) ^ k + (-1) ^ k (q - 1))` for
  `0 ≤ k ≤ s`.

The Hamiltonian `twoFieldHamiltonian Λ plaq 0 1 1 0` counts violated constraints: it is the sum of
`1 - Q_p` over the plaquettes, `Q_p` the projection onto trivial holonomy, and of `1 - R_v` over the
vertices, `R_v` the average over the gauge transformations at `v`.

The formulas are those of `LGTLean.Models.PureGauge.Double.Pinned.Energy` for pins at the roots.
Circuits for `encode r` are constructed in the files `Blocks` and `Pairs` of this directory.

## Main results

* `LGT.QuantumDouble.Forest.guarantees`: the properties above.
* `LGT.QuantumDouble.Forest.attains`, `LGT.QuantumDouble.Forest.certain`: the weight reached in the
  ground space, and the spectral subspace that contains the state.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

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

local notation "q" => Fintype.card G
local notation "𝓡" => roots L r

/-- For `r ≥ 1` the squared norm of the projection of the state with pins at the roots onto the
ground space is `|G| ^ (-(chunks L r ^ 2 - 1))`. -/
theorem ground_weight (hr : 0 < r) :
    ‖(𝓦).starProjection (ψ 𝓡)‖ ^ 2 = (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1) := by
  rw [Pinned.weight Z2.squareTorus_connected, roots_card hr]

/-- For `r ≥ 1`, if the number `chunks L r ^ 2` of roots is at most `1` or at most `k`, then the
state with pins at the roots lies in the spectral subspace of energies at most `k`. -/
theorem low (hr : 0 < r) (hk : chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k) :
    ψ 𝓡 ∈ spectralSubspace 𝓗 (Set.Iic (k : ℝ)) := by
  apply Pinned.cutoff
  rwa [roots_card hr]

/-- If `encode r` has a circuit of depth `d`, then a unitary circuit of depth at most `d` on a
mixture of product states reaches every weight `F ≤ |G| ^ (-(chunks L r ^ 2 - 1))` in the
ground space. -/
theorem attains (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r))
    {F : ℝ} (hf : F ≤ (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1)) :
    Attains Γ 𝕏 𝓦 F d := by
  obtain ⟨c, hd, _, p, he⟩ := prepare hc
  exact .of_projection (hf.trans_eq (ground_weight hr).symm) Pinned.norm_state c hd p he

/-- Let `encode r` have a circuit of depth `d`. If the number `chunks L r ^ 2` of roots is at
most `1` or at most `k`, then a unitary circuit of depth at most `d` on a mixture of product
states reaches weight `1` in the spectral subspace of energies at most `k`. -/
theorem certain (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r))
    (hk : chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k) :
    Attains Γ 𝕏 (spectralSubspace 𝓗 (Set.Iic (k : ℝ))) 1 d := by
  obtain ⟨c, hd, _, p, he⟩ := prepare hc
  exact .of_unitary le_rfl (low hr hk) Pinned.norm_state c hd p he

/-- **The prepared state.** Let `r ≥ 1`, let `s = chunks L r ^ 2` be the number of roots, and let
`encode r` have a circuit of depth `d` with `w` gates. Then a unitary circuit with these bounds maps
a mixture of product states of trace one to the state `B` with pins at the roots. Its weight in the
ground space is `|G| ^ (-(s - 1))`, its mean energy is `0` if `s ≤ 1` and `s (1 - 1 / |G|)`
otherwise, and for every set `D` of energies `|G| ^ s` times its weight in the spectral subspace of
`D` is the sum of `ways |G| s k` over the integers `0 ≤ k ≤ s` in `D`. -/
theorem guarantees (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r)) :
    let s := chunks L r ^ 2
    ∃ (c : UnitaryCircuit Γ 𝕏) (A : Matrix (ℰ → G) (ℰ → G) ℂ),
      c.depth ≤ d ∧ c.gateCount ≤ w ∧ Crossing.ProductMixture 𝕏 A ∧ A.trace = 1 ∧
        let B := c.op * A * c.opᴴ
        B = ρ 𝓡 ∧
        ((𝓦).starProjectionMatrix * B).trace.re = (q : ℝ)⁻¹ ^ (s - 1) ∧
        (toEuclideanLin.symm 𝓗 * B).trace.re = (if s ≤ 1 then 0 else s * (1 - (q : ℝ)⁻¹)) ∧
        ∀ (D : Set ℝ) [DecidablePred (· ∈ D)],
          (q : ℝ) ^ s * ((spectralSubspace 𝓗 D).starProjectionMatrix * B).trace.re =
            ∑ k ∈ range (s + 1) with ((k : ℕ) : ℝ) ∈ D, (Syndrome.ways q s k : ℝ) := by
  obtain ⟨c, A, hd, hw, hA, ht, he⟩ := output hc
  have hn : (roots L r).Nonempty := by
    rw [← card_pos, roots_card hr]
    unfold chunks
    positivity
  refine ⟨c, A, hd, hw, hA, ht, he, ?_, ?_, ?_⟩
  · rw [he, Pinned.ground Z2.squareTorus_connected, roots_card hr]
  · rw [he, Pinned.expectation Z2.squareTorus_connected, roots_card hr]
  intro D _
  rw [he, ← roots_card hr, Pinned.spectrum Z2.squareTorus_connected hn]

end LGT.QuantumDouble.Forest

end
