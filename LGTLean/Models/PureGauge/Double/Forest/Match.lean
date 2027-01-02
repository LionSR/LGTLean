/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Amplification
import LGTLean.Models.PureGauge.Double.Annulus.Area

/-!
# Protocols and unitary circuits with the same weight in the ground space

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`. Here `G` is nontrivial,
and `q = |G|`.

`Achieves Γ X Y F d` (`ManyBody.Visibility.Dilation.Achieves`) says that a protocol of depth at most
`d`, a circuit of trace-preserving maps on the cells of `Γ` without feedforward and with arbitrary
auxiliary registers, turns some mixture of product states into a state of weight at least `F` in the
subspace `Y`. `Attains Γ X Y F d` (`ManyBody.Visibility.Attains`) is the same for a unitary circuit
on the link registers alone.

Let the cells of `Γ` have diameter at most `t`, `t ≥ 1`. If a protocol of depth `d` reaches the
weight `F` in some subspace of the ground space, then a unitary circuit of depth
`2 (2 m (24 d + 5) + 1)`, whose gates act on sets of links of diameter at most `t`, reaches the
weight `F` in the ground space, where `m = ⌊√(2 ⌈log₂ q⌉)⌋ + 1`. There is no condition on `F`, which
may be exponentially small in the area. So the least depths `a` of a protocol and `b` of a unitary
circuit that reach the weight `F` in the ground space satisfy `a ≤ b ≤ 2 (2 m (24 a + 5) + 1)`,
where `m` is of the order `√(1 + log q)`.

The weight `F` of the protocol is at most `(2 / 3) ^ n` for the number `n` of tiles of side
`8 t d + 5` (`LGT.QuantumDouble.Annular.area`). The state prepared with a forest has the weight
`q ^ (-(s - 1))`, where `s` is the number of rectangles, and at the larger depth
`m ^ 2 (s - 1) ≤ n`.

## Main results

* `LGT.QuantumDouble.Forest.window`: bounds from both sides for the largest weight at a given depth.
* `LGT.QuantumDouble.Forest.match_code`: the circuit.
* `LGT.QuantumDouble.Forest.optimum_code`: the least depths.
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

/-- Let `t ≥ 1` and `d ≥ 2`, and let all sets of links of diameter at most `t` be allowed as
gates. A unitary circuit of depth `d` reaches the weight `|G| ^ (-(s - 1))` in the ground
space, where `s = chunks L (spacing t d) ^ 2`, and every weight reached by a protocol of
depth `d` is at most `(2 / 3) ^ areaCount L (t * d)`. -/
theorem window (ht : 0 < t) (hd : 2 ≤ d) :
    Attains 𝕄 𝕏 𝓦 ((q : ℝ)⁻¹ ^ (chunks L (spacing t d) ^ 2 - 1)) d ∧
      ∀ F, Achieves 𝕄 𝕏 𝓦 F d → F ≤ (2 / 3 : ℝ) ^ areaCount L (t * d) :=
  ⟨attains (spacing_pos t hd) (within ht hd (hasBlocks _ _)) le_rfl,
    fun _ ↦ area (range_blocks _ _) le_rfl⟩

/-- Let `t ≥ 1`. If a protocol of depth `d` with gates of diameter at most `t` reaches the
weight `F` in a subspace of the ground space, then `F ≤ |G| ^ (-(s - 1))`, where `s` is the
number of rectangles for circuits of depth `overhead (2 * radix |G|) d` and range `t`. -/
theorem match_grid (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hy : Y ≤ 𝓦) (h : Achieves Γ 𝕏 Y F d) :
    let r := spacing t (overhead (2 * radix q) d)
    F ≤ (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1) :=
  (area hΓ hy h).trans (attenuate Fintype.card_pos
    (compare_area (spacing_overhead ht (2 * radix q) d) (by omega)))

/-- **The same weight with a unitary circuit.** Let `t ≥ 1`. If a protocol of depth `d` with
gates of diameter at most `t` reaches the weight `F` in a subspace of the ground space, then
a unitary circuit on the links with gates of diameter at most `t`, of depth
`overhead (2 * radix |G|) d`, reaches the weight `F` in the ground space. -/
theorem match_code (ht : 0 < t) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hy : Y ≤ 𝓦) (h : Achieves Γ 𝕏 Y F d) :
    Attains 𝕄 𝕏 𝓦 F (overhead (2 * radix q) d) :=
  attains (spacing_pos t (overhead_two _ _)) (within ht (overhead_two _ _) (hasBlocks _ _))
    (match_grid ht hΓ hy h)

omit [Nontrivial G] in
/-- For `t ≥ 1` a unitary circuit of depth `2 L + 2` with gates of diameter at most `t` reaches
every weight `F ≤ 1` in the ground space. -/
theorem full (ht : 0 < t) (hF : F ≤ 1) :
    Attains 𝕄 𝕏 𝓦 F (2 * L + 2) := by
  have hh : chunks L L = 1 := by
    unfold chunks
    rw [Nat.div_eq_of_lt (Nat.sub_lt (NeZero.pos L) one_pos)]
  have hΓ : HasBlocks 𝕄 (Pair (near 1)) :=
    pairs_of_blocks (hasBlocks _ _) fun _ _ h ↦ h.trans ht
  exact attains (NeZero.pos L) (nearest (NeZero.pos L) hΓ) (by simpa [hh] using hF)

/-- Let `t ≥ 1` and `F ≤ 1`, and let all sets of links of diameter at most `t` be allowed as
gates. The least depth `a` of a protocol and the least depth `b` of a unitary circuit that
reach the weight `F` in the ground space exist, and `a ≤ b ≤ overhead (2 * radix |G|) a`. -/
theorem optimum_code (ht : 0 < t) (hF : F ≤ 1) :
    ∃ a b, IsLeast {j | Achieves 𝕄 𝕏 𝓦 F j} a ∧ IsLeast {j | Attains 𝕄 𝕏 𝓦 F j} b ∧
      a ≤ b ∧ b ≤ overhead (2 * radix q) a := by
  obtain ⟨a, b, ha, hb, _, hab, -⟩ := depth_window (full (G := G) (L := L) ht hF)
    (P := fun _ ↦ True) (fun _ _ ↦ trivial)
  exact ⟨a, b, ha, hb, hab, hb.2 (match_code ht (range_blocks _ _) le_rfl ha.1)⟩

end LGT.QuantumDouble.Forest

end
