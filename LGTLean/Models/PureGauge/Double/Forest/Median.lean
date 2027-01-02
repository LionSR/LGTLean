/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Match

/-!
# The lowest energy reached at a given depth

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
on the link registers alone. The cells of `Γ` are all nonempty sets of links of diameter at most
`t`, `t ≥ 1`.

Let `1 / 2 ≤ F ≤ 1` and `d ≥ 2`. Let `k` be the least number such that a protocol of depth `d` gives
an energy at most `k` with probability at least `F`, and `u` the least number such that a unitary
circuit of depth `d` gives an energy at most `u` with certainty. Then

    ⌊L / (8 t d + 5)⌋ ^ 2 < 4 (k + 1),   k ≤ u ≤ chunks L r ^ 2,

where `chunks L r = (L - 1) / r + 1`, rounded down in the quotient, and `r = spacing t d` is the
side of the rectangles for which `LGT.QuantumDouble.Forest.within` gives a circuit of depth `d`:
`r = max 1 (⌊d / 2⌋ - 1)` for `t = 1`, and `r = ⌊t / 2⌋ ⌊d / 2⌋` for `t ≥ 2`. Conversely, for a
fixed energy bound `k` the least depth `a` for probability `1 / 2` and the least depth `b` for
certainty satisfy `a ≤ b ≤ 192 a + 42`.

## Main results

* `LGT.QuantumDouble.Forest.optimum_cutoff`: the least energies at a given depth.
* `LGT.QuantumDouble.Forest.optimum_median`: the least depths for a given energy.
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

/-- Let `t ≥ 1`, `d ≥ 2` and `1 / 2 ≤ F ≤ 1`, with gates of diameter at most `t`. There are a
least `k` such that a protocol of depth `d` reaches the weight `F` in the spectral subspace
of energies at most `k`, and a least `u` such that a unitary circuit of depth `d` reaches
the weight `1` in the one of energies at most `u`. They satisfy
`areaCount L (t * d) < 4 (k + 1)` and `k ≤ u ≤ chunks L (spacing t d) ^ 2`. -/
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

/-- Let `t ≥ 1`, with gates of diameter at most `t`. For every `k` there are a least depth `a`
at which a protocol reaches the weight `1 / 2` in the spectral subspace of energies at most
`k`, and a least depth `b` at which a unitary circuit reaches the weight `1`, and
`a ≤ b ≤ 192 a + 42`. -/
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
