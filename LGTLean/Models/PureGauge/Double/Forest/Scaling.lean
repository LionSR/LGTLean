/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Median

/-!
# The lowest energy at depth `d` is of the order `(L / (t d)) ^ 2`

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

    L ^ 2 < 9 (k + 1) (8 t d + 5) ^ 2,   k ≤ u,   u (t d) ^ 2 < (9 L + t d) ^ 2.

So both are of the order `(L / (t d)) ^ 2`, up to constants and additive terms of order one. The
constants do not depend on `L`, `G`, `t`, `d` or `F`. This is
`LGT.QuantumDouble.Forest.optimum_cutoff` without rounding.

## Main results

* `LGT.QuantumDouble.Forest.inverse_square`.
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

omit [NeZero L] in
/-- If `⌊L / (8 t d + 5)⌋ ^ 2 < 4 (k + 1)`, then `L ^ 2 < 9 (k + 1) (8 t d + 5) ^ 2`. -/
theorem lower_area (h : areaCount L (t * d) < 4 * (k + 1)) :
    L ^ 2 < 9 * (k + 1) * (8 * (t * d) + 5) ^ 2 := by
  let a := 8 * (t * d) + 5
  let m := L / a
  have hm : m ^ 2 < 4 * (k + 1) := h
  have hu : (m + 1) ^ 2 ≤ 9 * (k + 1) := by
    have hx : 2 * m ≤ m ^ 2 / 2 + 2 := by
      have hh : 4 * m ≤ m ^ 2 + 4 := by nlinarith [sq_nonneg ((m : ℤ) - 2)]
      omega
    rw [add_sq]
    omega
  have he : L < (m + 1) * a :=
    (Nat.div_lt_iff_lt_mul (show 0 < a by unfold a; omega)).1 (Nat.lt_succ_self m)
  have hh := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
  rw [mul_pow] at hh
  exact hh.trans_le (Nat.mul_le_mul_right _ hu)

/-- Let `t ≥ 1` and `d ≥ 2`. If `k ≤ chunks L (spacing t d) ^ 2`, then
`k (t d) ^ 2 < (9 L + t d) ^ 2`. -/
theorem upper_area (ht : 0 < t) (hd : 2 ≤ d) (h : k ≤ chunks L (spacing t d) ^ 2) :
    k * (t * d) ^ 2 < (9 * L + t * d) ^ 2 := by
  refine (Nat.mul_le_mul_right _ h).trans_lt ?_
  rw [← mul_pow]
  apply Nat.pow_lt_pow_left _ (by decide)
  rw [chunks, add_mul, one_mul]
  have hx := (Nat.mul_le_mul_left ((L - 1) / spacing t d) (spacing_scale ht hd))
  rw [mul_left_comm _ 9] at hx
  have h' := Nat.mul_le_mul_left 9 (Nat.div_mul_le_self (L - 1) (spacing t d))
  have := NeZero.pos L
  omega

/-- **The lowest energy at a given depth.** Let `t ≥ 1`, `d ≥ 2` and `1 / 2 ≤ F ≤ 1`, with gates of
diameter at most `t`, and let `G` be a nontrivial finite group. Let `k` be the least number such
that a protocol of depth `d` reaches the weight `F` in the spectral subspace of energies at most
`k`, and `u` the least number such that a unitary circuit of depth `d` reaches the weight `1` in the
one of energies at most `u`. Both exist, and `L ^ 2 < 9 (k + 1) (8 t d + 5) ^ 2`, `k ≤ u`, and
`u (t d) ^ 2 < (9 L + t d) ^ 2`. -/
theorem inverse_square (ht : 0 < t) (hd : 2 ≤ d) (hf : 1 / 2 ≤ F) (hf' : F ≤ 1) :
    ∃ k u, IsLeast {j | Achieves 𝕄 𝕏 (ℙ j) F d} k ∧
      IsLeast {j | Attains 𝕄 𝕏 (ℙ j) 1 d} u ∧
      L ^ 2 < 9 * (k + 1) * (8 * (t * d) + 5) ^ 2 ∧
      k ≤ u ∧ u * (t * d) ^ 2 < (9 * L + t * d) ^ 2 := by
  obtain ⟨k, u, hk, hu, hl, he, hh⟩ := optimum_cutoff (G := G) (L := L) ht hd hf hf'
  exact ⟨k, u, hk, hu, lower_area hl, he, upper_area ht hd hh⟩

end LGT.QuantumDouble.Forest

end
