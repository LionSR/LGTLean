/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.DepthBound
import LGTLean.Models.PureGauge.Double.DepthUpper

/-!
# The least depth of the preparation of ground states

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

`Achieves Γ X Y F d` (`ManyBody.Visibility.Dilation.Achieves`) says that a protocol of depth at most
`d`, a circuit of trace-preserving maps on the cells of `Γ` without feedforward and with arbitrary
auxiliary registers, turns some mixture of product states into a state of weight at least `F` in the
subspace `Y`. `Attains Γ X Y F d` (`ManyBody.Visibility.Attains`) is the same for a unitary circuit
on the link registers alone.

Let `G` be a nontrivial finite group, `W ≠ 0` a subspace of the ground space, and `1 / 2 ≤ F ≤ 1`.
Let the gates act on pairs of links with starting points at distance at most `t`, `t ≥ 2`, and let
`d` and `u` be the least depths of a protocol and of a unitary circuit that reach the weight `F` in
`W`. For `L ≥ 4` and

    D = ⌊log₂ min(L, t)⌋ + ⌊(L - 1) / t⌋ + 1    (`LGT.QuantumDouble.depthScale L t`)

one has `D ≤ 9 d`, `d ≤ u` and `u ≤ 6 D + 2`. For gates on arbitrary pairs, `⌊log₂ L⌋ ≤ d + 1`,
`d ≤ u` and `u ≤ 6 ⌊log₂ L⌋ + 8`. The constants do not depend on `G`, `W`, `L`, `t` or `F`.

The lower bounds are those of `LGT.QuantumDouble.Cross.both` for `F ≥ 1 / 2`, and the upper bounds
come from the unitary circuits of `LGTLean.Models.PureGauge.Double.DepthUpper`, which reach weight
one.

## Main results

* `LGT.QuantumDouble.Cross.optimum_depth`: gates of range `t`.
* `LGT.QuantumDouble.Cross.optimum_log`: gates of arbitrary range.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] [Nontrivial G] {a m d : ℕ} {F : ℝ}
  {W : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}

/-- If a protocol of depth `d` with gates on at most two links reaches a weight `F ≥ 1 / 2` in a
subspace of the ground space, then `⌊log₂ L⌋ ≤ d + 1`. -/
theorem log_lower (h : Fan Γ 2) (hw : W ≤ 𝓦)
    (hl : 1 / 2 ≤ F) (hf : Achieves Γ 𝕏 W F d) : Nat.log 2 L ≤ d + 1 := by
  have hc := (arity h hw hf).half hl
  have hx : L < 2 ^ (d + 2) := by rw [pow_add]; omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (NeZero.ne _) hx)

omit [NeZero L] in
/-- For `L ≥ 4` and `t ≥ 2`, the inequalities `2 L < 7 * 2 ^ d` and `2 L < 7 (2 t d + 1)` imply
`depthScale L t ≤ 9 d`. -/
theorem combine (hL : 4 ≤ L) (ht : 2 ≤ t)
    (ha : 2 * L < 7 * (2 ^ d)) (hr : 2 * L < 7 * (2 * (t * d) + 1)) :
    depthScale L t ≤ 9 * d := by
  unfold depthScale
  have hx : min L t < 2 ^ (d + 2) := by rw [pow_add]; omega
  have hh := Nat.log_lt_of_lt_pow' (by omega) hx
  have hd : 0 < d := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at ha
    omega
  have hsmall : (L - 1) / t < L := (Nat.div_lt_iff_lt_mul (by omega)).2
    ((Nat.sub_lt (by omega) one_pos).trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  by_cases h : d < 3
  · have hu : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : d = 1 → L ≤ 6 := by
      rintro rfl
      omega
    omega
  have hy : (L - 1) / t < 7 * d + 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), add_mul, mul_assoc, mul_comm d t]
    omega
  omega

/-- **The least depth up to constant factors, for gates of range `t`.** Let `L ≥ 4`, `t ≥ 2`,
`1 / 2 ≤ F ≤ 1`, and let `W ≠ 0` be a subspace of the ground space of a nontrivial finite group.
With gates on pairs of links at distance at most `t`, the least depth `d` of a protocol and the
least depth `u` of a unitary circuit that reach the weight `F` in `W` exist, and
`depthScale L t ≤ 9 d`, `d ≤ u ≤ 6 * depthScale L t + 2`. -/
theorem optimum_depth (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hL : 4 ≤ L) (ht : 2 ≤ t)
    (hl : 1 / 2 ≤ F) (hF : F ≤ 1) :
    ∃ d u, IsLeast {k | Achieves (couplings (near t)) 𝕏 W F k} d ∧
      IsLeast {k | Attains (couplings (near t)) 𝕏 W F k} u ∧
      depthScale L t ≤ 9 * d ∧ d ≤ u ∧ u ≤ 6 * depthScale L t + 2 := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, hd, _, p, he⟩ := fast_prepare (hasCouplings _) ht (hW hv)
  have hg := Attains.of_unitary hF hv (by simp [norm_smul, hn]) c hd p he
  refine depth_window hg (P := fun d ↦ depthScale L t ≤ 9 * d) fun d hf ↦ ?_
  obtain ⟨ha, hr⟩ := both hW hf
  exact combine hL ht (ha.half hl) (hr.half hl)

/-- Let `1 / 2 ≤ F ≤ 1`, and let `W ≠ 0` be a subspace of the ground space of a nontrivial
finite group. With gates on arbitrary pairs of links, the least depth `d` of a protocol and
the least depth `u` of a unitary circuit that reach the weight `F` in `W` exist, and
`⌊log₂ L⌋ ≤ d + 1`, `d ≤ u ≤ 6 ⌊log₂ L⌋ + 8`. -/
theorem optimum_log (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hl : 1 / 2 ≤ F) (hF : F ≤ 1) :
    ∃ d u, IsLeast {k | Achieves (pairs ℰ) 𝕏 W F k} d ∧
      IsLeast {k | Attains (pairs ℰ) 𝕏 W F k} u ∧
      Nat.log 2 L ≤ d + 1 ∧ d ≤ u ∧ u ≤ 6 * Nat.log 2 L + 8 := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, hd, _, p, he⟩ := log_prepare (hW hv)
  have hg := Attains.of_unitary hF hv (by simp [norm_smul, hn]) c hd p he
  exact depth_window hg (P := fun d ↦ Nat.log 2 L ≤ d + 1) fun _ ↦ log_lower (fan_pairs _) hW hl

end LGT.QuantumDouble.Cross

end
