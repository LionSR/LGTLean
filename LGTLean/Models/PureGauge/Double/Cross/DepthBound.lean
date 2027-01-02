/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Visibility
import LGTLean.Net.Visibility.Dilation.Square
import LGTLean.Net.Visibility.Pairs

/-!
# Lower bounds on the depth of protocols that prepare ground states

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

`Achieves Γ X Y F d` (`ManyBody.Visibility.Dilation.Achieves`) says that a protocol of depth at most
`d`, a circuit of trace-preserving maps on the cells of `Γ` without feedforward and with arbitrary
auxiliary registers, turns some mixture of product states into a state of weight at least `F` in the
subspace `Y`.

Let `G` be a nontrivial finite group and `W` a subspace of the ground space. If the weight `F` is
reached in depth `d`, then

* `(L - a ^ d) ^ 2 ≤ L ^ 2 (1 - F)` if every gate acts on at most `a` links,
* `(L - (2 t d + 1)) ^ 2 ≤ L ^ 2 (1 - F)` if every gate acts on a set of diameter at most `t`,

where negative differences are replaced by `0` (`ManyBody.Visibility.Dilation.Constraint`). For
`F = 1` and gates on pairs at distance at most `t` this gives `⌈log₂ L⌉ ≤ d` and `L ≤ 2 t d + 1`.

The proof counts the crosses, the sets of the links that start in the column or the row of a vertex,
that are disjoint from a light cone. The ground states can be recovered from each of the `L²`
crosses.

## Main results

* `LGT.QuantumDouble.Cross.arity`, `LGT.QuantumDouble.Cross.radius`: the two inequalities.
* `LGT.QuantumDouble.Cross.both`: both for two-site gates of range `t`.
* `LGT.QuantumDouble.Cross.exact_lower`: the case `F = 1`.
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

private theorem translate (hw : W ≤ 𝓦) (hf : Achieves Γ 𝕏 W F d)
    (hc : Coverage Γ region d ((L - m) ^ 2)) : Constraint L m F := by
  have he (r : 𝒱) : Private 𝕏 𝓦 (region r) 0 :=
    Private.of_scalar fun _ hs _ ho ↦ exact_detection hs ho
  simpa only [sub_zero] using
    hf.square (rank L G) hw (by simp [sq]) hc le_rfl he

/-- If every gate acts on at most `a` links, and gates of cost zero on at most one, and a
protocol of depth `d` reaches the weight `F` in a subspace of the ground space, then
`(L - a ^ d) ^ 2 ≤ L ^ 2 (1 - F)`. -/
theorem arity (h : Fan Γ a) (hw : W ≤ 𝓦) (hf : Achieves Γ 𝕏 W F d) :
    Constraint L (a ^ d) F :=
  translate hw hf (size_coverage h (SquareTorus.sq_sub_le_card ..) fun _ hs ↦ missed_card hs)

/-- If every gate acts on a set of diameter at most `t`, and zero for gates of cost zero, and a
protocol of depth `d` reaches the weight `F` in a subspace of the ground space, then
`(L - (2 t d + 1)) ^ 2 ≤ L ^ 2 (1 - F)`. -/
theorem radius (h : RangeBound Γ (linkGeometry L) t) (hw : W ≤ 𝓦)
    (hf : Achieves Γ 𝕏 W F d) : Constraint L (2 * (t * d) + 1) F :=
  translate hw hf (range_coverage h (SquareTorus.sq_sub_le_card ..) fun i _ hs ↦ missed_ball i hs)

/-- For gates on pairs of links at distance at most `t`, the weight `F` reached in depth `d` in a
subspace of the ground space satisfies `(L - 2 ^ d) ^ 2 ≤ L ^ 2 (1 - F)` and
`(L - (2 t d + 1)) ^ 2 ≤ L ^ 2 (1 - F)`. -/
theorem both (hw : W ≤ 𝓦) (hf : Achieves (couplings (near t)) 𝕏 W F d) :
    Constraint L (2 ^ d) F ∧ Constraint L (2 * (t * d) + 1) F :=
  ⟨arity (fan_couplings _) hw hf, radius (range_couplings fun _ _ h ↦ h) hw hf⟩

/-- If a protocol of depth `d` with gates on pairs of links at distance at most `t` reaches
weight `1` in a subspace of the ground space, then `⌈log₂ L⌉ ≤ d` and `L ≤ 2 t d + 1`. -/
theorem exact_lower (hw : W ≤ 𝓦) (hf : Achieves (couplings (near t)) 𝕏 W 1 d) :
    Nat.clog 2 L ≤ d ∧ L ≤ 2 * (t * d) + 1 := by
  obtain ⟨ha, hr⟩ := both hw hf
  exact ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 ha.perfect, hr.perfect⟩

end LGT.QuantumDouble.Cross

end
