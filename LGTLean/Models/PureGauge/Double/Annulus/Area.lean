/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Square

/-!
# Shallow circuits reach the ground space with probability exponentially small in the area

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

The proposition `Achieves Γ X Y F d` says that some protocol of depth at most `d`, a circuit of
trace-preserving local maps on the cells of the geometry `Γ` without feedforward of measurement
outcomes and with arbitrary finite input registers, applied to a mixture of product states of trace
one, gives a state of weight at least `F` in the subspace `Y`. Assume that the cells of `Γ` have
diameter at most `t` in the `ℓ¹` distance of the torus, and diameter zero if they have cost zero
(`RangeBound Γ (linkGeometry L) t`), that `G` is nontrivial, and that `Y` is contained in the ground
space. Then

    F ≤ (2 / 3) ^ (⌊L / (8 t d + 5)⌋ ^ 2).

The bound does not depend on `G`, on `Y`, or on the dimensions of the auxiliary registers.

The torus contains `⌊L / (8 t d + 5)⌋ ^ 2` tiles such that each contains a patch
(`LGT.QuantumDouble.Annular.patch`) and the neighborhoods of radius `t d` of the patches are
disjoint. By `ManyBody.ThreeRegions.patch_bound` each patch contributes a factor `2 / 3`.

## Main results

* `LGT.QuantumDouble.Annular.tiles`: the bound `(2 / 3) ^ n` from the constraints on `n` tiles only.
* `LGT.QuantumDouble.Annular.area`: the bound for the ground space.
* `LGT.QuantumDouble.Annular.width`: the resulting upper bound on `L`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquarePatch LGT.AbelianDuality LGT.Annulus
open ManyBody.Visibility ManyBody.Visibility.Dilation ManyBody.ThreeRegions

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

/-- Let `G` be nontrivial. Divide the torus into tiles of side `w ≥ 4 s + 1`, and let `a i`,
`i ∈ I`, be distinct tiles. If `2 t d < s` and the vectors of `W` satisfy the constraints `Good` on
the square at each `a i`, then a protocol of depth `d` and range `t` has weight at most
`(2 / 3) ^ |I|` in every subspace of `W`. -/
theorem tiles {I : Type*} [Fintype I] (a : I → Tile L w) (ha : Function.Injective a)
    (hw : pitch s ≤ w) (hs : 2 * (t * d) < s) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hg : ∀ i, ∀ z ∈ W, Good (origin (a i)) s z.ofLp)
    (hy : Y ≤ W) (h : Achieves Γ 𝕏 Y F d) :
    F ≤ (2 / 3 : ℝ) ^ Fintype.card I := by
  exact patch_bound (A := fun i ↦ box (origin (a i)) s) hΓ hy
    (fun i ↦ patch (fits hw (by omega) (a i)) hs (hg i))
    (fun _ _ hij ↦ disjoint hw hs (ha.ne hij)) h

/-- **Area law for shallow preparation.** A protocol of depth `d` with gates of diameter at most
`t`, applied to a mixture of product states, has weight at most
`(2 / 3) ^ (⌊L / (8 t d + 5)⌋ ^ 2)` in every subspace of the ground space of the quantum
double of a nontrivial finite group. The protocol consists of trace-preserving maps and uses
no feedforward of outcomes. -/
theorem area (hΓ : RangeBound Γ (linkGeometry L) t) (hy : Y ≤ 𝓦)
    (h : Achieves Γ 𝕏 Y F d) :
    F ≤ (2 / 3 : ℝ) ^ ((L / (8 * (t * d) + 5)) ^ 2) := by
  let s := 2 * (t * d) + 1
  have hn := tiles (s := s) (w := pitch s) id Function.injective_id le_rfl
    (Nat.lt_succ_self _) hΓ (fun _ _ hz ↦ good hz _ _) hy h
  rwa [card_tile, show pitch s = 8 * (t * d) + 5 by unfold pitch s; omega] at hn

/-- If a protocol of depth `d` and range `t` reaches weight `F > (2 / 3) ^ (n ^ 2)` in a
subspace of the ground space, then `L < n * (8 t d + 5)`. -/
theorem width (hΓ : RangeBound Γ (linkGeometry L) t) (hy : Y ≤ 𝓦)
    (h : Achieves Γ 𝕏 Y F d) (hf : (2 / 3 : ℝ) ^ (n ^ 2) < F) :
    L < n * (8 * (t * d) + 5) := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).1
  by_contra! he
  exact hf.not_ge ((area hΓ hy h).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left he 2)))

end LGT.QuantumDouble.Annular

end
