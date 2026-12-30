/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Square

/-!
# Area suppression for arbitrary finite-group quantum doubles

The exponent counts whole tiles, with no prefactor depending on the
group, the target rank, or the ancillary dimensions. The local version
also applies to rejecting states with too few defects.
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

/-- **Local version.** It suffices to impose the checks on any
specified subfamily of the grid. -/
theorem tiles {I : Type*} [Fintype I] (a : I → Tile L w) (ha : Function.Injective a)
    (hw : pitch s ≤ w) (hs : 2 * (t * d) < s) (hΓ : RangeBound Γ (linkGeometry L) t)
    (hg : ∀ i, ∀ z ∈ W, Good (origin (a i)) s z.ofLp)
    (hy : Y ≤ W) (h : Achieves Γ 𝕏 Y F d) :
    F ≤ (2 / 3 : ℝ) ^ Fintype.card I := by
  exact patch_bound (A := fun i ↦ box (origin (a i)) s) hΓ hy
    (fun i ↦ patch (fits hw (by omega) (a i)) hs (hg i))
    (fun _ _ hij ↦ disjoint hw hs (ha.ne hij)) h

/-- **Area law for the success probability of shallow preparation.**
Here success means weight on any target contained in the full double
code, before any conditioning. The inputs may be separable mixtures
and the depth-`d` protocol may use arbitrary local quantum channels of
diameter at most `t` with no classical feedforward. -/
theorem area (hΓ : RangeBound Γ (linkGeometry L) t) (hy : Y ≤ 𝓦)
    (h : Achieves Γ 𝕏 Y F d) :
    F ≤ (2 / 3 : ℝ) ^ ((L / (8 * (t * d) + 5)) ^ 2) := by
  let s := 2 * (t * d) + 1
  have hn := tiles (s := s) (w := pitch s) id Function.injective_id le_rfl
    (Nat.lt_succ_self _) hΓ (fun _ _ hz ↦ good hz _ _) hy h
  rwa [card_tile, show pitch s = 8 * (t * d) + 5 by unfold pitch s; omega] at hn

/-- Integer tradeoff with no logarithm or rounding in the threshold. -/
theorem width (hΓ : RangeBound Γ (linkGeometry L) t) (hy : Y ≤ 𝓦)
    (h : Achieves Γ 𝕏 Y F d) (hf : (2 / 3 : ℝ) ^ (n ^ 2) < F) :
    L < n * (8 * (t * d) + 5) := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).1
  by_contra! he
  exact hf.not_ge ((area hΓ hy h).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left he 2)))

end LGT.QuantumDouble.Annular

end
