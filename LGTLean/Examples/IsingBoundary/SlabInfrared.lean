/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabLayer
import LGTLean.Examples.IsingBoundary.LayerDistance

/-!
# Correlations with a boundary spin at two spatial positions

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function. The correlation with the spin at the
origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

For `0 ≤ w < 1` and `0 < τ < 1`, and for two values `x`, `y` of the first spatial coordinate,
`∑_{x₂, s} (faceResponse s (x, x₂) − faceResponse s (y, x₂))² ≤ L² (1 + τ)²/τ`. The bound does not
depend on the length `N` of the slab. It is the infrared bound for the cycle of layers formed by the
first spatial coordinate.

## Main definitions

* `LGT.Ising.Boundary.faceResponse`: the correlation with the spin at the origin of the free face.

## Main results

* `LGT.Ising.Boundary.slab_infrared`: the bound above.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝕀" => ZMod L × ZMod N

/-- The correlation `⟨σ_{(0,0)} σ_{(p,s)}⟩` of the spin at the origin of the free face, at time `0`,
with the spin at position `p` and time `s`. -/
def faceResponse (L N : ℕ) [NeZero L] [NeZero N] (w τ : ℝ) (s : ZMod N) (p : Fin 2 → ZMod L) :=
  slabPair L N w τ (pt L N 0 0) (pt L N p s)

/-- For `0 ≤ w < 1` and `0 < τ < 1`, the squared distance, over all values of the second spatial
coordinate and of the time, between the correlations `faceResponse` at the first coordinates `x` and
`y` is at most `L² (1 + τ)²/τ`. -/
theorem slab_infrared (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 < τ) (ht' : τ < 1)
    (x y : ZMod L) :
    ∑ i : 𝕀, (faceResponse L N w τ i.2 ![x, i.1] - faceResponse L N w τ i.2 ![y, i.1]) ^ 2 ≤
      (L : ℝ) ^ 2 * ((1 + τ) ^ 2 / τ) := by
  let W := weight (bsrc _) (bdst _) (slabCoupling L N w τ)
  let P (u) := spin {pt L N 0 0} (layerSpins L N u)
  let g (j) (i : 𝕀) := faceResponse L N w τ i.2 ![j, i.1]
  have he : ∑ u, W (layerSpins L N u) = ∑ σ, W σ := Equiv.sum_comp _ _
  have hz : 0 < ∑ u, W (layerSpins L N u) := he.symm ▸ slab_pos hw hw' ht.le ht'
  have hp (u) : P u ^ 2 = 1 := by
    unfold P
    rcases spin_eq {pt L N 0 0} (layerSpins L N u) with h | h <;> rw [h] <;> norm_num
  have hg (j) (i : 𝕀) : g j i * ∑ u, W (layerSpins L N u) =
      ∑ u, P u * ((u j i : ℤ) : ℝ) * W (layerSpins L N u) := by
    rw [he]
    unfold g faceResponse slabPair
    rw [mean_eq, div_mul_cancel₀ _ (slab_pos hw hw' ht.le ht').ne',
      ← Equiv.sum_comp (layerSpins L N)]
    exact sum_congr rfl fun u _ ↦ by
      simp only [P, spin, prod_singleton]
      rfl
  have hc := gradient_correlation ht ht'
    (layerWeight_nonneg hw hw' ht.le ht') (fun u ↦ weight_layers u) hp hz hg
  exact layer_distance (by positivity) hc x y

end LGT.Ising.Boundary
