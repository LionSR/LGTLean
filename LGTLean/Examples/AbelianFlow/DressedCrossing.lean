/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopSymmetries

/-!
# Crossing symmetries of a band at many links

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`. A vector `u` is pinned on a set `D` of links (`Pinned X D u`) if
`P u = u` for a projection `P` supported in `D` such that, for every operator `A` supported in `S`,
`P A P = Y P` with some `Y` supported in `S \ D`. This holds if `u` is a product of a vector on `D`
and one on the complement.

Let `o` run over links of the torus, and consider the balls of radius `r ≥ testRadius (g / 4) M`
about them. At every `o` there are two unitaries commuting with the projection onto `W`, with a
commutation phase `z`, `|1 - z| ≥ 1`, which are within `1 / 32` of contractions whose supports
intersect only inside this ball (`HasDressedCode.loop_symmetries`). If for `n` balls the links have
pairwise distances, in both coordinates, of order `log n`, then the symmetries at one ball nearly
commute with all operators in the others (`ManyBody.Crossing.HasCrossings`). A state that is pinned
on all these balls therefore has small overlap with `W`.

In quantitative form, let `S` be a set of links and `n` a number with `p n ≤ x`,
`p = ⌊log (1 + x)⌋ + 1`, and `|S| ≥ n p L · packingCost (g / 4) M r`. If the unit vector `u` is
pinned on the ball of radius `r` about every `o ∈ S`, then for every unit vector `v ∈ W`

    |⟨u, v⟩| ^ 2 ≤ |G| ^ 2 (127 / 128) ^ (2 n).

The balls about the links of `S` may overlap; among them `n` are selected that are separated in both
coordinates.

## Main definitions

* `LGT.AbelianFields.testPitch`, `LGT.AbelianFields.packingCost`: the required separation divided by
  the filter index `p`, and the number of links per selected ball divided by `p L`.

## Main results

* `LGT.AbelianFields.HasDressedCode.crossings`: the symmetries at separated balls.
* `LGT.AbelianFields.HasDressedCode.pinned`: the bound on the overlap.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality Crossing

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M s x : ℝ} {p r n t : ℕ} {I : Finset (TorusLink L L)}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- The number `6 (r + ballStep s 8 2 M r)`. Multiplied by the filter index, it is the required
distance in each coordinate between the centres of two balls of radius `r`. -/
def testPitch (s M : ℝ) (r : ℕ) := pitch r (ballStep s 8 2 M r)

theorem testPitch_pos (s M : ℝ) (r : ℕ) : 0 < testPitch s M r := by
  have := ballStep_pos s 8 2 M r
  unfold testPitch pitch
  omega

variable [Nontrivial G]

/-- Let `G` be nontrivial, `HasDressedCode W a b J h g M`, `r ≥ testRadius (g / 4) M` and
`p = ⌊log (1 + x)⌋ + 1`. Let `I` be a set of links, `p |I| ≤ x`, separated with distance
`p · testPitch (g / 4) M r` in both coordinates. Then the balls of radius `r` about the links of `I`
are disjoint, and at each of them there are two symmetries of `W` that cross in this ball and nearly
commute with the operators in the other balls (`HasCrossings`). -/
theorem HasDressedCode.crossings (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hx : (adaptiveIndex x : ℝ) * I.card ≤ x)
    (hI : SeparatedPoints I (testPitch (g / 4) M r * adaptiveIndex x)) :
    HasCrossings (fun _ ↦ G) W (fun i : I ↦ (linkGeometry L).ball i.val r) := by
  have hp := adaptiveIndex_pos x
  have hg := H.gap_pos
  have hs : 0 < g / 4 := by positivity
  have hc : (adaptiveIndex x : ℝ) * Fintype.card I ≤ x := by simpa using hx
  refine ⟨hI.disjoint hp (ballStep_pos ..), ?_⟩
  intro i
  obtain ⟨A, B, h, hA, hB⟩ := H.loop_symmetries hp hr i
  exact ⟨A, B, h, hA.avoids hs (by norm_num) H.coupling_nonneg (isDistance_lineDist true i.val)
    hc (hI.far hp true i), hB.avoids hs (by norm_num) H.coupling_nonneg
      (isDistance_lineDist false i.val) hc (hI.far hp false i)⟩

/-- The number `8 · testPitch s M r`. Multiplied by the filter index and by `L`, it is the number of
links needed for each selected ball. -/
def packingCost (s M : ℝ) (r : ℕ) := 8 * testPitch s M r

theorem packingCost_pos (s M : ℝ) (r : ℕ) : 0 < packingCost s M r :=
  Nat.mul_pos (by decide) (testPitch_pos ..)

/-- **States pinned on many balls have small overlap with the band.** Let `G` be nontrivial,
`HasDressedCode W a b J h g M`, `r ≥ testRadius (g / 4) M` and `p = ⌊log (1 + x)⌋ + 1`. Let `S` be a
set of links and `p n ≤ x`, `n p L · packingCost (g / 4) M r ≤ |S|`. If the unit vector `u` is
pinned on the ball of radius `r` about every link of `S`, then
`|⟨u, v⟩| ^ 2 ≤ |G| ^ 2 (127 / 128) ^ (2 n)` for every unit vector `v ∈ W`. -/
theorem HasDressedCode.pinned (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (S : Finset (TorusLink L L))
    (hx : (adaptiveIndex x : ℝ) * n ≤ x)
    (hc : n * (packingCost (g / 4) M r * adaptiveIndex x * L) ≤ S.card)
    {u v : 𝓚} (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (ht : ∀ o ∈ S, Pinned (fun _ ↦ G) ((linkGeometry L).ball o r) u.ofLp) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 * (survival ^ 2) ^ n := by
  have hd := Nat.mul_pos (testPitch_pos (g / 4) M r) (adaptiveIndex_pos x)
  rw [packingCost, Nat.mul_assoc 8] at hc
  obtain ⟨I, hI, hn, hi⟩ := exists_separated_points S hd hc
  have h := H.crossings hr (I := I) (by rw [hn]; exact hx) hi
  have he := h.overlap hu hv hv' (fun i ↦ ht _ (hI i.property))
  rwa [H.dimension, Fintype.card_coe, hn, Nat.cast_pow] at he

end LGT.AbelianFields

end
