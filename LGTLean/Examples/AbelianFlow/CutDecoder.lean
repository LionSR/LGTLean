/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Transport
import LGTLean.Net.SpectralFlow.Factorization
import LGTLean.Net.SpectralFlow.SectorDecoder

/-!
# Reading the state of a band from a neighbourhood of a cross

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. `HasRayGap w a b J h s` means that `twoFieldMatrix G L a b J h` has the low-energy band
spanned by the `|G| ^ 2` orthonormal vectors `w i`, and that for `0 < t < 1` the Hamiltonian with
the couplings `(t a, b, J, t h)` has some band of `|G| ^ 2` levels. Each band is contained in an
interval `[e, e + s]`, and the energies on its orthogonal complement are at least `e + 4 s`. Nothing
is assumed about a gap at `t = 0`. Assume this with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, let
`p ≥ 1`, and let `W` be the span of the `w i`.

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. `HasDecoder X (G × G) W K ε` means that operators
supported in `K` define an isometry that maps every unit vector of `W` to a state of a register of
dimension `|G| ^ 2` times one fixed residual state, up to an error `ε` in norm. For every region `K`
that contains the cross at `z`, the subspace `W` has such a decoder on `K`, with the error

    A ∑ x ∈ cross, ∑ y ∉ K, exp (-κ (dist x y) ^ (p / (p + 1))),

where `A = decoderCost s M` and `κ = rate p s 8 2 M` do not depend on `|G|` or `L`, and only `κ`
depends on `p`. The register `G × G` records the two windings. For the proof, factorize the spectral
flow into a unitary supported in `K` and one supported outside the cross
(`IsTransport.factor_pairs`). The decoder undoes the first one and reads and resets the two
holonomies.

The same decoder works after any trace preserving noise on the links outside `K`, and with any
reference system (`ManyBody.SpectralFlow.Decodes.with_noise`).

## Main definitions

* `LGT.AbelianFields.HasCutDecoder`: the existence of the decoders, for given constants.
* `LGT.AbelianFields.decoderCost`: the constant `A`.

## Main results

* `LGT.AbelianFields.HasRayGap.cutDecoder`: the decoders for a band with a gap along the ray.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- For every `z` and every set `K` of links that contains the cross at `z`, there is a decoder of
`W` on `K` with the register `G × G`, whose error is at most `A` times the sum over the links `x` of
the cross and `y ∉ K` of `exp (-a (dist x y) ^ α)`. -/
def HasCutDecoder (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A a α : ℝ) : Prop :=
  ∀ (z : ZMod L × ZMod L) (K : Finset (TorusLink L L)), windingCuts z ⊆ K →
    HasDecoder (fun _ ↦ G) (G × G) W K
      (A * ∑ x ∈ windingCuts z, ∑ y ∈ Kᶜ, weight ((linkGeometry L).dist x) a α y)

/-- The constant `6 J e^{2 J}` with `J = generatorStrength s 8 2 M`. -/
def decoderCost (s M : ℝ) : ℝ :=
  6 * Real.exp (2 * generatorStrength s 8 2 M) * generatorStrength s 8 2 M

theorem decoderCost_nonneg {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    0 ≤ decoderCost s M :=
  mul_nonneg (by positivity) (generatorStrength_nonneg hs (by norm_num) 2 hM)

/-- **Decoders on regions that contain a cross.** Let `HasRayGap w a b J h s` hold with `s > 0` and
`|a| + |b| + |J| + |h| ≤ M`, and let `p ≥ 1`. The span of the `w i` has the property `HasCutDecoder`
with the constants `decoderCost s M`, `rate p s 8 2 M` and `p / (p + 1)`. -/
theorem HasRayGap.cutDecoder [CommGroup G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasCutDecoder (Submodule.span ℂ (Set.range w)) (decoderCost s M)
      (rate p s 8 2 M) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  obtain ⟨H, B, U, e, x, hH, hT, hB, hU, hx0, hx, hmap⟩ := hgap.exists_transport hp hs hM
  obtain ⟨e', hw⟩ := hgap.1
  intro z K hK
  obtain ⟨V, hv, hV, h⟩ := hU.factor_pairs hp hs (by norm_num) hM0 hH hT hB K
  obtain ⟨Y, hy, hY, he⟩ := h (windingCuts z)
  have hu (i : G × G) : windingShift z i ∈ unitary (LinkMatrix G L) :=
    regularRep_mem_unitaryGroup (TorusLink L L → G) (windingLoop z.1 z.2 i.1 i.2)
  exact hasDecoder_of_factor (q := holonomies G z) (A := windingShift z)
    (commute_zeroField_labelTest b J z) (commute_zeroField_windingShift b J z) hu
    (labelTest_mul_windingShift z) (labelTest_holonomies_mem z) (windingShift_mem z)
    hx0 (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)) hw.orthonormal
    (by simp [Fintype.card_prod, sq]) hU.1 hmap hK hv hy hV hY he

end LGT.AbelianFields

end
