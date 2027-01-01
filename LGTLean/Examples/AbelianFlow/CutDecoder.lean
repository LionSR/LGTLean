/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Transport
import LGTLean.Net.SpectralFlow.Factorization
import LGTLean.Net.SpectralFlow.SectorDecoder

/-!
# A coherent decoder on any region containing a winding cross

Two windings carry the `|G|²`-dimensional logical register. Split off a unitary supported
on the readout region, then coherently measure and undo the two windings. The Hilbert space
error for the joint state of register and remainder is bounded by a sum over pairs of
links, one on the cross and the other outside the region.

See `ManyBody.SpectralFlow.Decodes.with_noise` for the same guarantee with reference and
environment systems after any trace-preserving noise on the complementary links.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- Error of reading the band using a region `K` containing an entire winding cross. -/
def HasCutDecoder (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A a α : ℝ) : Prop :=
  ∀ (z : ZMod L × ZMod L) (K : Finset (TorusLink L L)), windingCuts z ⊆ K →
    HasDecoder (fun _ ↦ G) (G × G) W K
      (A * ∑ x ∈ windingCuts z, ∑ y ∈ Kᶜ, weight ((linkGeometry L).dist x) a α y)

/-- Dimension-independent coefficient in the pair estimate. -/
def decoderCost (s M : ℝ) : ℝ :=
  6 * Real.exp (2 * generatorStrength s 8 2 M) * generatorStrength s 8 2 M

theorem decoderCost_nonneg {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    0 ≤ decoderCost s M :=
  mul_nonneg (by positivity) (generatorStrength_nonneg hs (by norm_num) 2 hM)

/-- **Readout of both logical variables with one local isometry.** The error is valid
for the full low subspace and has no factor for the order of the group. -/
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
