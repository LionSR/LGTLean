/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopSymmetries

/-!
# Crossing families on a periodic square

Each centre uses its own two winding lines. The estimates only involve
the constant needed for testing one ball and the number of centres.
No global fidelity or system-size factor enters the choice of filter.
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

/-- Length per test in one direction before the logarithmic index. -/
def testPitch (s M : ℝ) (r : ℕ) := pitch r (ballStep s 8 2 M r)

theorem testPitch_pos (s M : ℝ) (r : ℕ) : 0 < testPitch s M r := by
  have := ballStep_pos s 8 2 M r
  unfold testPitch pitch
  omega

variable [Nontrivial G]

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

/-- Cost in candidate centres per test, divided by the lattice side and
the filter index. -/
def packingCost (s M : ℝ) (r : ℕ) := 8 * testPitch s M r

theorem packingCost_pos (s M : ℝ) (r : ℕ) : 0 < packingCost s M r :=
  Nat.mul_pos (by decide) (testPitch_pos ..)

/-- **Any family of pure blocks.** The blocks in the hypothesis may
overlap arbitrarily. Every surviving subfamily selected by the packing
argument uses both directions at the same time. -/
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
