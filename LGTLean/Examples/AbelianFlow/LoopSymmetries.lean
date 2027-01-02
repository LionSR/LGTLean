/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Dressing
import LGTLean.Examples.AbelianFlow.SeparatedBalls
import LGTLean.Net.SpectralFlow.SparseSymmetries
import LGTLean.Net.Crossing.Transport

/-!
# A crossing of two dressed winding symmetries at each site

The two logical operators are a character of the horizontal holonomy
and a shift of that holonomy. One transport identifies all these pairs
on the target band. Their exact commutation phases coexist with
approximations on cones that share only a ball of fixed radius.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality Crossing GroupElement AbelianPotts

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M s x : ℝ} {p r n t : ℕ} {I : Finset (TorusLink L L)}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

theorem HasDressedCode.regional (H : HasDressedCode W a b J h g M) (hp : 1 ≤ p) :
    ∃ (e : ℝ) (Y : Finset (TorusLink L L) → LinkMatrix G L),
      IsRegionalFlow (X := fun _ ↦ G) (linkGeometry L) p (g / 4) M Y ∧
      (groundSpace (twoFieldMatrix G L 0 b J 0) e).map (toEuclideanLin (Y univ)) = W := by
  obtain ⟨e, he, u, hu, hu'⟩ :=
    IsGappedVacua.exists_lowest (twoFieldMatrix_hermitian G L 0 b J 0)
  obtain ⟨T, B, U, ht, ht', hb, hU, hm⟩ :=
    H.transport_from he (mem_groundSpace_iff.2 hu')
      (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)) hp
  have hg := H.gap_pos
  obtain ⟨Y, hy, hY⟩ := hU.exists_regionalFlow (X := fun _ ↦ G)
    hp (by positivity) (by norm_num) H.coupling_nonneg ht ht' hb
  exact ⟨e, Y, hY, by rw [hy, hm]⟩

/-- A uniform test radius along the ray, independent of L and the group order. -/
def testRadius (s M : ℝ) := coneRadius s 8 2 M

variable [Nontrivial G]

theorem HasDressedCode.loop_symmetries (H : HasDressedCode W a b J h g M)
    (hp : 1 ≤ p) (hr : testRadius (g / 4) M ≤ r) :
    ∀ o : TorusLink L L, ∃ A B : LinkMatrix G L,
      Crosses (fun _ ↦ G) W.starProjectionMatrix ((linkGeometry L).ball o r) A B ∧
      HasTwoTails (fun _ ↦ G) (lineDist true o) p (g / 4) 8 2 M A ∧
      HasTwoTails (fun _ ↦ G) (lineDist false o) p (g / 4) 8 2 M B := by
  obtain ⟨e, Y, hY, hm⟩ := H.regional hp
  obtain ⟨i, hi⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_crossing_character hi
  let U := Y univ
  have hu := hY.isUnitary univ
  have hg := H.gap_pos
  have hs : 0 < g / 4 := by positivity
  have hM := H.coupling_nonneg
  intro o
  let A := rowCharacter o.1.2 χ
  let B := windingShift (o.1.1, 0) (i, 1)
  have ha : A ∈ unitary (LinkMatrix G L) := rowCharacter_unitary _ _
  have hb : B ∈ unitary (LinkMatrix G L) := regularRep_mem_unitaryGroup _ _
  have h1 : ∀ y ∈ windingRow o.1.2, lineDist true o y = 0 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := mem_image.1 hy
    exact cycleDist_self _
  have h2 : ∀ y ∈ windingColumn o.1.1, lineDist false o y = 0 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := mem_image.1 hy
    exact cycleDist_self _
  have hA := hY.twoTails hp hs (by norm_num) hM (isDistance_lineDist _ _) h1
    (rowCharacter_mem _ χ) (CStarRing.norm_le_one_of_mem_unitary ha)
  have hB := hY.twoTails hp hs (by norm_num) hM (isDistance_lineDist _ _) h2
    (windingShift_mem_column _ i) (CStarRing.norm_le_one_of_mem_unitary hb)
  have hH := twoFieldMatrix_hermitian G L 0 b J 0
  refine ⟨U * A * star U, U * B * star U, ?_, hA, hB⟩
  refine crosses_ball hA hB hs (by norm_num) hM hr
    (mul_mem (mul_mem hu ha) (Unitary.star_mem hu))
    (mul_mem (mul_mem hu hb) (Unitary.star_mem hu))
    (band_commute_transport hu hm hH (commute_zeroField_rowCharacter b J _ χ))
    (band_commute_transport hu hm hH (commute_zeroField_windingShift b J _ _))
    ⟨chr χ i, by linarith, phase_transport hu (rowCharacter_mul_windingShift _ _ χ i)⟩ ?_
  intro y
  rw [add_comm, lineDist_add]

end LGT.AbelianFields

end
