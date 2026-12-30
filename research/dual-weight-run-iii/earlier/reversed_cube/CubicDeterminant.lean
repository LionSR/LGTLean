/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicOccupation
import LGTLean.DualWeights.CofactorGluing

/-!
# A negative partial block sum for every rank

On the three contacts of the touching cubes select the sign representation.
Two determinant channels let us reverse its three repeated faces.
The alternating square on the last contact supplies a factor `tr(V U⁻¹)^(N-2)`. Gluing the eighteen
faces to the word `c c` therefore leaves the integral
`∫ tr(c²) (tr c)^(N-2) = -1`, in every color dimension at least two.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights.ThreeCubes

variable {N d L : ℕ}

private abbrev Word3 := List ((Edge ⊕ Edge) × Bool)

private def lastLoop : Word3 := [(.inr (10,1), true), (.inl (10,1), false)]

private def glueList : List ((Word3 × (Edge ⊕ Edge) × Bool) × Bool) :=
  compactGluing.map fun p ↦
    ((if p.2.1 then FreeGroup.invRev (boundary3 p.1) else boundary3 p.1, p.2.2), p.2.1)

private theorem glueList_ok :
    glues lastLoop (boundary3 firstFace3) (glueList.map Prod.fst) = true := by
  rw [glueList, List.map_map]
  exact glues_cubes

private theorem inverting (V : Edge ⊕ Edge → SU N) (w : Word3) :
    value V (FreeGroup.invRev w) = (value V w)⁻¹ := by
  have h := congrArg (FreeGroup.lift V) (FreeGroup.inv_mk (L := w))
  rw [map_inv, FreeGroup.lift_mk, FreeGroup.lift_mk] at h
  exact h.symm

private theorem marked_product (V : Edge ⊕ Edge → SU N) :
    loop V (boundary3 firstFace3) *
      (glueList.map fun p ↦ marked N p.2 (loop V p.1.1)).prod =
    (pieces.map fun p ↦ loop V (boundary3 p.1) ^ multiplicity N p.2).prod := by
  simp only [pieces, glueList, List.map_cons, List.map_map, List.prod_cons,
    show multiplicity N false = 1 from rfl, pow_one]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun p _ ↦ ?_))
  simp only [Function.comp_apply]
  cases hp : p.2.1 <;> simp [marked, multiplicity, loop, inverting, ← tr_inv]

private theorem splitTrace_word (hd : 3 ≤ d) (hL : 3 ≤ L) (W : Fields N d L)
    {p : Piece} (hp : p ∈ pieces) :
    splitTrace (selected hd L) W (face hd L p) =
      loop (W ∘ Sum.map (link3 hd L) (link3 hd L)) (boundary3 p.1) := by
  obtain ⟨_, hq⟩ := in_cubes hp
  obtain ⟨h₁, h₂⟩ := cubes_mem_box _ hq
  have he (e : Edge) : forwardField (selected hd L) W (link3 hd L e) =
      W (Sum.map (link3 hd L) (link3 hd L) (forwardLetter e)) := by
    simp only [forwardField, mem_selected hd hL, mem_contacts, forwardLetter]
    split <;> rfl
  simp only [splitTrace_eq, face, side_plaquette3 hd _ h₁ h₂, he]
  cases p with
  | mk f b =>
    obtain ⟨q, t⟩ := f
    cases t <;> simp [boundary3, loop, value, mul_assoc]

variable [NeZero L]

private theorem kernel_contacts (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) (W : Fields N d L) :
    kernelProduct (selected hd L) (occupation N hd L) W =
      (pairDimension N : ℂ) *
        loop (W ∘ Sum.map (link3 hd L) (link3 hd L)) lastLoop ^ (N - 2) := by
  rw [kernelProduct, selected, prod_image (link3_injective hd hL).injOn,
    prod_eq_single_of_mem (10,1) (by decide)]
  · rw [forward_selected hN hd hL (by decide)]
    simp [linkKernel, pairKernel, lastLoop, loop, value]
  · intro e he hne
    rw [forward_selected hN hd hL he, ite_eq_right hne, linkKernel_full hN]

private theorem product_contacts (hd : 3 ≤ d) (hL : 3 ≤ L) (W : Fields N d L) :
    traceProduct (selected hd L) (occupation N hd L) W =
      let V := W ∘ Sum.map (link3 hd L) (link3 hd L)
      loop V (boundary3 firstFace3) *
        (glueList.map fun p ↦ marked N p.2 (loop V p.1.1)).prod := by
  dsimp only
  rw [traceProduct, prod_occupation N hd hL (fun q k ↦ splitTrace (selected hd L) W q ^ k)
    (by simp), marked_product]
  exact congrArg List.prod (List.map_congr_left fun p hp ↦
    congrArg (· ^ multiplicity N p.2) (splitTrace_word hd hL W hp))

/-- **The partial sum is `-binom(N,2) N^(-17)`.** Only the three link
labels at the contacts are constrained. -/
theorem splitWeight_occupation (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    splitWeight N (selected hd L) (occupation N hd L) =
      -((pairDimension N : ℂ) * (N : ℂ)⁻¹ ^ 17) := by
  have hφ := (link3_injective hd hL).sumMap (link3_injective hd hL)
  have key := integral_glue_marked hN hφ lastLoop (N - 2) glueList
    (boundary3 firstFace3) glueList_ok
  have hi := integral_loop_sq hN hφ (.inr (10,1)) (c := [(.inl (10,1), false)]) (by decide)
  rw [show glueList.length = 17 by decide, lastLoop, hi, mul_neg_one] at key
  rw [← mul_neg, ← key, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  rw [selectedProduct, kernel_contacts hN hd hL, product_contacts hd hL]
  unfold lastLoop
  dsimp only
  ring

end LGT.DualWeights.ThreeCubes
