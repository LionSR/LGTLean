/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Hamiltonian

/-!
# States at zero field that differ only by their windings

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. We consider the Hamiltonian
`twoFieldMatrix G L 0 b J 0 = b ∑ v, (1 - Q_v) + J ∑ v, (1 - R_v)`, in which `Q_v` projects onto
trivial flux through the plaquette at `v` and `R_v` averages over the gauge transformations at `v`.

Fix `z = (z₁, z₂)`. The pair of the holonomies along the row `z₂` and the column `z₁` is a
homomorphism `holonomies G z` from configurations to `G × G`. Multiplication by a flat configuration
with given windings, supported on the vertical links of a row and the horizontal links of a column,
shifts this pair (`windingShift z i`). The projections onto given values of the holonomies and the
winding shifts commute with the Hamiltonian, and all of them are supported on the cross at `z`, the
links with base point in the column `z₁` or the row `z₂`.

Hence every nonzero eigenspace contains an orthonormal family `v_i`, `i ∈ G × G`, such that every
operator `O` supported away from the cross is a multiple of the identity on its span:
`⟨x, O y⟩ = c ⟨x, y⟩`. The signs of `b` and `J` are arbitrary, and the eigenspace need not be the
lowest one.

## Main definitions

* `LGT.AbelianFields.holonomies`: the two holonomies through `z`.
* `LGT.AbelianFields.windingShift`: the shifts of the two holonomies.

## Main results

* `LGT.AbelianFields.commute_zeroField_labelTest`,
  `LGT.AbelianFields.commute_zeroField_windingShift`.
* `LGT.AbelianFields.exists_zeroField_orbit`: the orthonormal family.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The pair of the holonomies along the row `z.2` and along the column `z.1`. -/
def holonomies (G : Type*) [CommGroup G] (z : ZMod L × ZMod L) :
    (TorusLink L L → G) →* G × G :=
  (rowHolonomy z.2).prod (columnHolonomy z.1)

/-- The unitary translation by the configuration with the value `i.1` on the horizontal links of the
column `z.1`, the value `i.2` on the vertical links of the row `z.2`, and the identity elsewhere. -/
def windingShift (z : ZMod L × ZMod L) (i : G × G) : LinkMatrix G L :=
  regularRep ℂ _ (windingLoop z.1 z.2 i.1 i.2)

/-- The projection onto given holonomies through `z` is supported on the cross at `z`. -/
theorem labelTest_holonomies_mem (z : ZMod L × ZMod L) (a : G × G) :
    labelTest (holonomies G z) a ∈ (linkNet G L).region (windingCuts z) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ ?_
  have he : holonomies G z g = holonomies G z k := by
    exact Prod.ext (prod_congr rfl fun x _ ↦
      h ((x, z.2), false) (mem_windingCuts.2 (.inr rfl))) (prod_congr rfl fun y _ ↦
      h ((z.1, y), true) (mem_windingCuts.2 (.inl rfl)))
  rw [he]

/-- The winding shifts at `z` are supported on the cross at `z`. -/
theorem windingShift_mem (z : ZMod L × ZMod L) (i : G × G) :
    windingShift z i ∈ (linkNet G L).region (windingCuts z) := by
  refine regularRep_mem_supportedOperators fun e he ↦ ?_
  rw [mem_windingCuts, not_or] at he
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · exact ite_eq_right he.1
  · exact ite_eq_right he.2

/-- The winding shift by `i` maps the states with holonomies `a` to states with holonomies `i a`. -/
theorem labelTest_mul_windingShift (z : ZMod L × ZMod L) (i a : G × G) :
    labelTest (holonomies G z) (i * a) * windingShift z i =
      windingShift z i * labelTest (holonomies G z) a := by
  have he : holonomies G z (windingLoop z.1 z.2 i.1 i.2) = i :=
    Prod.ext (rowHolonomy_windingLoop ..) (columnHolonomy_windingLoop ..)
  have h := labelTest_mul_regularRep (holonomies G z) (windingLoop z.1 z.2 i.1 i.2) a
  rw [he] at h
  exact h

private theorem commute_zeroField {A : LinkMatrix G L} (b J : ℝ)
    (h1 : ∀ v, Commute (flatTest G v) A)
    (h2 : ∀ v x, Commute (regularRep ℂ _ (starShift v x)) A) :
    Commute (twoFieldMatrix G L 0 b J 0) A := by
  simp only [twoFieldMatrix, zero_smul, zero_add, add_zero]
  refine Commute.add_left ((Commute.sum_left _ _ _ fun v _ ↦
    (Commute.one_left _).sub_left (h1 v)).smul_left _)
    ((Commute.sum_left _ _ _ fun v _ ↦ (Commute.one_left _).sub_left ?_).smul_left _)
  exact (Commute.sum_left _ _ _ fun x _ ↦ h2 v x).smul_left _

/-- The Hamiltonian at zero fields commutes with the projections onto given holonomies. -/
theorem commute_zeroField_labelTest (b J : ℝ) (z : ZMod L × ZMod L) (a : G × G) :
    Commute (twoFieldMatrix G L 0 b J 0) (labelTest (holonomies G z) a) := by
  refine commute_zeroField b J (fun v ↦ commute_diagonal _ _) fun v x ↦ ?_
  have he : holonomies G z (starShift v x) = 1 := by
    have h := holonomy_gaugeAct_one (Pi.mulSingle v x) z.2 z.1
    exact Prod.ext h.1 h.2
  exact (commute_labelTest_regularRep _ he _).symm

/-- The Hamiltonian at zero fields commutes with the winding shifts. -/
theorem commute_zeroField_windingShift (b J : ℝ) (z : ZMod L × ZMod L) (i : G × G) :
    Commute (twoFieldMatrix G L 0 b J 0) (windingShift z i) := by
  refine commute_zeroField b J (fun v ↦ ?_) fun v x ↦ ?_
  · let q := (Pi.evalMonoidHom (fun _ : ZMod L × ZMod L ↦ G) v).comp (flux (torusPlaquettes L L))
    have he : q (windingLoop z.1 z.2 i.1 i.2) = 1 :=
      congrFun (flux_windingLoop z.1 z.2 i.1 i.2) v
    exact commute_labelTest_regularRep q he 1
  · exact (Commute.all (starShift v x) (windingLoop z.1 z.2 i.1 i.2)).map (regularRep ℂ _)

/-- **States that agree away from a cross.** Let the eigenspace of `twoFieldMatrix G L 0 b J 0` at
the real number `E` be nonzero. For every cross it contains an orthonormal family of `|G| ^ 2`
vectors, indexed by `G × G`, on whose span every operator supported outside the cross acts as a
scalar in the sense `⟨x, O y⟩ = c ⟨x, y⟩`. -/
theorem exists_zeroField_orbit {b J E : ℝ} (z : ZMod L × ZMod L)
    {x : EuclideanSpace ℂ (TorusLink L L → G)}
    (hx : x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) E) (hne : x ≠ 0) :
    ∃ v : G × G → EuclideanSpace ℂ (TorusLink L L → G), Orthonormal ℂ v ∧
      (∀ i, v i ∈ groundSpace (twoFieldMatrix G L 0 b J 0) E) ∧
      ∀ O ∈ (linkNet G L).region (windingCuts z)ᶜ,
        ScalarCompression (Submodule.span ℂ (Set.range v)) O 0 := by
  have hu (i : G × G) : windingShift z i ∈ unitary (LinkMatrix G L) :=
    regularRep_mem_unitaryGroup (TorusLink L L → G) (windingLoop z.1 z.2 i.1 i.2)
  obtain ⟨v, hv, hmem, h⟩ := exists_sector_orbit (q := holonomies G z) (W := windingShift z)
    (H := twoFieldMatrix G L 0 b J 0) (commute_zeroField_labelTest b J z)
    (commute_zeroField_windingShift b J z) hu (labelTest_mul_windingShift z) hx hne
  refine ⟨v, hv, hmem, fun O hO ↦ h O (fun a ↦ ?_) fun i ↦ ?_⟩
  · exact (linkNet G L).commute_of_disjoint disjoint_compl_left hO (labelTest_holonomies_mem z a)
  · exact (linkNet G L).commute_of_disjoint disjoint_compl_left hO (windingShift_mem z i)

end LGT.AbelianFields

end
