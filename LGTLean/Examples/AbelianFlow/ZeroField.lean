/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Hamiltonian

/-!
# Exact correctability away from winding cuts

At zero electric and link fields, the holonomy tests and the winding translations commute
with the Hamiltonian on **all** link states. Each energy eigenspace contains an orthonormal
family indexed by `G × G` on which the operators away from an arbitrary pair of cuts have
scalar compression. In particular the family can always be chosen in the ground space.

This argument needs no explicit ground state, no positivity of the couplings, and no separate
estimate for the gap at the zero-field endpoint.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The holonomies measured along a row and a column through `z`. -/
def holonomies (G : Type*) [CommGroup G] (z : ZMod L × ZMod L) :
    (TorusLink L L → G) →* G × G :=
  (rowHolonomy z.2).prod (columnHolonomy z.1)

/-- Translation by the flat configuration with the two prescribed holonomies. -/
def windingShift (z : ZMod L × ZMod L) (i : G × G) : LinkMatrix G L :=
  regularRep ℂ _ (windingLoop z.1 z.2 i.1 i.2)

theorem labelTest_holonomies_mem (z : ZMod L × ZMod L) (a : G × G) :
    labelTest (holonomies G z) a ∈ (linkNet G L).region (windingCuts z) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ ?_
  have he : holonomies G z g = holonomies G z k := by
    exact Prod.ext (prod_congr rfl fun x _ ↦
      h ((x, z.2), false) (mem_windingCuts.2 (.inr rfl))) (prod_congr rfl fun y _ ↦
      h ((z.1, y), true) (mem_windingCuts.2 (.inl rfl)))
  rw [he]

theorem windingShift_mem (z : ZMod L × ZMod L) (i : G × G) :
    windingShift z i ∈ (linkNet G L).region (windingCuts z) := by
  refine regularRep_mem_supportedOperators fun e he ↦ ?_
  rw [mem_windingCuts, not_or] at he
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · exact ite_eq_right he.1
  · exact ite_eq_right he.2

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

theorem commute_zeroField_labelTest (b J : ℝ) (z : ZMod L × ZMod L) (a : G × G) :
    Commute (twoFieldMatrix G L 0 b J 0) (labelTest (holonomies G z) a) := by
  refine commute_zeroField b J (fun v ↦ commute_diagonal _ _) fun v x ↦ ?_
  have he : holonomies G z (starShift v x) = 1 := by
    have h := holonomy_gaugeAct_one (Pi.mulSingle v x) z.2 z.1
    exact Prod.ext h.1 h.2
  exact (commute_labelTest_regularRep _ he _).symm

theorem commute_zeroField_windingShift (b J : ℝ) (z : ZMod L × ZMod L) (i : G × G) :
    Commute (twoFieldMatrix G L 0 b J 0) (windingShift z i) := by
  refine commute_zeroField b J (fun v ↦ ?_) fun v x ↦ ?_
  · let q := (Pi.evalMonoidHom (fun _ : ZMod L × ZMod L ↦ G) v).comp (flux (torusPlaquettes L L))
    have he : q (windingLoop z.1 z.2 i.1 i.2) = 1 :=
      congrFun (flux_windingLoop z.1 z.2 i.1 i.2) v
    exact commute_labelTest_regularRep q he 1
  · exact (Commute.all (starShift v x) (windingLoop z.1 z.2 i.1 i.2)).map (regularRep ℂ _)

/-- **Exact scalar compression off a cross** on a family of `|G|²` orthonormal states of the
same energy, for any nonempty eigenspace at zero field. -/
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
