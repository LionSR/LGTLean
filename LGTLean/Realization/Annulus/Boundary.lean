/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Twist
import LGTLean.Net.ThreeRegions.OrbitProjection
import LGTLean.Net.ThreeRegions.Phase

/-!
# The boundary projection and the two open strings

The measurement is local on the controls and crossing links. We do
not require the phase to be a homomorphism.
-/

open Finset Matrix ManyBody LGT.GroupElement ManyBody.ThreeRegions

noncomputable section

namespace LGT.Annulus

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

variable [Fintype E] [Fintype G] [DecidableEq G] {f : G → ℂ}

local notation "𝕏" => (fun _ : E ↦ G)
local notation "𝕐" => (E → G)
local notation "ℋ" => EuclideanSpace ℂ (E → G)

omit [Fintype E] [Fintype G] [DecidableEq G] in
theorem local_action (hc : Λ.Collar D C K o) (g : G) :
    QuantumCircuit.IsLocalPerm (X := 𝕏) K (action G hc g) := by
  constructor
  · intro x e he
    rw [action_apply, twist]
    by_cases hs : Λ.src e ∈ D
    · have ht : Λ.dst e ∈ D := by_contra fun h ↦ he (hc.outward e hs h).1
      rw [ite_eq_left ⟨hs, ht⟩]
    have ht : Λ.dst e ∉ D := fun h ↦ he (hc.inward e h hs).1
    simp [hs, ht, gaugeAct, frame]
  intro x y h e he
  have hh := frame_congr (Λ := Λ) (D := D) (o := o) (g := g)
    (fun i hi ↦ h i (hc.subset hi))
  simp only [action_apply, twist, gaugeAct, h e he, hh]

/-- Projection onto the sector invariant under boundary twists. -/
def detector (G : Type*) [Group G] [Fintype G] [DecidableEq G] (hc : Λ.Collar D C K o) :=
  orbitPin (action G hc)

theorem detector_mem (hc : Λ.Collar D C K o) :
    detector G hc ∈ supportedOperators 𝕏 K := orbitPin_mem (local_action hc)

/-- A unitary open string if the phase takes values on the circle. -/
def stringOp (Λ : Lattice V E) (S : Finset E) (a b : V) (f : G → ℂ) :=
  diagonal fun x : E → G ↦ f (transport Λ S a b x)

omit [DecidableEq V] in
theorem stringOp_apply (f : G → ℂ) (z : ℋ) (x : 𝕐) :
    toEuclideanLin (stringOp Λ S a b f) z x = f (transport Λ S a b x) * z x :=
  mulVec_diagonal ..

omit [DecidableEq V] in
theorem stringOp_mem (f : G → ℂ) :
    stringOp Λ S a b f ∈ supportedOperators 𝕏 S :=
  diagonal_mem_supportedOperators fun _ _ h ↦ congrArg f (transport_congr h)

omit [DecidableEq V] in
theorem stringOp_unitary (hf : ∀ g, ‖f g‖ = 1) :
    stringOp Λ S a b f ∈ unitary (Matrix 𝕐 𝕐 ℂ) :=
  phase_unitary fun _ ↦ hf _

end LGT.Annulus

end
