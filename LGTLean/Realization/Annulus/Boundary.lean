/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Twist
import LGTLean.Net.ThreeRegions.OrbitProjection
import LGTLean.Net.ThreeRegions.Phase

/-!
# The projection onto twist-invariant states and the open string operators

Let `G` be a finite group and consider the Hilbert space with basis the configurations `E → G` on
the links of a lattice. Two kinds of operators are defined.

* `detector G hc`: the average over `g` of the permutations `x ↦ twist Λ D C o g x`, which twist
  the links between a region `D` and its complement by `g` transported from the vertex `o`. It is
  the orthogonal projection onto the states invariant under the twists. By the hypothesis
  `hc : Λ.Collar D C K o`, the twists read and change only the links in the set `K`, so the
  projection acts on `K`.
* `stringOp Λ S a b f`: multiplication by `f(T)`, where `T` is the transport from the vertex `a`
  to `b` along a path in the set of links `S`. It acts on `S`, and is unitary if `|f| = 1`. The
  function `f : G → ℂ` need not be a character.

## Main definitions

* `LGT.Annulus.detector`, `LGT.Annulus.stringOp`.

## Main results

* `LGT.Annulus.detector_mem`, `LGT.Annulus.stringOp_mem`: the supports.
* `LGT.Annulus.stringOp_unitary`: unitarity for `|f| = 1`.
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
/-- The twist by `g` changes only links of `K`, and the new values depend only on the links of
`K`. -/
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

/-- The average over `G` of the twists of the links between `D` and its complement, which is the
projection onto the states invariant under all of them. -/
def detector (G : Type*) [Group G] [Fintype G] [DecidableEq G] (hc : Λ.Collar D C K o) :=
  orbitPin (action G hc)

/-- The projection onto the twist-invariant states acts on the links of `K` only. -/
theorem detector_mem (hc : Λ.Collar D C K o) :
    detector G hc ∈ supportedOperators 𝕏 K := orbitPin_mem (local_action hc)

/-- The diagonal operator multiplying the basis state `x` by `f` of the transport of `x` from `a`
to `b` along a path in `S`. -/
def stringOp (Λ : Lattice V E) (S : Finset E) (a b : V) (f : G → ℂ) :=
  diagonal fun x : E → G ↦ f (transport Λ S a b x)

omit [DecidableEq V] in
/-- The string operator multiplies the coordinate at `x` by `f` of the transport. -/
theorem stringOp_apply (f : G → ℂ) (z : ℋ) (x : 𝕐) :
    toEuclideanLin (stringOp Λ S a b f) z x = f (transport Λ S a b x) * z x :=
  mulVec_diagonal ..

omit [DecidableEq V] in
/-- The string operator acts on the links of `S` only. -/
theorem stringOp_mem (f : G → ℂ) :
    stringOp Λ S a b f ∈ supportedOperators 𝕏 S :=
  diagonal_mem_supportedOperators fun _ _ h ↦ congrArg f (transport_congr h)

omit [DecidableEq V] in
/-- If `f` has modulus one, the string operator is unitary. -/
theorem stringOp_unitary (hf : ∀ g, ‖f g‖ = 1) :
    stringOp Λ S a b f ∈ unitary (Matrix 𝕐 𝕐 ℂ) :=
  phase_unitary fun _ ↦ hf _

end LGT.Annulus

end
