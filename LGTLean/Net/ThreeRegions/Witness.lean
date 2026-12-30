/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Triangle

/-!
# A pair of paths with a separating measurement

The measurement accepts the original state and rejects the state
obtained by taking either route. Both identities are homogeneous.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two open strings and the projection detecting the trivial sector. -/
structure Paths (n : Type*) [Fintype n] [DecidableEq n] where
  first : Matrix n n ℂ
  second : Matrix n n ℂ
  check : Matrix n n ℂ
  left : first ∈ unitary (Matrix n n ℂ)
  right : second ∈ unitary (Matrix n n ℂ)
  measurement : IsStarProjection check

/-- The operator equations needed only on the specified state. -/
structure Paths.Valid (p : Paths n) (z : EuclideanSpace ℂ n) : Prop where
  accepts : toEuclideanLin p.check z = z
  routes : toEuclideanLin p.second z = toEuclideanLin p.first z
  rejects : toEuclideanLin p.check (toEuclideanLin p.first z) = 0

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

/-- The four operators required to condition on earlier tests.
The last is included because acceptance after the first route
must remain small even after that conditioning. -/
def Paths.Controls (p : Paths n) (P : Matrix n n ℂ → Prop) :=
  P p.first ∧ P p.second ∧ P p.check ∧ P (p.check * p.first)

/-- Requirements on a single choice of paths and a test region.
No geometric relation between the two routes is needed away from `K`. -/
structure Compatible (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : Paths (Config X)) (K : Finset V) (ε : ℝ) : Prop where
  local_check : Near X K p.check ε
  separation : ∃ M N, Disjoint (M ∩ N) K ∧ Near X M p.first ε ∧ Near X N p.second ε

/-- Sites of the reference test for a collection of patches. -/
def tested (D : I → Finset V) (R : Finset I) := R.biUnion D

theorem tested_union (D : I → Finset V) [DecidableEq I] (R H : Finset I) (a : 𝓧) :
    pin a (tested D (R ∪ H)) = pin a (tested D R) * pin a (tested D H) := by
  rw [tested, union_biUnion, pin_union]
  rfl

theorem tested_insert (D : I → Finset V) [DecidableEq I] (i : I) (R : Finset I) (a : 𝓧) :
    pin a (tested D (insert i R)) = pin a (D i) * pin a (tested D R) := by
  rw [← singleton_union, tested_union]
  simp [tested]

/-- All subfamilies already meet the desired contraction rate. -/
def Passed (D : I → Finset V) (a : 𝓧) (z : ℋ) (ρ : ℝ) (R : Finset I) : Prop :=
  ∀ H ⊆ R, ‖toEuclideanLin (pin a (tested D H)) z‖ ≤ ρ ^ H.card

end ManyBody.ThreeRegions

end
