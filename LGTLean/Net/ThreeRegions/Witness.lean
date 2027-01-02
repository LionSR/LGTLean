/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Triangle

/-!
# Two unitaries agreeing on a state and a projection that detects them

The data of this file are two unitaries `U₁`, `U₂` and an orthogonal projection `Q` on a
finite-dimensional Hilbert space, together with the identities

    Q z = z,    U₂ z = U₁ z,    Q U₁ z = 0

for a vector `z`. The typical example is a topologically ordered state `z`: `U₁` and `U₂` create
the same pair of excitations along two different paths, and `Q` is a measurement on a ring around
one of the two end points that tells whether an excitation is inside. The structure `Paths`
consists of the three operators and `Paths.Valid` states the three identities.

On a system with sites `V`, the predicate `Compatible` says that `Q` is nearly an operator on a
region `K`, and `U₁`, `U₂` nearly operators on regions `M`, `N` with `M ∩ N ∩ K = ∅`. These are
the hypotheses of the three-region inequality (`ManyBody.ThreeRegions.triangle`).

Further files treat a family of regions `D i`, `i ∈ I`, and the projections `Π_R` onto the
configurations agreeing with a fixed configuration `a` on `⋃ i ∈ R, D i`. The predicate `Passed`
is the induction hypothesis there: `‖Π_H z‖ ≤ ρ ^ |H|` for every subfamily `H` of `R`.

## Main definitions

* `ManyBody.ThreeRegions.Paths`, `ManyBody.ThreeRegions.Paths.Valid`,
  `ManyBody.ThreeRegions.Paths.Controls`, `ManyBody.ThreeRegions.Compatible`,
  `ManyBody.ThreeRegions.Passed`.

## Main results

* `ManyBody.ThreeRegions.tested_union`, `ManyBody.ThreeRegions.tested_insert`: the projection for
  a union of subfamilies is the product of the projections.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two unitary matrices `first` and `second` and an orthogonal projection `check`. In the
applications the unitaries move an excitation along two paths with the same end points, and the
projection is onto the states without an excitation at one end. -/
structure Paths (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The unitary `U₁` of the first path. -/
  first : Matrix n n ℂ
  /-- The unitary `U₂` of the second path. -/
  second : Matrix n n ℂ
  /-- The projection `Q`. -/
  check : Matrix n n ℂ
  /-- `U₁` is unitary. -/
  left : first ∈ unitary (Matrix n n ℂ)
  /-- `U₂` is unitary. -/
  right : second ∈ unitary (Matrix n n ℂ)
  /-- `Q` is an orthogonal projection. -/
  measurement : IsStarProjection check

/-- The three identities `Q z = z`, `U₂ z = U₁ z` and `Q U₁ z = 0` for the vector `z`. -/
structure Paths.Valid (p : Paths n) (z : EuclideanSpace ℂ n) : Prop where
  /-- `Q z = z`. -/
  accepts : toEuclideanLin p.check z = z
  /-- `U₂ z = U₁ z`. -/
  routes : toEuclideanLin p.second z = toEuclideanLin p.first z
  /-- `Q U₁ z = 0`. -/
  rejects : toEuclideanLin p.check (toEuclideanLin p.first z) = 0

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

/-- The predicate `P` holds for the four operators `U₁`, `U₂`, `Q` and `Q U₁`. The product is
listed separately because the identity `Q U₁ z = 0` has to survive the application of other
operators to `z`. -/
def Paths.Controls (p : Paths n) (P : Matrix n n ℂ → Prop) :=
  P p.first ∧ P p.second ∧ P p.check ∧ P (p.check * p.first)

/-- The projection `Q` is within `ε` of an operator on `K`, and `U₁`, `U₂` are within `ε` of
operators on regions `M`, `N` with `(M ∩ N) ∩ K = ∅`. -/
structure Compatible (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : Paths (Config X)) (K : Finset V) (ε : ℝ) : Prop where
  /-- `Q` is within `ε` of an operator on `K`. -/
  local_check : Near X K p.check ε
  /-- `U₁`, `U₂` are within `ε` of operators on two regions whose intersection misses `K`. -/
  separation : ∃ M N, Disjoint (M ∩ N) K ∧ Near X M p.first ε ∧ Near X N p.second ε

/-- For subfamilies `R`, `H` of the regions `D i`, the projection onto agreement with `a` on all
regions of `R ∪ H` is the product of the projections for `R` and for `H`. -/
theorem tested_union (D : I → Finset V) [DecidableEq I] (R H : Finset I) (a : 𝓧) :
    pin a ((R ∪ H).biUnion D) = pin a (R.biUnion D) * pin a (H.biUnion D) := by
  rw [union_biUnion, pin_union]

/-- The projection for the subfamily `insert i R` is the projection for `D i` times that for `R`. -/
theorem tested_insert (D : I → Finset V) [DecidableEq I] (i : I) (R : Finset I) (a : 𝓧) :
    pin a ((insert i R).biUnion D) = pin a (D i) * pin a (R.biUnion D) := by
  rw [← singleton_union, tested_union]
  simp

/-- For every subfamily `H ⊆ R`, the projection onto the configurations agreeing with `a` on
`⋃ j ∈ H, D j` reduces the norm of `z` to at most `ρ ^ |H|`. -/
def Passed (D : I → Finset V) (a : 𝓧) (z : ℋ) (ρ : ℝ) (R : Finset I) : Prop :=
  ∀ H ⊆ R, ‖toEuclideanLin (pin a (H.biUnion D)) z‖ ≤ ρ ^ H.card

end ManyBody.ThreeRegions

end
