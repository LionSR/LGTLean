/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Nets of local algebras and their interactions

A net of local algebras over a set of sites `V` assigns to every finite region `D` a subalgebra
`𝔄.region D` of one ambient algebra `𝒜`, the operators localized in `D`. A larger region carries
more operators, and operators localized in disjoint regions commute.

The ambient algebra is a parameter. For a system of finitely many sites with finite basis types
it is the matrix algebra of the system, and the region algebras are the supported operators
(`ManyBody.matrixNet`). For a lattice gauge theory with a compact gauge group the link spaces
are infinite dimensional, and the ambient algebra is an algebra of operators on finitely
supported wave functions in the flux or representation basis. The statements of this file do
not see the difference.

An interaction on a net is a family of terms, each localized in a given region. This is
`ManyBody.Interaction` of QICLean with the matrix algebra replaced by the ambient algebra of a
net. As there, Hermiticity and bounds are not part of the structure.

## Main definitions

* `ManyBody.LocalNet` — a net of local algebras over the finite regions of a set of sites.
* `ManyBody.LocalNet.Interaction` — terms indexed by a type, each localized in a given region.
* `ManyBody.LocalNet.Interaction.hamiltonian` — the sum of the terms of an interaction with
  finitely many terms.
* `ManyBody.LocalNet.Interaction.termCentralizer` — the operators commuting with every term.

## Main results

* `ManyBody.LocalNet.Interaction.hamiltonian_mem` — the Hamiltonian is localized in every
  region containing all the supports.
* `ManyBody.LocalNet.Interaction.commute_term_of_disjoint` — an operator localized away from the
  support of a term commutes with it.
* `ManyBody.LocalNet.Interaction.commute_hamiltonian` — an operator commuting with every term
  commutes with the Hamiltonian. For a gauge theory this is the passage from the invariance of
  the electric, magnetic and matter terms under one gauge transformation to the invariance of
  the Hamiltonian.

## Implementation notes

The scalars form a commutative semiring `𝕜` and the net is not required to be closed under an
adjoint. On finitely supported wave functions over an infinite basis the algebra of all linear
maps has no adjoint operation, so a `star` on the ambient algebra would exclude the first
infinite-dimensional example.
-/

open Finset

namespace ManyBody

/-- A net of local algebras over the finite regions of a set of sites `V`: a subalgebra
`region D` of the ambient algebra `𝒜` for every finite region `D`, growing with the region, such
that operators localized in disjoint regions commute. -/
structure LocalNet (𝕜 V 𝒜 : Type*) [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜] where
  /-- The operators localized in the region `D`. -/
  region : Finset V → Subalgebra 𝕜 𝒜
  /-- A larger region carries more operators. -/
  mono : Monotone region
  /-- Operators localized in disjoint regions commute. -/
  commute_of_disjoint : ∀ ⦃D D' : Finset V⦄, Disjoint D D' →
    ∀ ⦃a : 𝒜⦄, a ∈ region D → ∀ ⦃b : 𝒜⦄, b ∈ region D' → Commute a b

namespace LocalNet

variable {𝕜 V 𝒜 : Type*} [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]

/-- An operator localized in a region is localized in every larger region. -/
theorem mem_region_of_subset (𝔄 : LocalNet 𝕜 V 𝒜) {D D' : Finset V} (h : D ⊆ D') {a : 𝒜}
    (ha : a ∈ 𝔄.region D) : a ∈ 𝔄.region D' :=
  𝔄.mono h ha

/-- An interaction on the net `𝔄` with supports `S`: a term for every index `i`, localized in
the region `S i`. Several terms may share a support. -/
@[ext]
structure Interaction (𝔄 : LocalNet 𝕜 V 𝒜) {ι : Type*} (S : ι → Finset V) where
  /-- The term with index `i`. -/
  term : ι → 𝒜
  /-- The term with index `i` is localized in the region `S i`. -/
  mem : ∀ i, term i ∈ 𝔄.region (S i)

namespace Interaction

variable {𝔄 : LocalNet 𝕜 V 𝒜} {ι : Type*} {S : ι → Finset V}

/-- The Hamiltonian `H = ∑ᵢ hᵢ` of an interaction with finitely many terms. -/
def hamiltonian [Fintype ι] (Φ : 𝔄.Interaction S) : 𝒜 :=
  ∑ i, Φ.term i

/-- The Hamiltonian is localized in every region that contains all the supports. -/
theorem hamiltonian_mem [Fintype ι] (Φ : 𝔄.Interaction S) {D : Finset V}
    (hD : ∀ i, S i ⊆ D) : Φ.hamiltonian ∈ 𝔄.region D :=
  sum_mem fun i _ ↦ 𝔄.mem_region_of_subset (hD i) (Φ.mem i)

/-- An operator localized in a region disjoint from the support of a term commutes with that
term. -/
theorem commute_term_of_disjoint (Φ : 𝔄.Interaction S) {D : Finset V} {a : 𝒜}
    (ha : a ∈ 𝔄.region D) {i : ι} (h : Disjoint D (S i)) : Commute a (Φ.term i) :=
  𝔄.commute_of_disjoint h ha (Φ.mem i)

/-- An operator that commutes with every term commutes with the Hamiltonian. -/
theorem commute_hamiltonian [Fintype ι] (Φ : 𝔄.Interaction S) {a : 𝒜}
    (h : ∀ i, Commute a (Φ.term i)) : Commute a Φ.hamiltonian :=
  Commute.sum_right _ _ _ fun i _ ↦ h i

/-- An operator localized in a region commutes with the Hamiltonian once it commutes with the
terms whose supports meet that region. -/
theorem commute_hamiltonian_of_mem_region [Fintype ι] (Φ : 𝔄.Interaction S) {D : Finset V}
    {a : 𝒜} (ha : a ∈ 𝔄.region D) (h : ∀ i, ¬Disjoint D (S i) → Commute a (Φ.term i)) :
    Commute a Φ.hamiltonian :=
  Φ.commute_hamiltonian fun i ↦ by
    by_cases hi : Disjoint D (S i)
    · exact Φ.commute_term_of_disjoint ha hi
    · exact h i hi

/-- The operators commuting with every term of an interaction: the centralizer of its terms.
The gauge transformations of a gauge-invariant interaction lie in this subalgebra. -/
def termCentralizer (Φ : 𝔄.Interaction S) : Subalgebra 𝕜 𝒜 :=
  Subalgebra.centralizer 𝕜 (Set.range Φ.term)

theorem mem_termCentralizer_iff {Φ : 𝔄.Interaction S} {a : 𝒜} :
    a ∈ Φ.termCentralizer ↔ ∀ i, Commute a (Φ.term i) := by
  simp only [termCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun i ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Every operator of the centralizer of the terms commutes with the Hamiltonian. -/
theorem commute_hamiltonian_of_mem_termCentralizer [Fintype ι] {Φ : 𝔄.Interaction S} {a : 𝒜}
    (ha : a ∈ Φ.termCentralizer) : Commute a Φ.hamiltonian :=
  Φ.commute_hamiltonian (mem_termCentralizer_iff.mp ha)

end Interaction

end LocalNet

section Ring

namespace LocalNet.Interaction

variable {𝕜 V 𝒜 : Type*} [CommRing 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜] {𝔄 : LocalNet 𝕜 V 𝒜}
  {ι : Type*} {S : ι → Finset V}

/-- The negated interaction, with the same supports. -/
instance : Neg (𝔄.Interaction S) :=
  ⟨fun Φ ↦ ⟨fun i ↦ -Φ.term i, fun i ↦ neg_mem (Φ.mem i)⟩⟩

@[simp]
theorem neg_term (Φ : 𝔄.Interaction S) (i : ι) : (-Φ).term i = -Φ.term i :=
  rfl

theorem hamiltonian_neg [Fintype ι] (Φ : 𝔄.Interaction S) :
    (-Φ).hamiltonian = -Φ.hamiltonian := by
  simp [hamiltonian]

end LocalNet.Interaction

end Ring

end ManyBody
