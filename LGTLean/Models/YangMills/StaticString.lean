/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.LinkEigenspace
import LGTLean.Models.YangMills.StaticRepresentation
import LGTLean.Models.YangMills.WilsonRepresentation

/-!
# A static string in an arbitrary irreducible representation

On an untruncated link a Wilson line may use an irreducible
representation different from the one defining the link variables.
This file constructs the physical string with both endpoint charges
and fixes its energy on each link separately. The path may pass
through a vertex more than once, provided it uses no link twice.

For the defining representation see arXiv:1503.02312v2,
lines 1127–1157. The calculation is for the electric term.
-/

open MeasureTheory
open Matrix ManyBody LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {E : Type*} {K : Module.End ℂ (Space D)} {c : ℂ}
  {m : Type*} [Fintype m] [DecidableEq m] {B : G →* Matrix m m ℂ}
variable {V : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

open StaticColour

variable [Fintype V] [Fintype E] {x y : V}
  {φ : (⨂[ℂ] v, ((pairColour x y v).Index m → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

variable {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra D}

/-- A second representation whose entries are representative functions
is continuous whenever the original link representation is. -/
theorem _root_.LGT.RepFunctions.HasEigenEntries.continuous
    [TopologicalSpace G] [IsTopologicalGroup G] (h : HasEigenEntries K c B)
    (hD : Continuous D) : Continuous B := by
  refine continuous_matrix fun i j ↦ ?_
  obtain ⟨f, _, hf⟩ := h i j
  exact (RepFunctions.continuous hD f).congr hf

/-- A Wilson line with endpoint charges, on the original links.
It has the same value at every configuration as the usual pair
state in the link space of `B`. -/
theorem exists_pairString (hT : IsColourBasis T)
    (hB : HasEigenEntries (casimir T) c B)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    ∃ φ ∈ linkEigenspace Λ (staticPair D B x y) (casimir T)
        (fun e ↦ if e ∈ p.links then c else 0),
      ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E)) := by
  have hK : casimir T (1 : Space D) = 0 := by simpa using casimir_algebraMap T (1 : ℂ)
  choose f hf hv using fun i j : m ↦
    exists_mem_linkEigenspace Λ (staticPair D B x y)
      (fun v ↦ vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v))
      hK (hB.holonomy hT p hp i j)
  refine ⟨∑ i, ∑ j, f i j, Submodule.sum_mem _ (fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ hf i j), fun u ↦ ?_⟩
  simp only [map_sum, hv, value_pairState_pureVacuum, pairVec]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Every path using each link at most once gives a nonzero physical
state of the two charges. Its Casimir is `c` on the path and zero on
all other links. -/
theorem exists_physical_pairString [Nonempty m] (hD : Continuous D)
    (hT : IsColourBasis T) (hB : HasEigenEntries (casimir T) c B)
    (hU : ∀ g, B g ∈ unitaryGroup m ℂ) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    ∃ φ ∈ (system Λ (staticPair D B x y)).physical, φ ≠ 0 ∧
      φ ∈ linkEigenspace Λ (staticPair D B x y) (casimir T)
        (fun e ↦ if e ∈ p.links then c else 0) ∧
      ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E)) := by
  obtain ⟨φ, he, hv⟩ := exists_pairString hT hB p hp
  exact ⟨φ, mem_physical_staticPair hxy p hv,
    ne_zero_staticPair (hB.continuous hD) hU hxy p hv, he, hv⟩

end LGT.YangMills
