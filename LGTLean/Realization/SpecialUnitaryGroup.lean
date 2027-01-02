/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The special unitary group is a compact topological group

The instances `Matrix.specialUnitaryGroup.instIsTopologicalGroup` and
`Matrix.specialUnitaryGroup.instCompactSpace` for the group `SU(n)` of unitary complex matrices
with determinant one, with the topology of the matrix entries. The inverse is the conjugate
transpose, hence continuous. The group is compact because it is a closed set of matrices whose
entries have absolute value at most one.
-/

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SU(n)` is a topological group: its inverse is the conjugate transpose. -/
instance instIsTopologicalGroup : IsTopologicalGroup (specialUnitaryGroup n ℂ) where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtypeVal

/-- **`SU(n)` is compact**: a closed set of matrices with entries of modulus at most one. -/
instance instCompactSpace : CompactSpace (specialUnitaryGroup n ℂ) := by
  have hclosed : IsClosed (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    have : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) =
        {M | M * star M = 1} ∩ {M | M.det = 1} := by
      ext M
      exact and_congr mem_unitaryGroup_iff Iff.rfl
    rw [this]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  have hbdd : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1 :=
    fun M hM i _ j _ ↦ by simpa using entry_norm_bound_of_unitary hM.1 i j
  have hcpt : IsCompact (Set.pi Set.univ fun _ : n ↦
      Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.1 (hcpt.of_isClosed_subset hclosed hbdd)

end Matrix.specialUnitaryGroup
