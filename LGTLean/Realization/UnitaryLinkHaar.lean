/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsHaar
import LGTLean.Realization.UnitaryLink
import QICLean.Probability.Haar.UnitaryHaar

/-!
# The electric ground state of a link of `SU(N)` and `U(N)`

`SU(N)` is a compact topological group, and its defining representation is continuous. The
representative functions therefore carry the inner product of `L²(SU(N))`
(`LGTLean/Realization/RepresentativeFunctionsHaar.lean`), in which the electric energy
`E² = Σ_a E_a²` is a sum of squares of symmetric operators, for any left invariant finite measure
(`LGT.RepFunctions.haarInner_casimir_specialUnitary`). It vanishes exactly on the constant
functions (`LGT.RepFunctions.casimir_eq_zero_iff_specialUnitary`): the ground state of the electric
Hamiltonian of a link is the state without flux, and it is unique. The same holds for `U(N)`.

The topological statements about the special unitary group mention no gauge theory and belong in
Mathlib or QICLean, beside those of `QICLean/Probability/Haar/UnitaryHaar.lean`.

## Reference

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–129 and 403–407.
-/

open Matrix MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### `SU(N)` as a compact topological group -/

instance instIsTopologicalGroupSpecialUnitary : IsTopologicalGroup (specialUnitaryGroup n ℂ) where
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

/-- **`SU(N)` is compact**: a closed subset of `U(N)`. -/
instance instCompactSpaceSpecialUnitary : CompactSpace (specialUnitaryGroup n ℂ) := by
  refine isCompact_iff_compactSpace.1 ?_
  have h : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) =
      (unitaryGroup n ℂ : Set (Matrix n n ℂ)) ∩ {M | M.det = 1} :=
    Set.ext fun M ↦ mem_specialUnitaryGroup_iff
  rw [h]
  exact (isCompact_unitaryGroup n).inter_right
    (isClosed_eq continuous_id.matrix_det continuous_const)

theorem continuous_specialUnitaryHom : Continuous (specialUnitaryHom n) :=
  continuous_subtype_val

theorem continuous_unitaryHom : Continuous (unitaryHom n) :=
  continuous_subtype_val

theorem specialUnitaryHom_mem_unitaryGroup (g : specialUnitaryGroup n ℂ) :
    specialUnitaryHom n g ∈ unitaryGroup n ℂ :=
  (mem_specialUnitaryGroup_iff.1 g.2).1

theorem unitaryHom_mem_unitaryGroup (g : unitaryGroup n ℂ) :
    unitaryHom n g ∈ unitaryGroup n ℂ :=
  g.2

/-! ### The electric energy -/

variable {ι : Type*} [Fintype ι]

section SpecialUnitary

variable {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The electric energy of an `SU(N)` link is a sum of squares**:
`⟨f, E² f⟩ = Σ_a ⟨E_a f, E_a f⟩` in `L²(SU(N))`, for Hermitian generators. -/
theorem haarInner_casimir_specialUnitary [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (hT : ∀ a, (T a).1.IsHermitian)
    (f : Space (specialUnitaryHom n)) :
    haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup f (casimir T f) =
      ∑ a, haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
        (leftGen _ (T a) f) (leftGen _ (T a) f) :=
  haarInner_casimir μ _ _ hT (fun a ↦ exists_isOneParameter_specialUnitary (hT a)
    ((mem_lieAlgebra_specialUnitary _).1 (T a).2)) f

/-- **The unique electric ground state of an `SU(N)` link**: `E² f = 0` if and only if `f` is
constant. -/
theorem casimir_eq_zero_iff_specialUnitary [DecidableEq ι] (hTb : IsColourBasis T)
    (hT : ∀ a, (T a).1.IsHermitian) (f : Space (specialUnitaryHom n)) :
    casimir T f = 0 ↔ ∃ c, f = algebraMap ℂ _ c := by
  let _ : MeasurableSpace (specialUnitaryGroup n ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup n ℂ) := ⟨rfl⟩
  exact casimir_eq_zero_iff (Measure.haarMeasure ⊤) continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup isExponential_specialUnitary hTb hT
    (fun a ↦ exists_isOneParameter_specialUnitary (hT a)
      ((mem_lieAlgebra_specialUnitary _).1 (T a).2)) f

end SpecialUnitary

section Unitary

variable {T : ι → lieAlgebra (unitaryHom n)}

/-- **The electric energy of a `U(N)` link is a sum of squares** in `L²(U(N))`. -/
theorem haarInner_casimir_unitary (μ : Measure (unitaryGroup n ℂ)) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] (hT : ∀ a, (T a).1.IsHermitian) (f : Space (unitaryHom n)) :
    haarInner μ continuous_unitaryHom unitaryHom_mem_unitaryGroup f (casimir T f) =
      ∑ a, haarInner μ continuous_unitaryHom unitaryHom_mem_unitaryGroup
        (leftGen _ (T a) f) (leftGen _ (T a) f) :=
  haarInner_casimir μ _ _ hT (fun a ↦ exists_isOneParameter_unitary (hT a)) f

/-- **The unique electric ground state of a `U(N)` link**: `E² f = 0` if and only if `f` is
constant. -/
theorem casimir_eq_zero_iff_unitary [DecidableEq ι] (hTb : IsColourBasis T)
    (hT : ∀ a, (T a).1.IsHermitian) (f : Space (unitaryHom n)) :
    casimir T f = 0 ↔ ∃ c, f = algebraMap ℂ _ c :=
  casimir_eq_zero_iff (unitaryHaar n) continuous_unitaryHom unitaryHom_mem_unitaryGroup
    isExponential_unitary hTb hT (fun a ↦ exists_isOneParameter_unitary (hT a)) f

end Unitary

end RepFunctions

end LGT

end
