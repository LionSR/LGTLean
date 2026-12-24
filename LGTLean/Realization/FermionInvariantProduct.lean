/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.DirectSum
import LGTLean.Realization.FermionInvariant
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Invariant vectors for a product of compact groups

For each `e` in a finite set let a compact group `G_e` act linearly on the fermionic modes `m_e`.
The product `∏_e G_e` acts on all modes together (`LGT.FermionFock.piHom`).

* The dimension of the space of invariant vectors of the Fock space of all modes is the product of
  those of the single factors (`LGT.FermionFock.finrank_invariants_piHom`).
* The same holds for the operators that commute with the action
  (`LGT.FermionFock.finrank_fockCommutant_piHom`), that is, for the invariant vectors of
  `D ⊕ D^∨`.

Proof: `det(1 + ⨁_e D_e(g_e)) = ∏_e det(1 + D_e(g_e))`, and the integral over the product is the
product of the integrals. The groups need not be second countable.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace FermionFock

private theorem finrank_fockCommutant_of_linearOrder {G n : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
    (hD : ManyBody.CoordBounded fun g ↦ D g)
    (hD' : ManyBody.CoordBounded fun g ↦ dualHom D g) :
    (Module.finrank ℂ (fockCommutant D) : ℂ) =
      ∫ g, (1 + D g).det * (1 + dualHom D g).det ∂μ := by
  rw [(invariantsEquivCommutant D).finrank_eq,
    finrank_invariants_eq_integral_of_coordBounded (μ := μ)]
  · refine integral_congr_ae (.of_forall fun g ↦ ?_)
    change (1 + fromBlocks (D g) 0 0 (dualHom D g)).det = _
    rw [← fromBlocks_one, fromBlocks_add, zero_add, det_fromBlocks_zero₂₁]
  · refine ManyBody.coordBounded_matrix fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · exact hD.map (Matrix.entryLinearMap ℂ ℂ i j)
    · exact ManyBody.coordBounded_const 0
    · exact ManyBody.coordBounded_const 0
    · exact hD'.map (Matrix.entryLinearMap ℂ ℂ i j)

/-- The dimension of the commutant as an integral, for a representation with bounded measurable
entries. -/
theorem finrank_fockCommutant_eq_integral_of_coordBounded {G n : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [Fintype n] [h : DecidableEq n] {D : G →* Matrix n n ℂ}
    (hD : ManyBody.CoordBounded fun g ↦ D g)
    (hD' : ManyBody.CoordBounded fun g ↦ dualHom D g) :
    (Module.finrank ℂ (fockCommutant D) : ℂ) =
      ∫ g, (1 + D g).det * (1 + dualHom D g).det ∂μ := by
  let o := LinearOrder.lift' _ (Fintype.equivFin n).injective
  obtain rfl : h = o.toDecidableEq := Subsingleton.elim _ _
  exact finrank_fockCommutant_of_linearOrder hD hD'

variable {E : Type*} [Fintype E] [DecidableEq E] {G : E → Type*} [∀ e, Group (G e)]
  {m : E → Type*} [∀ e, Fintype (m e)] [∀ e, DecidableEq (m e)]

/-- **The action of a product of groups on the modes of all factors.** -/
def piHom (D : ∀ e, G e →* Matrix (m e) (m e) ℂ) :
    (∀ e, G e) →* Matrix (Σ e, m e) (Σ e, m e) ℂ where
  toFun g := blockDiagonal' fun e ↦ D e (g e)
  map_one' := by
    simp only [Pi.one_apply, map_one]
    exact blockDiagonal'_one
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul]
    exact blockDiagonal'_mul _ _

theorem piHom_apply (D : ∀ e, G e →* Matrix (m e) (m e) ℂ) (g : ∀ e, G e) :
    piHom D g = blockDiagonal' fun e ↦ D e (g e) :=
  rfl

theorem dualHom_piHom (D : ∀ e, G e →* Matrix (m e) (m e) ℂ) :
    dualHom (piHom D) = piHom fun e ↦ dualHom (D e) :=
  MonoidHom.ext fun g ↦ by
    rw [dualHom_apply, piHom_apply, blockDiagonal'_transpose]
    rfl

theorem det_one_add_piHom (D : ∀ e, G e →* Matrix (m e) (m e) ℂ) (g : ∀ e, G e) :
    (1 + piHom D g).det = ∏ e, (1 + D e (g e)).det := by
  rw [piHom_apply, ← blockDiagonal'_one, ← blockDiagonal'_add]
  exact det_blockDiagonal'_eq_prod _

theorem coordBounded_piHom [∀ e, MeasurableSpace (G e)] {D : ∀ e, G e →* Matrix (m e) (m e) ℂ}
    (hD : ∀ e, ManyBody.CoordBounded fun g ↦ D e g) :
    ManyBody.CoordBounded fun g ↦ piHom D g := by
  refine ManyBody.coordBounded_matrix fun ⟨e, i⟩ ⟨e', j⟩ ↦ ?_
  by_cases h : e = e'
  · subst h
    simp only [piHom_apply, blockDiagonal'_apply_eq]
    exact ((hD e).comp (measurable_pi_apply e)).map (Matrix.entryLinearMap ℂ ℂ i j)
  · simp only [piHom_apply, blockDiagonal'_apply_ne _ _ _ h]
    exact ManyBody.coordBounded_const 0

variable [∀ e, TopologicalSpace (G e)] [∀ e, IsTopologicalGroup (G e)] [∀ e, CompactSpace (G e)]
  {D : ∀ e, G e →* Matrix (m e) (m e) ℂ}

/-- **The number of invariant vectors of a product of compact groups is the product of the numbers
of the factors.** -/
theorem finrank_invariants_piHom (hD : ∀ e, Continuous (D e)) :
    Module.finrank ℂ (fockRep (piHom D)).invariants =
      ∏ e, Module.finrank ℂ (fockRep (D e)).invariants := by
  let : ∀ e, MeasurableSpace (G e) := fun e ↦ borel (G e)
  have : ∀ e, BorelSpace (G e) := fun e ↦ ⟨rfl⟩
  let μ : ∀ e, Measure (G e) := fun e ↦ Measure.haarMeasure ⊤
  have : ∀ e, IsProbabilityMeasure (μ e) := fun e ↦ ⟨Measure.haarMeasure_self⟩
  refine Nat.cast_injective (R := ℂ) ?_
  rw [Nat.cast_prod, finrank_invariants_eq_integral_of_coordBounded (μ := Measure.pi μ)
    (coordBounded_piHom fun e ↦ coordBounded_matrix_of_continuous (hD e))]
  simp only [det_one_add_piHom, finrank_invariants_eq_integral (μ := μ _) (hD _)]
  exact integral_fintype_prod_eq_prod fun e g ↦ (1 + D e g).det

/-- **The dimension of the commutant of a product of compact groups is the product of the
dimensions of the factors.** -/
theorem finrank_fockCommutant_piHom (hD : ∀ e, Continuous (D e)) :
    Module.finrank ℂ (fockCommutant (piHom D)) =
      ∏ e, Module.finrank ℂ (fockCommutant (D e)) := by
  let : ∀ e, MeasurableSpace (G e) := fun e ↦ borel (G e)
  have : ∀ e, BorelSpace (G e) := fun e ↦ ⟨rfl⟩
  let μ : ∀ e, Measure (G e) := fun e ↦ Measure.haarMeasure ⊤
  have : ∀ e, IsProbabilityMeasure (μ e) := fun e ↦ ⟨Measure.haarMeasure_self⟩
  have h1 : ∀ e, ManyBody.CoordBounded fun g ↦ D e g := fun e ↦
    coordBounded_matrix_of_continuous (hD e)
  have h2 : ∀ e, ManyBody.CoordBounded fun g ↦ dualHom (D e) g := fun e ↦
    coordBounded_matrix_of_continuous ((hD e).comp continuous_inv).matrix_transpose
  refine Nat.cast_injective (R := ℂ) ?_
  rw [Nat.cast_prod, finrank_fockCommutant_eq_integral_of_coordBounded (μ := Measure.pi μ)
    (coordBounded_piHom h1) (by rw [dualHom_piHom]; exact coordBounded_piHom h2)]
  simp only [dualHom_piHom, det_one_add_piHom, ← Finset.prod_mul_distrib,
    finrank_fockCommutant_eq_integral_of_coordBounded (μ := μ _) (h1 _) (h2 _)]
  exact integral_fintype_prod_eq_prod fun e g ↦ (1 + D e g).det * (1 + dualHom (D e) g).det

end FermionFock

end LGT

end
