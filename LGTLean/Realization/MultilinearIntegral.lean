/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrating a multilinear expression factor by factor

For a multilinear map `M` of finite-dimensional spaces and integrable functions `f_e`, each of its
own variable, `∫ M((f_e(g_e))_e) Π dμ(g_e) = M((∫ f_e dμ)_e)`
(`ManyBody.integral_multilinearMap`). In particular a product of commuting operators
that depend on independent variables is averaged factor by factor inside any linear functional
(`ManyBody.integral_apply_noncommProd`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory

noncomputable section

namespace ManyBody

variable {E X : Type*} [Fintype E] [MeasurableSpace X] {μ : E → Measure X} [∀ e, SigmaFinite (μ e)]

section Multilinear

variable {W : E → Type*} [∀ e, NormedAddCommGroup (W e)] [∀ e, NormedSpace ℂ (W e)]
  [∀ e, FiniteDimensional ℂ (W e)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [∀ e, SigmaFinite (μ e)] [MeasurableSpace X] in
/-- A multilinear map in coordinates. -/
private theorem multilinearMap_eq_sum [DecidableEq E] (M : MultilinearMap (.id ℂ) W F)
    (w : ∀ e, W e) :
    M w = ∑ i : ∀ e, Fin (Module.finrank ℂ (W e)),
      (∏ e, (Module.finBasis ℂ (W e)).coord (i e) (w e)) •
        M fun e ↦ Module.finBasis ℂ (W e) (i e) := by
  have h : w = fun e ↦ ∑ i, (Module.finBasis ℂ (W e)).coord i (w e) • Module.finBasis ℂ (W e) i :=
    funext fun e ↦ ((Module.finBasis ℂ (W e)).sum_repr (w e)).symm
  conv_lhs => rw [h, M.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ M.map_smul_univ _ _

omit [Fintype E] [∀ e, SigmaFinite (μ e)] in
private theorem integrable_coord {f : ∀ e, X → W e} (hf : ∀ e, Integrable (f e) (μ e)) (e : E)
    (i : Fin (Module.finrank ℂ (W e))) :
    Integrable (fun x ↦ (Module.finBasis ℂ (W e)).coord i (f e x)) (μ e) :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ (W e)).coord i)).integrable_comp (hf e)

/-- A multilinear expression in integrable functions of independent variables is integrable. -/
theorem integrable_multilinearMap (M : MultilinearMap (.id ℂ) W F) {f : ∀ e, X → W e}
    (hf : ∀ e, Integrable (f e) (μ e)) :
    Integrable (fun g : E → X ↦ M fun e ↦ f e (g e)) (Measure.pi μ) := by
  classical
  simp only [multilinearMap_eq_sum M fun e ↦ f e _]
  exact integrable_finsetSum _ fun i _ ↦
    (Integrable.fintype_prod fun e ↦ integrable_coord hf e (i e)).smul_const _

/-- **The integral of a multilinear expression in functions of independent variables is the
expression in their integrals.** -/
theorem integral_multilinearMap [CompleteSpace F] (M : MultilinearMap (.id ℂ) W F)
    {f : ∀ e, X → W e} (hf : ∀ e, Integrable (f e) (μ e)) :
    ∫ g, M (fun e ↦ f e (g e)) ∂Measure.pi μ = M fun e ↦ ∫ x, f e x ∂μ e := by
  classical
  have (e : E) : CompleteSpace (W e) := FiniteDimensional.completeSpace ℂ (W e)
  have hcoord : ∀ e i, (Module.finBasis ℂ (W e)).coord i (∫ x, f e x ∂μ e) =
      ∫ x, (Module.finBasis ℂ (W e)).coord i (f e x) ∂μ e := fun e i ↦
    ((LinearMap.toContinuousLinearMap
      ((Module.finBasis ℂ (W e)).coord i)).integral_comp_comm (hf e)).symm
  rw [multilinearMap_eq_sum M fun e ↦ ∫ x, f e x ∂μ e]
  simp only [hcoord]
  simp only [multilinearMap_eq_sum M fun e ↦ f e _]
  rw [integral_finsetSum _ fun i _ ↦
    (Integrable.fintype_prod fun e ↦ integrable_coord hf e (i e)).smul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const]
  exact congrArg (· • _) (integral_fintype_prod_eq_prod fun e x ↦
    (Module.finBasis ℂ (W e)).coord (i e) (f e x))

end Multilinear

section Product

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℂ A] in
/-- A linear functional of the product of commuting operators is the restriction of a multilinear
map, the product in some order. -/
private theorem exists_multilinearMap (φ : A →ₗ[ℂ] F) :
    ∃ M : MultilinearMap (.id ℂ) (fun _ : E ↦ A) F, ∀ (w : E → A)
      (h : ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦ Commute (w e) (w e')),
      φ (Finset.univ.noncommProd w h) = M w := by
  classical
  let σ := (Fintype.equivFin E).symm
  refine ⟨φ.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr σ),
    fun w h ↦ ?_⟩
  have hl : (List.ofFn σ).toFinset = Finset.univ := by
    ext e
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact σ.surjective e
  have h' := Finset.noncommProd_toFinset (List.ofFn σ) w (by rwa [hl])
    (List.nodup_ofFn.mpr σ.injective)
  rw [List.map_ofFn] at h'
  exact congrArg φ ((Finset.noncommProd_congr hl.symm (fun _ _ ↦ rfl) h).trans h')

/-- A linear functional of the product of commuting integrable operators that depend on independent
variables is integrable. -/
theorem integrable_apply_noncommProd (φ : A →ₗ[ℂ] F) {f : E → X → A}
    (hf : ∀ e, Integrable (f e) (μ e))
    (h1 : ∀ g : E → X, ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (f e (g e)) (f e' (g e'))) :
    Integrable (fun g : E → X ↦ φ (Finset.univ.noncommProd (fun e ↦ f e (g e)) (h1 g)))
      (Measure.pi μ) := by
  obtain ⟨M, hM⟩ := exists_multilinearMap (E := E) φ
  simp only [hM]
  exact integrable_multilinearMap M hf

/-- **A product of commuting operators depending on independent variables is averaged factor by
factor**, inside a linear functional. -/
theorem integral_apply_noncommProd [CompleteSpace F] (φ : A →ₗ[ℂ] F) {f : E → X → A}
    (hf : ∀ e, Integrable (f e) (μ e))
    (h1 : ∀ g : E → X, ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (f e (g e)) (f e' (g e')))
    (h2 : ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (∫ x, f e x ∂μ e) (∫ x, f e' x ∂μ e')) :
    ∫ g, φ (Finset.univ.noncommProd (fun e ↦ f e (g e)) (h1 g)) ∂Measure.pi μ =
      φ (Finset.univ.noncommProd (fun e ↦ ∫ x, f e x ∂μ e) h2) := by
  obtain ⟨M, hM⟩ := exists_multilinearMap (E := E) φ
  simp only [hM]
  exact integral_multilinearMap M hf

end Product

end ManyBody

end
