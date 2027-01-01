/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ResolvedWeight
import LGTLean.Net.PermutationResolution
import LGTLean.Realization.ConjugateLink
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Reality of the occupation and block weights

Every permutation is conjugate to its inverse, so the central projectors have
real coefficients. Entrywise conjugation on all links then takes the integrand
to its complex conjugate and preserves the product Haar measure. Consequently
the absolute partition functions compare positive and negative real terms.
-/

open MeasureTheory Finset Matrix LGT.RepFunctions

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

theorem block_real {T : Type*} [Finite T]
    (b : Block (Equiv.Perm T)) (σ : Equiv.Perm T) :
    (starRingEnd ℂ) (b.val.coeff σ) = b.val.coeff σ := by
  classical
  let := Fintype.ofFinite T
  exact PermutationRepresentation.central_coeff_conj b.val b.property.commute b.property.idem
    (Equiv.Perm.isConj_of_cycleType_eq (Equiv.Perm.cycleType_inv σ).symm)

private theorem conjugate_resolvedIntegrand (n nbar : Plaquette d L → ℕ) (r : Labels n nbar)
    (U : Link d L → SU N) :
    (starRingEnd ℂ) (resolvedIntegrand (Copies.face (n := n) (nbar := nbar)) (fun e ↦ (r e).val)
      (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))) =
    resolvedIntegrand (Copies.face (n := n) (nbar := nbar)) (fun e ↦ (r e).val)
      (fun e ↦ (specialUnitaryConj (Fin N) (U e) : Matrix (Fin N) (Fin N) ℂ)) := by
  have he (g : SU N) (i j : Fin N) :
      (specialUnitaryConj (Fin N) g : Matrix (Fin N) (Fin N) ℂ) i j =
        (starRingEnd ℂ) ((g : Matrix (Fin N) (Fin N) ℂ) i j) := rfl
  simp only [resolvedIntegrand, insertion, backward, map_sum, map_mul, map_prod,
    block_real, he, apply_ite (starRingEnd ℂ), map_one, Complex.star_def]

/-- **Every resolved weight is real**, with no restriction on the number of
copies of any oriented plaquette. -/
theorem resolvedWeight_real (N : ℕ) (n nbar : Plaquette d L → ℕ) (r : Labels n nbar) :
    (resolvedWeight N n nbar r).im = 0 := by
  let θ := specialUnitaryConj (Fin N)
  have hθ : MeasurePreserving θ (haar N) (haar N) :=
    MonoidHom.measurePreserving continuous_specialUnitaryConj surjective_specialUnitaryConj rfl
  let F (U : Link d L → SU N) := fun e ↦ θ (U e)
  have hF : MeasurePreserving F (linkMeasure N _) (linkMeasure N _) :=
    measurePreserving_pi _ _ (fun _ ↦ hθ)
  let f (U : Link d L → SU N) :=
    resolvedIntegrand (Copies.face (n := n) (nbar := nbar)) (fun e ↦ (r e).val)
      (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))
  have hi : AEStronglyMeasurable f ((linkMeasure N _).map F) := by
    rw [hF.map_eq]
    exact (integrable_resolvedIntegrand n nbar r).aestronglyMeasurable
  apply Complex.conj_eq_iff_im.mp
  change starRingEnd ℂ (∫ U, f U ∂linkMeasure N _) = ∫ U, f U ∂linkMeasure N _
  rw [← integral_conj]
  refine Eq.trans ?_ ((integral_map hF.measurable.aemeasurable hi).symm.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall (conjugate_resolvedIntegrand n nbar r))
  · rw [hF.map_eq]

theorem weight_real (N : ℕ) (n nbar : Plaquette d L → ℕ) : (weight N n nbar).im = 0 := by
  rw [← sum_resolvedWeight, Complex.im_sum]
  exact sum_eq_zero fun r _ ↦ resolvedWeight_real _ _ _ r

end LGT.DualWeights
