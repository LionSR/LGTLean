/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactSelection
import LGTLean.Reduction.PacketWeights
import QICLean.Probability.Haar.UnitaryHaar
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed

/-!
# A measurable frame of Bloch eigenvectors

A unitary matrix diagonalizes a given matrix at prescribed levels
if it solves a closed system of equations. The group is compact,
so such a matrix can be chosen measurably. This makes it possible
to construct packets with prescribed energy distributions.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The indexing used to pass from the sorted list to matrix coordinates. -/
def levelIndex (Q : Type*) [Fintype Q] : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

open scoped Matrix.Norms.Frobenius in
private theorem choose_frame (Q : Type*) [Fintype Q] [DecidableEq Q] :
    ∃ U : Matrix Q Q ℂ × (Q → ℝ) → unitaryGroup Q ℂ, Measurable U ∧
      ∀ p, (∃ V : unitaryGroup Q ℂ,
        p.1 * (V : Matrix Q Q ℂ) = V.val * diagonal (fun i ↦ (p.2 i : ℂ))) →
          p.1 * (U p).val = (U p).val * diagonal (fun i ↦ (p.2 i : ℂ)) := by
  let C := {p : (Matrix Q Q ℂ × (Q → ℝ)) × unitaryGroup Q ℂ |
    p.1.1 * p.2.val = p.2.val * diagonal (fun i ↦ (p.1.2 i : ℂ))}
  have hC : IsClosed C := by
    refine isClosed_eq ((continuous_fst.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)) ?_
    exact (continuous_subtypeVal.comp continuous_snd).matrix_mul
      (Continuous.matrix_diagonal (continuous_pi fun i ↦ by fun_prop))
  have hc : CompactSpace (unitaryGroup Q ℂ) := inferInstance
  exact @exists_measurable_of_closed_relation _ _ _ _ _ ⟨rfl⟩ _ hc _ _ _ hC

theorem aemeasurable_matrix : AEMeasurable R.matrix (momentumMeasure D) := by
  have hm (i j) : AEMeasurable (fun t ↦ R.matrix t i j) (momentumMeasure D) :=
    (R.representation.measurable i j).add aemeasurable_const
  let F (t) := Matrix.of fun i j ↦ (hm i j).mk (fun u ↦ R.matrix u i j) t
  have hF : Measurable F := Matrix.measurable_iff.mpr fun i j ↦ (hm i j).measurable_mk
  refine hF.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hm i j).ae_eq_mk] with t ht
  exact Matrix.ext fun i j ↦ (ht i j).symm

/-- A measurable unitary frame for the sorted energy levels.
No continuity of this frame is asserted. -/
theorem exists_packet_frame (hE : IsOrderedBlochSpectrum A E) :
    ∃ U : UnitAddTorus (Fin D) → unitaryGroup Q ℂ, Measurable U ∧
      ∀ᵐ t ∂momentumMeasure D, R.matrix t * (U t).val =
        (U t).val * diagonal (fun i ↦ (E (physicalMomentum t) (levelIndex Q i) : ℂ)) := by
  obtain ⟨V, hV, he⟩ := choose_frame Q
  let F := R.aemeasurable_matrix.mk R.matrix
  let G := fun t i ↦ E (physicalMomentum t) (levelIndex Q i)
  have hg : Measurable G := Measurable.of_eval fun i ↦
    ((continuous_apply _).comp hE.continuous).measurable.comp measurable_physicalMomentum
  refine ⟨fun t ↦ V (F t, G t), hV.comp (R.aemeasurable_matrix.measurable_mk.prodMk hg), ?_⟩
  filter_upwards [R.aemeasurable_matrix.ae_eq_mk, R.hermitian, R.similar] with t ht hB hs
  have hc : (R.matrix t).charpoly = (A (physicalMomentum t)).charpoly := by
    rw [← charpoly_inv_mul_mul (N := R.matrix t) hs.1, Matrix.mul_assoc, hs.2,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hs.1, one_mul]
    rfl
  change R.matrix t = F t at ht
  rw [← ht]
  apply he (R.matrix t, G t)
  refine ⟨hB.eigenvectorUnitary, ?_⟩
  let W : Matrix Q Q ℂ := hB.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.prop
  have ha : R.matrix t = W * diagonal (fun i ↦ (G t i : ℂ)) * Wᴴ := by
    unfold G
    rw [hE.eq_eigenvalues₀ hB hc]
    exact hB.spectral_theorem
  change R.matrix t * W = W * diagonal (fun i ↦ (G t i : ℂ))
  rw [ha, Matrix.mul_assoc, hW, Matrix.mul_one]

end LGT.OneParticleBand
