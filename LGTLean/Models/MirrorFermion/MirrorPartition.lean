/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.OverlapBasis
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Mirror fermions coupled to an `SO(6)` vector spin field: the partition function is positive

In the model of Y. Kikukawa, arXiv:1710.11101v4, `mirrorGWF2-replace3.tex`, lines 3522–3556, the
partition function of the mirror sector at zero gauge coupling and large Yukawa coupling is

  `⟨1⟩_M = ∫ D[E] det (u† i Γ⁶ Γ^a E^a u)`,

the integral over the unit vectors `E(x) ∈ S⁵`, one for each site. The determinant is not negative
by `LGT.MirrorFermion.exists_det_overlapBasis_eq_ofReal`, continuous in `E`, and equal to `1` for
`E^a(x) = δ^{a6}`. So the partition function is a positive real number
(`LGT.MirrorFermion.mirrorPartition_pos`).
-/

open Matrix ComplexConjugate MeasureTheory
open scoped Kronecker

noncomputable section

namespace LGT

namespace MirrorFermion

variable {N : ℕ} [NeZero N]

/-- The spin fields: a unit vector of `ℝ⁶` at every site. -/
abbrev SpinField (N : ℕ) : Type :=
  Site N → Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1

/-- The product of the surface measures of the spheres. -/
def spinMeasure (N : ℕ) [NeZero N] : Measure (SpinField N) :=
  Measure.pi fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere

instance : IsFiniteMeasure (spinMeasure N) := by
  rw [spinMeasure]
  infer_instance

instance : (spinMeasure N).IsOpenPosMeasure := by
  rw [spinMeasure]
  infer_instance

/-- The determinant of the mirror fermions in the spin field `E`, for the basis of the source. -/
def mirrorDet (a : Fin 2) (m₀ : ℝ) (E : SpinField N) : ℂ :=
  (vectorSpinMatrix (overlapBasis a m₀) fun x i ↦ (E x).val i).det

/-- **The partition function of the mirror sector.** -/
def mirrorPartition (N : ℕ) [NeZero N] (a : Fin 2) (m₀ : ℝ) : ℂ :=
  ∫ E, mirrorDet a m₀ E ∂spinMeasure N

theorem exists_mirrorDet_eq_ofReal (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2) (E : SpinField N) :
    ∃ r : ℝ, 0 ≤ r ∧ mirrorDet a m₀ E = r :=
  exists_det_overlapBasis_eq_ofReal a h₂ fun x ↦ by
    have h : ‖(E x).val‖ = 1 := by simp
    have h' := EuclideanSpace.norm_sq_eq (E x).val
    rw [h] at h'
    simpa using h'.symm

theorem continuous_mirrorDet (a : Fin 2) (m₀ : ℝ) :
    Continuous (mirrorDet a m₀ : SpinField N → ℂ) := by
  have h : ∀ (y : Site N × Fin 2) (i : Fin 6), Continuous fun E : SpinField N ↦
      (((E y.1).val i : ℝ) : ℂ) := fun y i ↦ by fun_prop
  refine Continuous.matrix_det ?_
  refine (continuous_const.matrix_mul (Continuous.matrix_blockDiagonal ?_)).matrix_mul
    continuous_const
  refine continuous_pi fun y ↦ ?_
  have h' : Continuous fun E : SpinField N ↦
      spinor ((E y.1).val (Fin.last 5)) fun j ↦ (E y.1).val j.castSucc := by
    simp only [spinor]
    have h2 : Continuous fun E : SpinField N ↦
        ∑ j : Fin 5, (((E y.1).val j.castSucc : ℝ) : ℂ) • gammaFive j :=
      continuous_finsetSum _ fun j _ ↦ (h y j.castSucc).smul continuous_const
    exact ((h y _).smul continuous_const).sub (h2.const_smul Complex.I)
  exact h'.const_smul Complex.I

/-- The constant spin field `E^a(x) = δ^{a6}`. -/
def constantField (N : ℕ) : SpinField N :=
  fun _ ↦ ⟨EuclideanSpace.single (Fin.last 5) 1, by simp⟩

theorem mirrorDet_constantField (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2) :
    mirrorDet a m₀ (constantField N) = 1 := by
  have h1 : (fun y : Site N × Fin 2 ↦ Complex.I •
      spinor ((constantField N y.1).val (Fin.last 5))
        fun j ↦ (constantField N y.1).val j.castSucc) =
      Complex.I • 1 := by
    funext y
    have h0 : ∀ j : Fin 5, (constantField N y.1).val j.castSucc = 0 := fun j ↦ by
      rw [constantField, PiLp.single_apply, ite_eq_right (Fin.castSucc_ne_last j)]
    have h1 : (constantField N y.1).val (Fin.last 5) = 1 := by
      rw [constantField, PiLp.single_apply, ite_eq_left rfl]
    simp only [spinor, h0, h1]
    simp
  rw [mirrorDet, vectorSpinMatrix, h1, blockDiagonal_smul, blockDiagonal_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, conjTranspose_kronecker, ← mul_kronecker_mul,
    overlapBasis_orthonormal a h₂, conjTranspose_one, Matrix.one_mul, one_kronecker_one, det_smul,
    det_one, mul_one]
  have h2 : Fintype.card (Flavour × Site N) = 4 * Fintype.card (Site N) := by simp
  rw [h2, pow_mul, Complex.I_pow_four, one_pow]

/-- **The partition function of the mirror sector is positive** at zero gauge coupling, on every
`N × N` lattice with periodic (`a = 0`) or antiperiodic (`a = 1`) boundary condition. Source:
arXiv:1710.11101v4, `mirrorGWF2-replace3.tex`, lines 3522–3556. -/
theorem mirrorPartition_pos (N : ℕ) [NeZero N] (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2) :
    ∃ r : ℝ, 0 < r ∧ mirrorPartition N a m₀ = r := by
  choose f hf0 hf using exists_mirrorDet_eq_ofReal (N := N) a h₂
  have hfc : Continuous f := by
    have : f = fun E ↦ (mirrorDet a m₀ E).re := funext fun E ↦ by rw [hf, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp (continuous_mirrorDet a m₀)
  refine ⟨∫ E, f E ∂spinMeasure N, ?_, ?_⟩
  · refine integral_pos_of_integrable_nonneg_ne_zero (x := constantField N) hfc
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) hf0 fun h ↦ ?_
    have h1 := hf (constantField N)
    rw [mirrorDet_constantField a h₂, h] at h1
    simp at h1
  · exact (integral_congr_ae (Filter.Eventually.of_forall hf)).trans integral_complex_ofReal

end MirrorFermion

end LGT

end
