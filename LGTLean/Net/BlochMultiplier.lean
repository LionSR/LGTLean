/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochSpace
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Bloch representation of a bounded translation-invariant operator

A covariant Hilbert basis indexed by `ℤ^D × Q` gives a unitary map onto functions of
momentum with `Q` components. Under this map the translations act by the characters
and a bounded operator commuting with them acts by matrix multiplication. The columns
are simply the transforms of the images of the basis vectors of the reference cell.
-/

open Filter Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody.BlochSpace

variable {D : ℕ} {Q H : Type*} [Fintype Q] [DecidableEq Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unitary Fourier transform with a specified basis of translates. -/
def transform (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H) :
    H ≃ₗᵢ[ℂ] BlochSpace D Q := b.repr.trans basis.repr.symm

@[simp] theorem transform_apply (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H)
    (p : (Fin D → ℤ) × Q) : transform b (b p) = wave p := by
  rw [transform, LinearIsometryEquiv.trans_apply, b.repr_self, HilbertBasis.repr_symm_single,
    basis_apply]

/-- A shift of the Hilbert basis acts by the character at almost every momentum. -/
theorem transform_shift (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H)
    (z : Fin D → ℤ) (V : H ≃ₗᵢ[ℂ] H)
    (hV : ∀ x q, V (b (x, q)) = b (x + z, q)) (w : H) :
    ∀ᵐ t ∂momentumMeasure D, transform b (V w) t = mFourier (-z) t • transform b w t := by
  let U := (transform b).toLinearIsometry.toContinuousLinearMap
  let T := V.toLinearIsometry.toContinuousLinearMap
  suffices h : ∀ᵐ t ∂momentumMeasure D, (U ∘L T) w t =
      (mFourier (-z) t • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ Q)) (U w t) from h
  refine ae_mul_of_total (μ := momentumMeasure D) (E := EuclideanSpace ℂ Q)
    b.dense_span U (U ∘L T)
    (fun t ↦ mFourier (-z) t • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ Q)) ?_ w
  rintro ⟨x, q⟩
  change ∀ᵐ t ∂momentumMeasure D, transform b (V (b (x, q))) t =
    mFourier (-z) t • transform b (b (x, q)) t
  rw [hV, transform_apply, transform_apply]
  filter_upwards [wave_ae (x + z, q), wave_ae (x, q)] with t h₁ h₂
  rw [h₁, h₂, smul_smul]
  simp only [neg_add_rev, mFourier_add]

omit [DecidableEq Q] in
/-- A matrix whose columns are a family of vector-valued functions. -/
def columns (v : Q → BlochSpace D Q) (t : UnitAddTorus (Fin D)) : Matrix Q Q ℂ :=
  Matrix.of fun r q ↦ v q t r

omit [DecidableEq Q] in
theorem measurable_columns (v : Q → BlochSpace D Q) (r q : Q) :
    AEMeasurable (fun t ↦ columns v t r q) (momentumMeasure D) :=
  ((EuclideanSpace.proj (𝕜 := ℂ) r).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (v q))).aemeasurable

/-- Recognize a multiplier from the action of two maps on a common total family. -/
theorem ae_mulVec_of_basis (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H)
    (U F : H →L[ℂ] BlochSpace D Q) (hU : ∀ p, U (b p) = wave p) (v : Q → BlochSpace D Q)
    (hF : ∀ x q, ∀ᵐ t ∂momentumMeasure D, F (b (x, q)) t = mFourier (-x) t • v q t)
    (w : H) : ∀ᵐ t ∂momentumMeasure D, (F w t).ofLp = columns v t *ᵥ (U w t).ofLp := by
  suffices h : ∀ᵐ t ∂momentumMeasure D, F w t =
      toEuclideanCLM (n := Q) (𝕜 := ℂ) (columns v t) (U w t) from
    h.mono fun t ht ↦ congrArg WithLp.ofLp ht
  refine ae_mul_of_total (μ := momentumMeasure D) (E := EuclideanSpace ℂ Q)
    b.dense_span U F (fun t ↦ toEuclideanCLM (n := Q) (𝕜 := ℂ) (columns v t)) ?_ w
  rintro ⟨x, q⟩
  rw [hU]
  filter_upwards [hF x q, wave_ae (x, q)] with t ht ht'
  rw [ht, ht', map_smul]
  refine congrArg (fun u : EuclideanSpace ℂ Q ↦ mFourier (-x) t • u) ?_
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanCLM]
  change _ = columns v t *ᵥ Pi.single q 1
  rw [mulVec_single_one]
  rfl

/-- The matrix of a bounded operator acting on the basis of the reference cell. -/
def symbol (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H) (A : H →L[ℂ] H) :=
  columns fun q ↦ transform b (A (b (0, q)))

theorem measurable_symbol (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H)
    (A : H →L[ℂ] H) (r q : Q) :
    AEMeasurable (fun t ↦ symbol b A t r q) (momentumMeasure D) :=
  measurable_columns (fun q ↦ transform b (A (b (0, q)))) r q

/-- **The Hamiltonian acts by matrix multiplication.** Only commutation with the
translations and their action on the basis are needed. The matrix has exactly `Q`
rows and columns, even at coincident energies. -/
theorem transform_apply_eq_mulVec (b : HilbertBasis ((Fin D → ℤ) × Q) ℂ H)
    (V : (Fin D → ℤ) → H ≃ₗᵢ[ℂ] H)
    (hV : ∀ z x q, V z (b (x, q)) = b (x + z, q))
    (A : H →L[ℂ] H) (hA : ∀ z w, A (V z w) = V z (A w)) (w : H) :
    ∀ᵐ t ∂momentumMeasure D,
      WithLp.ofLp (transform b (A w) t) = symbol b A t *ᵥ WithLp.ofLp (transform b w t) := by
  let U := (transform b).toLinearIsometry.toContinuousLinearMap
  refine ae_mulVec_of_basis b U (U ∘L A) (transform_apply b)
    (fun q ↦ transform b (A (b (0, q)))) ?_ w
  intro x q
  have he : A (b (x, q)) = V x (A (b (0, q))) := by rw [← hA, hV, zero_add]
  rw [ContinuousLinearMap.comp_apply, he]
  exact transform_shift b x (V x) (hV x) (A (b (0, q)))

end ManyBody.BlochSpace

end
