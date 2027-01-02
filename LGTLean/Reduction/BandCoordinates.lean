/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochGram
import LGTLean.Reduction.BandRepresentation

/-!
# Identification of the matrix in a local basis

The Hermitian matrix in orthonormal coordinates and the matrix in the basis of local
projections need not agree entry by entry. They are similar almost everywhere. The
similarity is given by the columns of the projections in the unitary representation.
The only matrix equation to check involves scalar products of translates.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Scalar products with a vector of the reference cell. -/
def bandCorrelation (g w : (Fin D → ℤ) × Q → K) (i j : Q) (n : Fin D → ℤ) : ℂ :=
  ⟪g (0, i), w (n, j)⟫_ℂ

variable {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {δ γ c C : ℝ}
  {s g y : (Fin D → ℤ) × Q → K} [Fintype Q] [DecidableEq Q]
  {V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K} {A : B →L[ℂ] B} {U : B ≃ₗᵢ[ℂ] BlochSpace D Q}
  {S F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}

/-- **Momentum coordinates in the original local basis.** `W` sends the projections
themselves to the Fourier waves. `P` converts to orthonormal coordinates. -/
structure IsBandCoordinates (A : B →L[ℂ] B) (U : B ≃ₗᵢ[ℂ] BlochSpace D Q)
    (S F : UnitAddTorus (Fin D) → Matrix Q Q ℂ) (p : (Fin D → ℤ) × Q → B)
    (W : B ≃L[ℂ] BlochSpace D Q) (P : UnitAddTorus (Fin D) → Matrix Q Q ℂ) : Prop where
  wave : ∀ j, W (p j) = BlochSpace.wave j
  measurable : ∀ i j, AEMeasurable (fun t ↦ P t i j) (momentumMeasure D)
  similar : ∀ᵐ t ∂momentumMeasure D, IsUnit (P t).det ∧ S t * P t = P t * F t
  change : ∀ x, ∀ᵐ t ∂momentumMeasure D, (U x t).ofLp = P t *ᵥ (W x t).ofLp
  multiply : ∀ x, ∀ᵐ t ∂momentumMeasure D, (W (A x) t).ofLp = F t *ᵥ (W x t).ofLp

variable [CompleteSpace K]

private theorem IsLocalBandBasis.exists_wave_map (h : IsLocalBandBasis A' M B s g y δ γ c C)
    (U : B ≃ₗᵢ[ℂ] BlochSpace D Q) :
    ∃ T : BlochSpace D Q ≃L[ℂ] BlochSpace D Q, ∀ p, T (BlochSpace.wave p) = U ⟨g p, h.mem p⟩ := by
  obtain ⟨R, hR⟩ := h.exists_synthesis
  let b : HilbertBasis ((Fin D → ℤ) × Q) ℂ (BlochSpace D Q) := BlochSpace.basis
  refine ⟨(b.repr.toContinuousLinearEquiv.trans R).trans U.toContinuousLinearEquiv, fun p ↦ ?_⟩
  change U (R (b.repr (BlochSpace.wave p))) = _
  rw [← BlochSpace.basis_apply, b.repr_self]
  refine congrArg U (Subtype.ext ?_)
  have h₁ := (hR (lp.single 2 p 1)).tsum_eq
  rw [tsum_eq_single p (fun j hj ↦ by rw [lp.single_apply_ne _ _ _ hj, zero_smul]),
    lp.single_apply_self, one_smul] at h₁
  exact h₁.symm

/-- **The same band in two coordinate systems.** A matrix `F` solving the Gram
equation represents the Hamiltonian in the basis of projected excitations. In the
unitary coordinates the Hermitian matrix is similar to `F` almost everywhere. -/
theorem IsLocalBandBasis.exists_coordinates (h : IsLocalBandBasis A' M B s g y δ γ c C)
    (hr : IsBandRepresentation A' B δ V A U S)
    (hg : ∀ z x q, V z (g (x, q)) = g (x + z, q))
    (hy : ∀ z x q, V z (y (x, q)) = y (x + z, q))
    (hs : ∀ i j, Summable (bandCorrelation g g i j))
    (hh : ∀ i j, Summable (bandCorrelation g y i j))
    (hF : ∀ t, BlochSpace.series (bandCorrelation g g) t * F t =
      BlochSpace.series (bandCorrelation g y) t) :
    ∃ (W : B ≃L[ℂ] BlochSpace D Q) (P : UnitAddTorus (Fin D) → Matrix Q Q ℂ),
      IsBandCoordinates A U S F (fun j ↦ ⟨g j, h.mem j⟩) W P := by
  let p := fun j ↦ (⟨g j, h.mem j⟩ : B)
  let v := fun i ↦ U (p (0, i))
  let w := fun i ↦ U (A (p (0, i)))
  obtain ⟨T, hT⟩ := h.exists_wave_map U
  have ht : IsMatrixMultiplier (LinearIsometryEquiv.refl ℂ _) T (BlochSpace.columns v) := by
    refine BlochSpace.multiplier_of_wave T.toContinuousLinearMap v fun x q ↦ ?_
    have he : (⟨V x (p (0, q)), hr.shift_mem x _⟩ : B) = p (x, q) :=
      Subtype.ext (by change V x (g (0, q)) = _; rw [hg, zero_add])
    change ∀ᵐ t ∂momentumMeasure D, T (BlochSpace.wave (x, q)) t = _
    rw [hT, show (⟨g (x, q), _⟩ : B) = _ from he.symm]
    exact hr.shift x (p (0, q))
  have hs₁ (i j n) : ⟪T (BlochSpace.wave (-n, i)), v j⟫_ℂ = bandCorrelation g g i j n := by
    unfold v
    rw [hT, U.inner_map_map]
    change ⟪g (-n, i), g (0, j)⟫_ℂ = _
    rw [← (V n).inner_map_map, hg, hg, neg_add_cancel, zero_add]
    rfl
  have hs₂ (i j n) : ⟪T (BlochSpace.wave (-n, i)), w j⟫_ℂ = bandCorrelation g y i j n := by
    have he : (A (p (0, j)) : K) = y (0, j) :=
      A'.mem_graph_snd_inj (hr.graph _) (h.graph _) rfl
    unfold w
    rw [hT, U.inner_map_map]
    change ⟪g (-n, i), (A (p (0, j)) : K)⟫_ℂ = _
    rw [he, ← (V n).inner_map_map, hg, hy, neg_add_cancel, zero_add]
    rfl
  have hi := BlochSpace.intertwine_of_series (T := T) (w := w) (S := S)
    ht (fun j ↦ hr.multiply (p (0, j))) hs hh hs₁ hs₂ hF
  let W := U.toContinuousLinearEquiv.trans T.symm
  have hW (x : B) : T (W x) = U x := T.apply_symm_apply _
  have hp (x : B) : ∀ᵐ t ∂momentumMeasure D,
      (U x t).ofLp = BlochSpace.columns v t *ᵥ (W x t).ofLp := by
    rw [← hW]
    exact ht (W x)
  refine ⟨W, BlochSpace.columns v, fun j ↦ T.injective ((hW _).trans (hT j).symm),
    BlochSpace.measurable_columns v, hi, hp, fun x ↦ ?_⟩
  filter_upwards [hi, hp x, hp (A x), hr.multiply x] with t ht hx hy ha
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ht.1)
  rw [← hy, ha, hx, mulVec_mulVec, ht.2, mulVec_mulVec]

end LGT

end
