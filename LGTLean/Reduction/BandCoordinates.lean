/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochGram
import LGTLean.Reduction.BandRepresentation

/-!
# The matrix of an operator in a Riesz basis of translates

Let `B` be a spectral subspace of an operator `A'` on `K`, with the vectors `g (n, q)`, `n ∈ ℤ^D`,
`q ∈ Q`, as a Riesz basis (`IsLocalBandBasis`, `LGTLean/Reduction/LocalBandBasis.lean`) and
`y (n, q) = A' g (n, q)`. Let `U` be a unitary from `B` onto `L²(𝕋^D; ℂ^Q)` in which the
translations act by characters and `A'` is the multiplication by a Hermitian matrix `S`
(`IsBandRepresentation`). Write `Ĝ`, `Ŷ` for the Fourier series of the tables `⟪g (0, i), g (n, j)⟫`
and `⟪g (0, i), y (n, j)⟫`.

If the translations permute the `g (n, q)` and the `y (n, q)`, the two tables are summable and `F`
solves `Ĝ(t) F(t) = Ŷ(t)` at every `t`, there is an isomorphism `W` of `B` onto `L²(𝕋^D; ℂ^Q)` that
sends `g (n, q)` to the plane wave of `(n, q)` and in which `A'` is the multiplication by `F`. At
almost every `t` the two coordinates are related by an invertible matrix `P t`, so that `S P = P F`.

## Main definitions

* `LGT.bandCorrelation`: the table of scalar products.
* `LGT.IsBandCoordinates`: the properties of `W` and `P`.

## Main results

* `LGT.IsLocalBandBasis.exists_coordinates`: the existence of `W` and `P`.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The table `⟪g (0, i), w (n, j)⟫` of the scalar products with the vectors `g` at the origin. -/
def bandCorrelation (g w : (Fin D → ℤ) × Q → K) (i j : Q) (n : Fin D → ℤ) : ℂ :=
  ⟪g (0, i), w (n, j)⟫_ℂ

variable {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {δ γ c C : ℝ}
  {s g y : (Fin D → ℤ) × Q → K} [Fintype Q] [DecidableEq Q]
  {V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K} {A : B →L[ℂ] B} {U : B ≃ₗᵢ[ℂ] BlochSpace D Q}
  {S F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}

/-- **Momentum coordinates in a basis of translates.** The isomorphism `W` of `B` onto
`L²(𝕋^D; ℂ^Q)` sends the vectors `p j` to the plane waves and turns `A` into multiplication by `F`;
the matrices `P t` change from the coordinates `W` to the unitary coordinates `U`, in which `A` is
the multiplication by `S`. -/
structure IsBandCoordinates (A : B →L[ℂ] B) (U : B ≃ₗᵢ[ℂ] BlochSpace D Q)
    (S F : UnitAddTorus (Fin D) → Matrix Q Q ℂ) (p : (Fin D → ℤ) × Q → B)
    (W : B ≃L[ℂ] BlochSpace D Q) (P : UnitAddTorus (Fin D) → Matrix Q Q ℂ) : Prop where
  /-- The basis vectors become the plane waves. -/
  wave : ∀ j, W (p j) = BlochSpace.wave j
  /-- The entries of the change of coordinates are measurable. -/
  measurable : ∀ i j, AEMeasurable (fun t ↦ P t i j) (momentumMeasure D)
  /-- At almost every momentum `P t` is invertible and `S P = P F`. -/
  similar : ∀ᵐ t ∂momentumMeasure D, IsUnit (P t).det ∧ S t * P t = P t * F t
  /-- At almost every momentum `U x = P · W x`. -/
  change : ∀ x, ∀ᵐ t ∂momentumMeasure D, (U x t).ofLp = P t *ᵥ (W x t).ofLp
  /-- At almost every momentum `W (A x) = F · W x`. -/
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

/-- **The operator in the coordinates of a Riesz basis.** Let the translations `V` permute `g` and
`y`, and let the two tables of scalar products be summable. If `F t` solves the Gram equation
`Ĝ(t) F(t) = Ŷ(t)` at every `t`, then the operator is the multiplication by `F` in the coordinates
in which the vectors `g` are the plane waves, and `F` is similar to the Hermitian matrix `S` at
almost every momentum. -/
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
