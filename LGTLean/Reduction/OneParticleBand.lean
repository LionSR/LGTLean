/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCoordinates

/-!
# An isolated band of a Hamiltonian as multiplication by a matrix of the momentum

Let `H t = e^{-ith}` be a unitary group on `K`, `M ⊆ K` a subspace, and `s (n, q)`, `n ∈ ℤ^D`,
`q ∈ Q`, vectors of `M`. `OneParticleBand H M s e δ γ c C F` consists of the following data:

* a subspace `space` of `M` with `‖(h - e) x‖ ≤ δ ‖x‖` on it and `‖(h - e) x‖ ≥ γ ‖x‖` on its
  complement in `M`, where `0 ≤ δ < γ`;
* the orthogonal projections `projection (n, q)` of the vectors `s (n, q)` onto `space`, which are a
  Riesz basis with the constants `c`, `C` and are translated by unitaries `translation z`;
* a unitary `fourier` from `space` onto `L²(𝕋^D; ℂ^Q)` in which the translations act by characters
  and `h` is the multiplication by a Hermitian matrix `matrix t`;
* an isomorphism `coefficients` onto the same space that sends `projection (n, q)` to the plane wave
  of `(n, q)` and turns `h` into the multiplication by the prescribed matrix `F t`, called the
  dispersion matrix. The matrices `change t` satisfy `matrix t · change t = change t · F t`.

The structure stores `h - e` and its matrix (`shifted`, `symbol`); `energy` and `matrix` are the
operator and the matrix with `e` added back.

## Main definitions

* `LGT.OneParticleBand`, `LGT.OneParticleBand.energy`, `LGT.OneParticleBand.matrix`.

## Main results

* `LGT.IsLocalBandBasis.exists_oneParticleBand`: construction from a translated Riesz basis and the
  Gram equation.
* `LGT.OneParticleBand.maximal`: every invariant subspace of `M` with energies within `r < γ` of `e`
  lies in the band.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q]

/-- **An isolated band with the dispersion matrix `F`.** The subspace `space` contains the spectrum
of the generator of `H` in the sector `M` within `γ` of `e`, and this spectrum is within `δ` of `e`.
The projections of the vectors `s` onto `space` are a Riesz basis, and in their Fourier coordinates
the generator is the multiplication by `F`. -/
structure OneParticleBand (H : UnitaryFlow K) (M : Submodule ℂ K) (s : (Fin D → ℤ) × Q → K)
    (e δ γ c C : ℝ) (F : UnitAddTorus (Fin D) → Matrix Q Q ℂ) where
  /-- The spectral subspace, the band. -/
  space : Submodule ℂ K
  /-- The orthogonal projections of the vectors `s` onto the band. -/
  projection : (Fin D → ℤ) × Q → K
  /-- The images of the projections under the generator minus `e`. -/
  image : (Fin D → ℤ) × Q → K
  /-- The half-width of the band is nonnegative. -/
  nonneg : 0 ≤ δ
  /-- The band is separated from the rest of the spectrum in the sector. -/
  separated : δ < γ
  /-- The projections are a Riesz basis of the band with the constants `c` and `C`. -/
  frame : IsLocalBandBasis (H.rotate e).generator M space s projection image δ γ c C
  /-- The unitary translations of the lattice `ℤ^D`. -/
  translation : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K
  /-- The translations permute the projections. -/
  translate : ∀ z x q, translation z (projection (x, q)) = projection (x + z, q)
  /-- The generator minus `e`, restricted to the band. -/
  shifted : space →L[ℂ] space
  /-- The unitary from the band onto `L²(𝕋^D; ℂ^Q)`. -/
  fourier : space ≃ₗᵢ[ℂ] BlochSpace D Q
  /-- The Hermitian matrix of `shifted` in the coordinates `fourier`. -/
  symbol : UnitAddTorus (Fin D) → Matrix Q Q ℂ
  /-- In the coordinates `fourier` the translations act by characters and `shifted` by `symbol`. -/
  representation : IsBandRepresentation (H.rotate e).generator space δ translation shifted
    fourier symbol
  /-- The coefficients in the Riesz basis of the projections, as functions on the torus. -/
  coefficients : space ≃L[ℂ] BlochSpace D Q
  /-- The matrices that take the coefficients to the coordinates `fourier`. -/
  change : UnitAddTorus (Fin D) → Matrix Q Q ℂ
  /-- In the coefficients `shifted` is the multiplication by `F t - e`. -/
  coordinates : IsBandCoordinates shifted fourier symbol (fun t ↦ F t - (e : ℂ) • 1)
    (fun j ↦ ⟨projection j, frame.mem j⟩) coefficients change

namespace OneParticleBand

variable {H : UnitaryFlow K} {M : Submodule ℂ K} {s : (Fin D → ℤ) × Q → K}
  {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- The restriction of the generator of `H` to the band, a bounded operator. -/
def energy : R.space →L[ℂ] R.space := R.shifted + (e : ℂ) • 1

/-- The Hermitian matrix of the Hamiltonian at the momentum `t` in the coordinates `fourier`. -/
def matrix (t : UnitAddTorus (Fin D)) : Matrix Q Q ℂ := R.symbol t + (e : ℂ) • 1

/-- The operator `energy` is the restriction of the generator of `H`. -/
theorem graph (x : R.space) : ((x : K), (R.energy x : K)) ∈ H.generator.graph :=
  UnitaryFlow.mem_generator_graph_of_rotate e (R.representation.graph x)

/-- In the coordinates `fourier` the Hamiltonian is the multiplication by the matrices `matrix t`.
-/
theorem multiply : IsMatrixMultiplier R.fourier R.energy R.matrix := by
  intro x
  change ∀ᵐ t ∂momentumMeasure D, (R.fourier (R.shifted x + (e : ℂ) • x) t).ofLp = _
  rw [map_add, map_smul]
  filter_upwards [R.representation.multiply x, Lp.coeFn_add (R.fourier (R.shifted x))
    ((e : ℂ) • R.fourier x), Lp.coeFn_smul (e : ℂ) (R.fourier x)] with t ha hp he
  rw [hp, Pi.add_apply, he, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, ha,
    matrix, add_mulVec, smul_mulVec, one_mulVec]

theorem hermitian : ∀ᵐ t ∂momentumMeasure D, (R.matrix t).IsHermitian := by
  filter_upwards [R.representation.hermitian] with t ht
  exact ht.add (isHermitian_one.smul (show IsSelfAdjoint (e : ℂ) from by simp [IsSelfAdjoint]))

/-- At almost every momentum `change t` is invertible and `matrix t · change t = change t · F t`, so
`matrix t` and `F t` have the same eigenvalues with multiplicity. -/
theorem similar : ∀ᵐ t ∂momentumMeasure D,
    IsUnit (R.change t).det ∧ R.matrix t * R.change t = R.change t * F t := by
  filter_upwards [R.coordinates.similar] with t ht
  refine ⟨ht.1, ?_⟩
  rw [matrix, add_mul, ht.2, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    sub_add_cancel]

/-- In the coefficients with respect to the Riesz basis the Hamiltonian is the multiplication by
`F t`. -/
theorem coefficients_energy (x : R.space) : ∀ᵐ t ∂momentumMeasure D,
    (R.coefficients (R.energy x) t).ofLp = F t *ᵥ (R.coefficients x t).ofLp := by
  filter_upwards [R.similar, R.coordinates.change x, R.coordinates.change (R.energy x),
    R.multiply x] with t ht hx hy ha
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ht.1)
  rw [← hy, ha, hx, mulVec_mulVec, ht.2, mulVec_mulVec]

/-- **The band contains all states of its energies.** Let `W ⊆ M` be a subspace that the generator
maps to itself, with `‖(h - e) x‖ ≤ r ‖x‖` on `W` for some `0 ≤ r < γ`. Then `W` is contained in the
band. -/
theorem maximal [CompleteSpace K] {W : Submodule ℂ K} {r : ℝ}
    (hr : 0 ≤ r) (hrγ : r < γ) (hle : W ≤ M)
    (hw : ∀ x ∈ W, ∃ y ∈ W, (x, y) ∈ H.generator.graph ∧ ‖y - (e : ℂ) • x‖ ≤ r * ‖x‖) :
    W ≤ R.space := by
  refine R.frame.isolated.maximal (H.rotate e).isSelfAdjoint_generator hr hrγ hle fun x hx ↦ ?_
  obtain ⟨y, hy, hxy, hnorm⟩ := hw x hx
  exact ⟨_, W.sub_mem hy (W.smul_mem _ hx), UnitaryFlow.mem_generator_graph_rotate e hxy, hnorm⟩

/-- The band has an orthonormal basis `b (x, q)`, `x ∈ ℤ^D`, `q ∈ Q`, with
`translation z (b (x, q)) = b (x + z, q)`. -/
theorem exists_basis [CompleteSpace K] :
    ∃ b : HilbertBasis ((Fin D → ℤ) × Q) ℂ R.space,
      ∀ z x q, R.translation z (b (x, q)) = b (x + z, q) := by
  obtain ⟨b, hb⟩ := R.frame.exists_basis
  exact ⟨b, fun z x q ↦ hb (R.translation z) ((Equiv.addRight z).prodCongr (Equiv.refl Q))
    (fun j ↦ R.translate z j.1 j.2) (x, q)⟩

end OneParticleBand

/-- **Construction of a band.** Let `g` be a Riesz basis of an isolated spectral subspace `B` with
`0 ≤ δ < γ`, translated by unitaries `V` together with its image `y` under `h - e`, with summable
tables of scalar products. If `F` satisfies the Gram equation `Ĝ(t) (F(t) - e) = Ŷ(t)` at every `t`,
there is a band with the subspace `B`, the projections `g`, the images `y`, the translations `V` and
the dispersion matrix `F`. -/
theorem IsLocalBandBasis.exists_oneParticleBand [CompleteSpace K]
    {H : UnitaryFlow K} {M B : Submodule ℂ K} {s g y : (Fin D → ℤ) × Q → K}
    {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
    (h : IsLocalBandBasis (H.rotate e).generator M B s g y δ γ c C)
    (hδ : 0 ≤ δ) (hgap : δ < γ) (V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K)
    (hg : ∀ z x q, V z (g (x, q)) = g (x + z, q))
    (hy : ∀ z x q, V z (y (x, q)) = y (x + z, q))
    (hs : ∀ i j, Summable (bandCorrelation g g i j))
    (hh : ∀ i j, Summable (bandCorrelation g y i j))
    (hF : ∀ t, BlochSpace.series (bandCorrelation g g) t * (F t - (e : ℂ) • 1) =
      BlochSpace.series (bandCorrelation g y) t) :
    ∃ R : OneParticleBand H M s e δ γ c C F,
      R.space = B ∧ R.projection = g ∧ R.image = y ∧ R.translation = V := by
  obtain ⟨A, U, S, hr⟩ := h.exists_representation (H.rotate e).isSelfAdjoint_generator hδ V hg hy
  obtain ⟨W, P, hw⟩ := h.exists_coordinates (F := fun t ↦ F t - (e : ℂ) • 1) hr hg hy hs hh hF
  exact ⟨⟨B, g, y, hδ, hgap, h, V, hg, A, U, S, hr, W, P, hw⟩, rfl, rfl, rfl, rfl⟩

end LGT

end
