/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCoordinates

/-!
# A one-particle band with a prescribed dispersion matrix

The unitary Fourier representation uses a Hermitian matrix similar almost everywhere
to the given dispersion matrix. In the coordinates of the projected local states the
Hamiltonian acts by the given matrix itself. All energies below are excitation energies,
with the offset restored.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q]

/-- **One particle with internal indices `Q`.** The space is the entire isolated
band of the generator of `H` in sector `M`, centered at `e` with half-width `δ`.
The vectors `s` create the particle and `F` is its dispersion matrix. -/
structure OneParticleBand (H : UnitaryFlow K) (M : Submodule ℂ K) (s : (Fin D → ℤ) × Q → K)
    (e δ γ c C : ℝ) (F : UnitAddTorus (Fin D) → Matrix Q Q ℂ) where
  space : Submodule ℂ K
  projection : (Fin D → ℤ) × Q → K
  image : (Fin D → ℤ) × Q → K
  nonneg : 0 ≤ δ
  separated : δ < γ
  frame : IsLocalBandBasis (H.rotate e).generator M space s projection image δ γ c C
  translation : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K
  translate : ∀ z x q, translation z (projection (x, q)) = projection (x + z, q)
  shifted : space →L[ℂ] space
  fourier : space ≃ₗᵢ[ℂ] BlochSpace D Q
  symbol : UnitAddTorus (Fin D) → Matrix Q Q ℂ
  representation : IsBandRepresentation (H.rotate e).generator space δ translation shifted
    fourier symbol
  coefficients : space ≃L[ℂ] BlochSpace D Q
  change : UnitAddTorus (Fin D) → Matrix Q Q ℂ
  coordinates : IsBandCoordinates shifted fourier symbol (fun t ↦ F t - (e : ℂ) • 1)
    (fun j ↦ ⟨projection j, frame.mem j⟩) coefficients change

namespace OneParticleBand

variable {H : UnitaryFlow K} {M : Submodule ℂ K} {s : (Fin D → ℤ) × Q → K}
  {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- The restriction of the Hamiltonian to the band. -/
def energy : R.space →L[ℂ] R.space := R.shifted + (e : ℂ) • 1

/-- The dispersion matrix in the orthonormal coordinates. -/
def matrix (t : UnitAddTorus (Fin D)) : Matrix Q Q ℂ := R.symbol t + (e : ℂ) • 1

theorem graph (x : R.space) : ((x : K), (R.energy x : K)) ∈ H.generator.graph :=
  UnitaryFlow.mem_generator_graph_of_rotate e (R.representation.graph x)

/-- The restriction of the Hamiltonian acts by matrix multiplication in the
unitary Fourier representation. -/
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

/-- The similarity holds almost everywhere, including in the presence of degeneracies. -/
theorem similar : ∀ᵐ t ∂momentumMeasure D,
    IsUnit (R.change t).det ∧ R.matrix t * R.change t = R.change t * F t := by
  filter_upwards [R.coordinates.similar] with t ht
  refine ⟨ht.1, ?_⟩
  rw [matrix, add_mul, ht.2, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    sub_add_cancel]

/-- The matrix in the coordinates of the projections is exactly `F`. -/
theorem coefficients_energy (x : R.space) : ∀ᵐ t ∂momentumMeasure D,
    (R.coefficients (R.energy x) t).ofLp = F t *ᵥ (R.coefficients x t).ofLp := by
  filter_upwards [R.similar, R.coordinates.change x, R.coordinates.change (R.energy x),
    R.multiply x] with t ht hx hy ha
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ht.1)
  rw [← hy, ha, hx, mulVec_mulVec, ht.2, mulVec_mulVec]

/-- **No additional modes in this energy window.** Every invariant subspace in
the sector with energies within `r < γ` of `e` belongs to the represented band. -/
theorem maximal [CompleteSpace K] {W : Submodule ℂ K} {r : ℝ}
    (hr : 0 ≤ r) (hrγ : r < γ) (hle : W ≤ M)
    (hw : ∀ x ∈ W, ∃ y ∈ W, (x, y) ∈ H.generator.graph ∧ ‖y - (e : ℂ) • x‖ ≤ r * ‖x‖) :
    W ≤ R.space := by
  refine R.frame.isolated.maximal (H.rotate e).isSelfAdjoint_generator hr hrγ hle fun x hx ↦ ?_
  obtain ⟨y, hy, hxy, hnorm⟩ := hw x hx
  exact ⟨_, W.sub_mem hy (W.smul_mem _ hx), UnitaryFlow.mem_generator_graph_rotate e hxy, hnorm⟩

/-- A covariant orthonormal basis for the whole band, indexed by lattice translates
and the same internal indices as the local excitations. -/
theorem exists_basis [CompleteSpace K] :
    ∃ b : HilbertBasis ((Fin D → ℤ) × Q) ℂ R.space,
      ∀ z x q, R.translation z (b (x, q)) = b (x + z, q) := by
  obtain ⟨b, hb⟩ := R.frame.exists_basis
  exact ⟨b, fun z x q ↦ hb (R.translation z) ((Equiv.addRight z).prodCongr (Equiv.refl Q))
    (fun j ↦ R.translate z j.1 j.2) (x, q)⟩

end OneParticleBand

/-- Assemble the representation and the local coordinates from the band and the
Fourier identities for its two tables of scalar products. -/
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
