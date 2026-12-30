/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FourierMoment
import LGTLean.Reduction.BandEvolution

/-!
# From a scalar dispersion to lattice transport

The inverse transform of the constant function is a unit vector. Its translates
are the Wannier basis of the chosen Fourier representation. In this basis the
position probability distribution of a packet started at the origin has an exact
second moment, with coefficient the mean squared group velocity.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- The orthonormal basis indexed by lattice sites in a scalar band. -/
def wannier : HilbertBasis (Fin D → ℤ) ℂ R.space :=
  .ofRepr (R.scalarFourier.trans (mFourierBasis.reindex (Equiv.neg _)).repr)

theorem scalarFourier_wannier (z : Fin D → ℤ) :
    R.scalarFourier (R.wannier z) = mFourierLp 2 (-z) := by
  let b := (mFourierBasis (d := Fin D)).reindex (Equiv.neg _)
  have h := R.wannier.repr_self z
  change b.repr (R.scalarFourier (R.wannier z)) = _ at h
  have he := b.repr.injective (h.trans (b.repr_self z).symm)
  rw [he]
  simp only [b, HilbertBasis.reindex_apply, coe_mFourierBasis]
  rfl

theorem translate_wannier (w z : Fin D → ℤ) :
    R.translation w (R.wannier z) = R.wannier (z + w) := by
  suffices h : (⟨R.translation w (R.wannier z), R.representation.shift_mem _ _⟩ : R.space) =
      R.wannier (z + w) from congrArg Subtype.val h
  apply R.scalarFourier.injective
  apply Lp.ext
  filter_upwards [R.scalar_shift w (R.wannier z), coeFn_mFourierLp 2 (-z),
    coeFn_mFourierLp 2 (-(z + w))] with t ht hz hw
  rw [ht, R.scalarFourier_wannier, R.scalarFourier_wannier, hz, hw, neg_add_rev, mFourier_add]

/-- Coordinates of a packet in the Wannier basis are inverse Fourier coefficients. -/
theorem inner_wannier (z : Fin D → ℤ) (x : R.space) :
    ⟪R.wannier z, x⟫_ℂ = siteAmplitude (R.scalarFourier x) z := by
  rw [← R.scalarFourier.inner_map_map, R.scalarFourier_wannier, L2.inner_def, siteAmplitude]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 (-z)] with t hz
  rw [hz, RCLike.inner_apply, ← mFourier_neg, neg_neg, mul_comm]

variable [CompleteSpace K]

theorem inner_wannier_evolve (u : ℝ) (z : Fin D → ℤ) :
    ⟪(R.wannier z : K), H u (R.wannier 0)⟫_ℂ =
      siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * (F t default default).re)) z := by
  rw [← R.evolve_eq]
  change ⟪R.wannier z, R.evolve u (R.wannier 0)⟫_ℂ = _
  rw [R.inner_wannier, siteAmplitude, siteAmplitude]
  apply integral_congr_ae
  filter_upwards [R.scalar_evolve u (R.wannier 0), coeFn_mFourierLp 2 (0 : Fin D → ℤ)] with t ht h0
  rw [ht, R.scalarFourier_wannier, neg_zero, h0, mFourier_zero, one_apply, mul_one]

/-- **Ballistic transport at all times.** The left hand side involves only
matrix elements of the physical evolution between orthonormal translates. -/
theorem hasSum_position_sq {v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}
    (h : IsGroupVelocity (fun t ↦ (F t default default).re) j v) (u : ℝ) :
    HasSum (fun z : Fin D → ℤ ↦ (z j : ℝ) ^ 2 *
      ‖⟪(R.wannier z : K), H u (R.wannier 0)⟫_ℂ‖ ^ 2)
      (u ^ 2 * ∫ t, v t ^ 2 ∂momentumMeasure D) := by
  simp_rw [R.inner_wannier_evolve]
  exact h.hasSum_secondMoment u

end LGT.OneParticleBand

end
