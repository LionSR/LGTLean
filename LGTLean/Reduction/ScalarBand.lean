/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OneParticleBand

/-!
# One scalar degree of freedom per momentum

For a single internal index the change of basis commutes with the Hamiltonian at
every momentum. Thus the unitary representation uses exactly the prescribed scalar
dispersion relation.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.BlochSpace

variable {D : ℕ} {Q : Type*} [Fintype Q] [Unique Q]

/-- The unique coordinate identifies vector-valued and ordinary scalar `L²`. -/
def scalar : BlochSpace D Q ≃ₗᵢ[ℂ] Lp ℂ 2 (momentumMeasure D) := by
  let p := EuclideanSpace.proj (𝕜 := ℂ) (default : Q)
  have he (x : BlochSpace D Q) : ‖p.compLp x‖ = ‖x‖ := by
    have h : ∀ᵐ t ∂momentumMeasure D, ‖p.compLp x t‖ = ‖x t‖ := by
      filter_upwards [p.coeFn_compLp x] with t ht
      rw [ht, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fintype.sum_unique]
      rfl
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ ht ↦ ht.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ ht ↦ ht.ge))
  refine LinearIsometryEquiv.ofSurjective
    (⟨p.compLpₗ 2 (momentumMeasure D), he⟩ : BlochSpace D Q →ₗᵢ[ℂ] _) fun x ↦ ?_
  classical
  let e := ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single (default : Q) (1 : ℂ))
  refine ⟨e.compLp x, Lp.ext ?_⟩
  filter_upwards [p.coeFn_compLp (e.compLp x), e.coeFn_compLp x] with t hp he
  change p.compLp (e.compLp x) t = x t
  rw [hp, he]
  simp [p, e]

theorem scalar_ae (x : BlochSpace D Q) :
    ∀ᵐ t ∂momentumMeasure D, scalar x t = x t default :=
  (EuclideanSpace.proj (𝕜 := ℂ) (default : Q)).coeFn_compLp x

end ManyBody.BlochSpace

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- The scalar Fourier transform of the entire band. -/
def scalarFourier : R.space ≃ₗᵢ[ℂ] Lp ℂ 2 (momentumMeasure D) :=
  R.fourier.trans BlochSpace.scalar

theorem scalar_shift (z : Fin D → ℤ) (x : R.space) : ∀ᵐ t ∂momentumMeasure D,
    R.scalarFourier ⟨R.translation z x, R.representation.shift_mem z x⟩ t =
      mFourier (-z) t * R.scalarFourier x t := by
  filter_upwards [BlochSpace.scalar_ae (R.fourier x), BlochSpace.scalar_ae
    (R.fourier ⟨R.translation z x, R.representation.shift_mem z x⟩),
    R.representation.shift z x] with t hx hz ht
  simp only [scalarFourier, LinearIsometryEquiv.trans_apply, hz, hx, ht]
  rfl

theorem matrix_eq : ∀ᵐ t ∂momentumMeasure D, R.matrix t = F t := by
  filter_upwards [R.similar] with t ht
  apply ((isUnit_iff_isUnit_det _).2 ht.1).mul_right_cancel
  rw [ht.2]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique, Fintype.sum_unique,
    Unique.eq_default i, Unique.eq_default j, mul_comm]

/-- In scalar coordinates the generator acts by the given function of momentum. -/
theorem scalar_energy (x : R.space) : ∀ᵐ t ∂momentumMeasure D,
    R.scalarFourier (R.energy x) t = F t default default * R.scalarFourier x t := by
  filter_upwards [R.matrix_eq, R.multiply x, BlochSpace.scalar_ae (R.fourier x),
    BlochSpace.scalar_ae (R.fourier (R.energy x))] with t hm ha hx hy
  simp only [scalarFourier, LinearIsometryEquiv.trans_apply, hx, hy, ha, hm]
  exact Fintype.sum_unique _

end LGT.OneParticleBand

end
