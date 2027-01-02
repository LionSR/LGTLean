/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SpinProjection
import LGTLean.Examples.IsingBoundary.PhysicalGap
import LGTLean.Examples.Z2Square.LocalIndistinguishability

/-!
# The imaginary time needed to reach the lowest state of the gauge theory

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector. `stateInner L` is the
inner product for which the link configurations are orthonormal, and `IsSectorGround L a b 1 ψ` says
that `ψ` is a lowest state of the untwisted sector.

On the untwisted sector the gauge Hamiltonian is unitarily equivalent, up to an additive constant,
to the transverse-field Ising Hamiltonian `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)` of the
periodic square `(ℤ/L)²` on functions that are even under the flip of all spins.
`periodicMatrix L a b` is the matrix `M = −H`. `untwistedLift f` is the state of the gauge theory
that corresponds to a real function `f` of the dual spins. Let `φ` be the lift of `e^{T M} 1`, the
constant function evolved in imaginary time `T`. There is `c > 0` such that for
`T ≥ (L² + u) L³⁸/(c b)` the normalized squared overlap of `φ` with every lowest state `ψ` of the
untwisted sector is at least `1/(1 + e^{−2u})`. The statement is about the exact evolution
`e^{T M}`, and not about the cost of implementing it.

## Main definitions

* `LGT.Z2.untwistedLift`: the state of the gauge theory for a function of the dual spins.

## Main results

* `LGT.Z2.lift_inner`: overlaps of lifts.
* `LGT.Z2.lift_ground_line`: a lowest state of the untwisted sector is a multiple of the lift of the
  Ising ground state.
* `LGT.Z2.polynomial_untwisted_projection`: the bound on the overlap.
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The state of the gauge theory in the untwisted sector that corresponds, under the duality map,
to the real function `f` of the dual spins. -/
def untwistedLift (f : 𝕌 → ℝ) : 𝓗 :=
  torusDualityMap 1 (dualFourierEquiv.symm (fun U ↦ (f U : ℂ)))

variable (L) in
/-- There is `N > 0` such that for real functions `f` and `g` of the dual spins, `f` being even
under the flip of all spins, the overlap of their lifts has absolute value `N |⟨f, g⟩|`. -/
theorem lift_inner : ∃ N : ℝ, 0 < N ∧ ∀ f g : 𝕌 → ℝ,
    (∀ x, f (flipAll x) = f x) →
    ‖stateInner L (untwistedLift f) (untwistedLift g)‖ = N * |f ⬝ᵥ g| := by
  obtain ⟨N, hN, h⟩ := exists_stateInner_eq L
  refine ⟨N, hN, fun f g hf ↦ ?_⟩
  let y (v : 𝕌 → ℝ) := dualFourierEquiv.symm (fun U ↦ (v U : ℂ))
  have hy (v : 𝕌 → ℝ) : dualFourier (y v) = fun U ↦ (v U : ℂ) :=
    dualFourierEquiv.apply_symm_apply _
  have hx : y f ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    rw [hy]
    simp only [hf]
  unfold untwistedLift
  rw [h 1 1 _ _ hx, ite_eq_left rfl]
  change ‖(N : ℂ) * ∑ U, star (dualFourier (y f) U) * dualFourier (y g) U‖ = _
  rw [hy, hy]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN, dotProduct]

/-- For `b > 0`, every lowest state of the untwisted sector is a nonzero complex multiple of the
lift of the normalized ground state of the dual Ising model. -/
theorem lift_ground_line {a b : ℝ} (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i)
    {ψ : 𝓗} (hψ : IsSectorGround L a b 1 ψ) :
    ∃ c : ℂ, c ≠ 0 ∧ ψ = c • untwistedLift
      ((isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenfunction i) := by
  have he (j) : sectorEigenvalue (L := L) a b ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] j ≤
      sectorEigenvalue a b ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] i := by
    simpa only [sectorEigenvalue, sign_trivial] using hi j
  obtain ⟨c, hc, _, hy⟩ := hψ.exists_dual hb he
  exact ⟨c, hc, by simpa only [untwistedLift, map_smul, sectorState, sign_trivial] using hy⟩

private theorem lift_fidelity {v u : 𝕌 → ℝ} {D : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hu : ∀ x, u (flipAll x) = u x) (hv : ∀ x, v (flipAll x) = v x)
    (hn : ∑ x, u x ^ 2 = 1) (hp : 0 < (u ⬝ᵥ v) ^ 2)
    (h : ∑ x, v x ^ 2 ≤ D * (u ⬝ᵥ v) ^ 2) :
    let ψ := c • untwistedLift u
    let φ := untwistedLift v
    0 < ‖stateInner L ψ φ‖ ^ 2 ∧
      ‖stateInner L ψ ψ‖ * ‖stateInner L φ φ‖ ≤ D * ‖stateInner L ψ φ‖ ^ 2 := by
  intro ψ φ
  obtain ⟨N, hN, h₁⟩ := lift_inner L
  have h₂ : ‖stateInner L ψ φ‖ ^ 2 = ‖c‖ ^ 2 * N ^ 2 * (u ⬝ᵥ v) ^ 2 := by
    unfold ψ φ
    rw [LinearMap.map_smulₛₗ (stateInner L), LinearMap.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_conj,
      h₁ _ _ hu, mul_pow, mul_pow, sq_abs, mul_assoc]
  have h₃ : ‖stateInner L ψ ψ‖ = ‖c‖ ^ 2 * N := by
    unfold ψ
    rw [LinearMap.map_smulₛₗ (stateInner L), LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul, norm_mul,
      Complex.norm_conj, norm_mul, h₁ _ _ hu]
    simp only [dotProduct, ← sq, hn, abs_one, mul_one]
    ring
  have h₄ : ‖stateInner L φ φ‖ = N * ∑ x, v x ^ 2 := by
    unfold φ
    rw [h₁ _ _ hv]
    have hn' : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [dotProduct, ← sq, abs_of_nonneg hn']
  rw [h₂, h₃, h₄]
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ‖c‖ ^ 2 * N ^ 2 by positivity)]

/-- **Projection time.** There is `c > 0` such that for all `L ≥ 1`, `a ≥ 0`, `b > 0`, every lowest
state `ψ` of the untwisted sector, `u ≥ 0` and `T ≥ (L² + u) L³⁸/(c b)`, the lift `φ` of `e^{T M} 1`
lies in the untwisted sector, is not orthogonal to `ψ` and satisfies
`|⟨ψ, ψ⟩| |⟨φ, φ⟩| ≤ (1 + e^{−2u}) |⟨ψ, φ⟩|²`. -/
theorem polynomial_untwisted_projection : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
    ∀ a b : ℝ, 0 ≤ a → 0 < b → ∀ ψ, IsSectorGround L a b 1 ψ →
      ∀ u T : ℝ, 0 ≤ u → ((L : ℝ) ^ 2 + u) * (L : ℝ) ^ 38 / (c * b) ≤ T →
        let φ := untwistedLift (spinProjection L a b T)
        φ ∈ chargeClass L 1 1 ∧ 0 < ‖stateInner L ψ φ‖ ^ 2 ∧
          ‖stateInner L ψ ψ‖ * ‖stateInner L φ φ‖ ≤
            (1 + Real.exp (-(2 * u))) * ‖stateInner L ψ φ‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := polynomial_spin_projection
  refine ⟨c, hc, fun L _ a b ha hb ψ hψ u T hu ht ↦ ⟨torusDualityMap_one_mem _, ?_⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  obtain ⟨w, hw, rfl⟩ := lift_ground_line hb hi hψ
  obtain ⟨h₀, h₁⟩ := h L a b ha hb i hi u T hu ht
  exact lift_fidelity hw (twistedMatrix_top _ a hb hi).2 (spinProjection_even _ _ _)
    (sum_eigenfunction_sq a b i) h₀ h₁

end LGT.Z2
