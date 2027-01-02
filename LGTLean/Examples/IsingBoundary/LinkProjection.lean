/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SpinProjection
import LGTLean.Examples.IsingBoundary.PhysicalGap
import LGTLean.Examples.Z2Square.LocalIndistinguishability

/-!
# Projection time in the physical untwisted sector

The vector below is obtained by evolving the constant dual vector in
imaginary time and returning to the links. We bound its infidelity to
any representative of the physical ground line. A scalar shift of the
energy has no effect after normalization. This estimates the exact
projection time and makes no claim here about implementing a single
step of the evolution.
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The physical representative of a real dual vector. -/
def untwistedLift (f : 𝕌 → ℝ) : 𝓗 :=
  torusDualityMap 1 (dualFourierEquiv.symm (fun U ↦ (f U : ℂ)))

variable (L) in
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

/-- The state after imaginary time T belongs to the physical sector
with trivial winding and charges. Its normalized squared overlap with
any lowest state of that class is at least 1/(1+exp(−2u)). -/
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
