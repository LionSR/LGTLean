/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternTransport

/-!
# An upper bound of the gap from a slow twist

Let `H = d + A` with a diagonal energy `d` and a bounded operator `A`, and let `Ω` be its ground
state on a subspace `K` with the gap `Δ`. Let `W` be a unitary operator that commutes with `d`,
such that `W` and `W*` preserve `K` and

`‖W* A W + W A W* - 2 A‖ ≤ ε`.

If `W Ω` is orthogonal to `Ω`, then `2 Δ ≤ ε` (`LGT.FluxTail.IsGappedGroundStateOn.two_mul_gap_le`).
The orthogonality follows from a symmetry `S` of `H` with `S W Ω = z W S Ω`, `z ≠ 1`, since a unique
ground state is an eigenvector of `S`
(`LGT.FluxTail.IsGappedGroundStateOn.two_mul_gap_le_of_symmetry`).

This is the variational argument of Lieb, Schultz and Mattis: for a system on a ring of length `L`
with a `U(1)` symmetry the twist `W` by the angle `2π x/L` changes the energy by `O(1/L)`, and `S`
is the translation. The twists `W` and `W*` are used together, so that no current of the ground state
has to vanish.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {A W S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {E₀ Δ ε : ℝ}

/-- `W` commutes with the diagonal operator `d` on its domain. -/
def PreservesEnergy (d : X → ℝ) (W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop :=
  ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) → ∀ x, W φ x = d x * W ψ x

namespace IsGappedGroundStateOn

variable (h : IsGappedGroundStateOn K d A Ω E₀ Δ) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite)
  (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

include h

theorem isGappedGroundSpaceOn :
    IsGappedGroundSpaceOn K d A (fun _ : Unit ↦ Ω) (fun _ ↦ E₀) E₀ 0 Δ where
  mem _ := h.mem
  orthonormal := ⟨fun _ ↦ h.norm_eq_one, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  eigen _ := h.eigen
  le_energy _ := le_rfl
  energy_le _ := by simp
  gap y hy hfin h0 := h.gap y hy hfin (h0 ())

include hB hmono hex hBK

/-- The energy of a twisted ground state that is orthogonal to the ground state. -/
theorem gap_le_inner (hW : star W * W = 1) (hWd : PreservesEnergy d W) (hWK : W Ω ∈ K)
    (h0 : ⟪Ω, W Ω⟫_ℂ = 0) : Δ ≤ (⟪Ω, (star W * A * W - A) Ω⟫_ℂ).re := by
  have h1 : ∀ x, ((E₀ : ℂ) • Ω - A Ω) x = d x * Ω x := fun x ↦ by
    have h2 := h.eigen x
    change (E₀ : ℂ) * Ω x - A Ω x = _
    linear_combination -h2
  have h3 : ∀ x, (W ((E₀ : ℂ) • Ω - A Ω) + A (W Ω)) x = d x * W Ω x + A (W Ω) x := fun x ↦
    congrArg (· + A (W Ω) x) (hWd _ _ h1 x)
  have h4 := h.isGappedGroundSpaceOn.gap_of_forall_eq hB hmono hex hBK h3 hWK fun _ ↦ h0
  have hin : ∀ ψ φ, ⟪W ψ, φ⟫_ℂ = ⟪ψ, star W φ⟫_ℂ := fun ψ φ ↦
    (ContinuousLinearMap.adjoint_inner_right W ψ φ).symm
  have hWW : ∀ ψ, star W (W ψ) = ψ := DFunLike.congr_fun hW
  have hnorm : ‖W Ω‖ = 1 := by
    have h5 : ⟪W Ω, W Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by rw [hin, hWW]
    rw [@norm_eq_sqrt_re_inner ℂ, h5, ← @norm_eq_sqrt_re_inner ℂ, h.norm_eq_one]
  have hone : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  rw [hnorm, one_pow, mul_one, inner_add_right, hin, hWW, hin, inner_sub_right, inner_smul_right,
    hone] at h4
  change Δ ≤ (⟪Ω, star W (A (W Ω)) - A Ω⟫_ℂ).re
  rw [inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re, mul_one, Complex.ofReal_re] at h4 ⊢
  linarith

/-- **The variational bound**: a twist `W` with `W Ω ⊥ Ω` bounds the gap by half of the norm of
`W* A W + W A W* - 2 A`. -/
theorem two_mul_gap_le (hW : W ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (hWd : PreservesEnergy d W)
    (hWd' : PreservesEnergy d (star W)) (hWK : W Ω ∈ K) (hWK' : star W Ω ∈ K)
    (h0 : ⟪Ω, W Ω⟫_ℂ = 0)
    (hε : ‖star W * A * W + W * A * star W - (2 : ℂ) • A‖ ≤ ε) : 2 * Δ ≤ ε := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hW
  have h0' : ⟪Ω, star W Ω⟫_ℂ = 0 := by
    have h3 : ⟪Ω, star W Ω⟫_ℂ = ⟪W Ω, Ω⟫_ℂ := ContinuousLinearMap.adjoint_inner_right W Ω Ω
    rw [h3, ← inner_conj_symm, h0, map_zero]
  have h3 := h.gap_le_inner hB hmono hex hBK h1 hWd hWK h0
  have h4 := h.gap_le_inner hB hmono hex hBK (W := star W) (by rw [star_star, h2]) hWd' hWK' h0'
  rw [star_star] at h4
  have h5 : (⟪Ω, (star W * A * W - A) Ω⟫_ℂ).re + (⟪Ω, (W * A * star W - A) Ω⟫_ℂ).re =
      (⟪Ω, (star W * A * W + W * A * star W - (2 : ℂ) • A) Ω⟫_ℂ).re := by
    have h6 : (star W * A * W - A) Ω + (W * A * star W - A) Ω =
        (star W * A * W + W * A * star W - (2 : ℂ) • A) Ω := by
      simp only [_root_.sub_apply, _root_.add_apply, two_smul]
      abel
    rw [← Complex.add_re, ← inner_add_right, h6]
  have h6 : (⟪Ω, (star W * A * W + W * A * star W - (2 : ℂ) • A) Ω⟫_ℂ).re ≤ ε := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [h.norm_eq_one, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rwa [h.norm_eq_one, mul_one]
  linarith

/-- **A symmetry maps a ground state with a gap to a multiple of itself.** -/
theorem exists_eigenvalue (hΔ : 0 < Δ) (hS : star S * S = 1) (hSd : PreservesEnergy d S)
    (hSA : Commute S A) (hSK : S Ω ∈ K) : ∃ z : ℂ, S Ω = z • Ω ∧ ‖z‖ = 1 := by
  set z := ⟪Ω, S Ω⟫_ℂ
  set y := S Ω - z • Ω with hy
  have hone : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have h0 : ⟪Ω, y⟫_ℂ = 0 := by rw [hy, inner_sub_right, inner_smul_right, hone, mul_one, sub_self]
  have h1 : ∀ x, ((E₀ : ℂ) • Ω - A Ω) x = d x * Ω x := fun x ↦ by
    have h2 := h.eigen x
    change (E₀ : ℂ) * Ω x - A Ω x = _
    linear_combination -h2
  have hSe : ∀ x, d x * S Ω x + A (S Ω) x = E₀ * S Ω x := fun x ↦ by
    have h2 := hSd _ _ h1 x
    have h3 : S (A Ω) = A (S Ω) := DFunLike.congr_fun hSA.eq Ω
    rw [map_sub, map_smul, h3] at h2
    change (E₀ : ℂ) * S Ω x - A (S Ω) x = _ at h2
    linear_combination -h2
  have h2 : ∀ x, ((E₀ : ℂ) • y) x = d x * y x + A y x := fun x ↦ by
    rw [hy, map_sub, map_smul]
    change (E₀ : ℂ) * (S Ω x - z * Ω x) = d x * (S Ω x - z * Ω x) + (A (S Ω) x - z * A Ω x)
    linear_combination -(hSe x) + z * h.eigen x
  have h3 := h.isGappedGroundSpaceOn.gap_of_forall_eq hB hmono hex hBK h2
    (K.sub_mem hSK (K.smul_mem z h.mem)) fun _ ↦ h0
  have h4 : (⟪y, (E₀ : ℂ) • y⟫_ℂ).re = E₀ * ‖y‖ ^ 2 := by
    rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [h4] at h3
  have h5 : y = 0 := by
    have h6 : ‖y‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖y‖]) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  have h6 : S Ω = z • Ω := sub_eq_zero.1 h5
  refine ⟨z, h6, ?_⟩
  have h7 : ‖S Ω‖ = 1 := by
    have h8 : ⟪S Ω, S Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact congrArg _ (DFunLike.congr_fun hS Ω)
    rw [@norm_eq_sqrt_re_inner ℂ, h8, ← @norm_eq_sqrt_re_inner ℂ, h.norm_eq_one]
  rwa [h6, norm_smul, h.norm_eq_one, mul_one] at h7

/-- **The bound of the gap from a twist and a symmetry.** Let `S` be a unitary symmetry of `H` that
preserves `K`, with `S W Ω = z W S Ω` for a number `z ≠ 1`. Then `2 Δ ≤ ε`. -/
theorem two_mul_gap_le_of_symmetry (hW : W ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
    (hWd : PreservesEnergy d W) (hWd' : PreservesEnergy d (star W)) (hWK : W Ω ∈ K)
    (hWK' : star W Ω ∈ K) (hS : star S * S = 1) (hSd : PreservesEnergy d S) (hSA : Commute S A)
    (hSK : S Ω ∈ K) {z : ℂ} (hz : z ≠ 1) (hSW : S (W Ω) = z • W (S Ω))
    (hε : ‖star W * A * W + W * A * star W - (2 : ℂ) • A‖ ≤ ε) : 2 * Δ ≤ ε := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · linarith [(norm_nonneg _).trans hε]
  obtain ⟨w, hw, hw1⟩ := h.exists_eigenvalue hB hmono hex hBK hΔ hS hSd hSA hSK
  refine h.two_mul_gap_le hB hmono hex hBK hW hWd hWd' hWK hWK' ?_ hε
  have h1 : ⟪S Ω, S (W Ω)⟫_ℂ = ⟪Ω, W Ω⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (DFunLike.congr_fun hS (W Ω))
  rw [hSW, hw, map_smul, inner_smul_left, inner_smul_right, inner_smul_right] at h1
  have h2 : (starRingEnd ℂ) w * w = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw1]
    simp
  have h3 : (z - 1) * ⟪Ω, W Ω⟫_ℂ = 0 := by linear_combination h1 - z * ⟪Ω, W Ω⟫_ℂ * h2
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hz)

end IsGappedGroundStateOn

end FluxTail

end LGT

end
