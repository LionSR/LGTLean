/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SecondOrderBand

/-!
# Matrix elements of the reduced resolvent of a multiplication operator

Let `d` be a real function on `X` and `ε` a real number. The reduced resolvent is the multiplication
by `1/(d x - ε)` where `d x ≠ ε` and by `0` where `d x = ε`, and `resolventForm d ε φ ψ` is its
matrix element between `φ, ψ ∈ ℓ²(X)`. In perturbation theory `d` is the electric energy and `ε` the
unperturbed level. If `ψ` is supported where `d = ε + r`, the matrix element is `r⁻¹ ⟪φ, ψ⟫`; for
two values `r` and `s` on the support it is the sum of two such terms. The formulas also hold for
`r = 0`, with `0⁻¹ = 0`.

Suppose that the values of `d` other than `ε` have a distance of at least `δ > 0` from `ε`. An
operator that has matrix elements only between points with the same value of `d` commutes with the
reduced resolvent; if it is an isometry, matrix elements between eigenvectors with different
eigenvalues vanish.

## Main results

* `LGT.PatternGap.resolventForm_split`, `LGT.PatternGap.resolventForm_one_level`,
  `LGT.PatternGap.resolventForm_sum_complex`.
* `LGT.PatternGap.commute_bandInverse_of_support`,
  `LGT.PatternGap.eq_phase_of_resolventForm_ne_zero`.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X : Type*} {d : X → ℝ} {ε δ : ℝ}

/-- If `d = ε + r` on the part of the support of `ψ` in `S` and `d = ε + s` on the rest, the matrix
element is `r⁻¹ ⟪φ, 1_S ψ⟫ + s⁻¹ (⟪φ, ψ⟫ - ⟪φ, 1_S ψ⟫)`. Either of `r` and `s` may be zero, with
`0⁻¹ = 0`, and `φ` is arbitrary. -/
theorem resolventForm_split {r s : ℝ} (φ : ℓ²(X, ℂ)) {ψ : ℓ²(X, ℂ)} (S : Set X)
    (h₁ : ∀ x ∈ S, ψ x ≠ 0 → d x = ε + r)
    (h₂ : ∀ x ∉ S, ψ x ≠ 0 → d x = ε + s) :
    resolventForm d ε φ ψ =
      ((r⁻¹ : ℝ) : ℂ) * ⟪φ, cut S ψ⟫_ℂ +
        ((s⁻¹ : ℝ) : ℂ) * (⟪φ, ψ⟫_ℂ - ⟪φ, cut S ψ⟫_ℂ) := by
  rw [← inner_sub_right, ← inner_smul_right, ← inner_smul_right, ← inner_add_right,
    lp.inner_eq_tsum, resolventForm]
  refine tsum_congr fun x ↦ ?_
  rw [RCLike.inner_apply]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_sub, Pi.sub_apply]
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem hx]
    by_cases hz : ψ x = 0
    · simp [hz]
    rw [h₁ x hx hz, add_sub_cancel_left]
    ring
  · rw [cut_apply_of_notMem hx]
    by_cases hz : ψ x = 0
    · simp [hz]
    rw [h₂ x hx hz, add_sub_cancel_left]
    ring

/-- If `d = ε + r` on the support of `ψ`, the matrix element is `r⁻¹ ⟪φ, ψ⟫`. -/
theorem resolventForm_one_level {r : ℝ} (φ : ℓ²(X, ℂ)) {ψ : ℓ²(X, ℂ)}
    (h : ∀ x, ψ x ≠ 0 → d x = ε + r) :
    resolventForm d ε φ ψ = ((r⁻¹ : ℝ) : ℂ) * ⟪φ, ψ⟫_ℂ := by
  rw [← inner_smul_right, lp.inner_eq_tsum, resolventForm]
  refine tsum_congr fun x ↦ ?_
  rw [RCLike.inner_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : ψ x = 0
  · simp [hz]
  rw [h x hz, add_sub_cancel_left]
  ring

/-- The matrix element between finite linear combinations is the sesquilinear sum of the matrix
elements, if the values of `d` other than `ε` have a distance of at least `δ > 0` from `ε`. -/
theorem resolventForm_sum_complex {I J : Type*} [Fintype I] [Fintype J]
    (hδ : 0 < δ) (hd : ∀ x, d x = ε ∨ δ ≤ |d x - ε|) (v : I → ℂ) (w : J → ℂ)
    (φ : I → ℓ²(X, ℂ)) (ψ : J → ℓ²(X, ℂ)) :
    resolventForm d ε (∑ i, v i • φ i) (∑ j, w j • ψ j) =
      ∑ i, ∑ j, star (v i) * w j * resolventForm d ε (φ i) (ψ j) := by
  rw [← inner_bandInverse hδ hd, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_bandInverse, mul_assoc]
  rfl

/-- If the values of `d` other than `ε` have a distance of at least `δ > 0` from `ε`, an operator
with matrix elements only between points with the same value of `d` commutes with the reduced
resolvent. -/
theorem commute_bandInverse_of_support (hδ : 0 < δ)
    (hd : ∀ x, d x = ε ∨ δ ≤ |d x - ε|) {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hS : ∀ x y, S (ketL2 y) x ≠ 0 → d y = d x) :
    Commute S (bandInverse d ε δ hδ hd) := by
  classical
  have h : ∀ y, bandInverse d ε δ hδ hd (ketL2 y) =
      ((d y - ε : ℝ) : ℂ)⁻¹ • ketL2 y := fun y ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [bandInverse_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    split_ifs with hxy
    · rw [hxy]
      push_cast
      rfl
    · simp
  refine ext_ketL2_apply fun x y ↦ ?_
  change S (bandInverse d ε δ hδ hd (ketL2 y)) x = bandInverse d ε δ hδ hd (S (ketL2 y)) x
  rw [h, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bandInverse_apply]
  by_cases hx : S (ketL2 y) x = 0
  · simp [hx]
  rw [hS x y hx]
  push_cast
  rfl

/-- Let the values of `d` other than `ε` have a distance of at least `δ > 0` from `ε`. Let the
isometry `S` have matrix elements only between points with the same value of `d`, and let
`S φ = z φ`, `S ψ = w ψ`. If the matrix element of the reduced resolvent between `φ` and `ψ` is not
zero, then `z = w`. -/
theorem eq_phase_of_resolventForm_ne_zero (hδ : 0 < δ)
    (hd : ∀ x, d x = ε ∨ δ ≤ |d x - ε|) {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hS : ∀ x y, S (ketL2 y) x ≠ 0 → d y = d x) (hi : ∀ v, ‖S v‖ = ‖v‖)
    {φ ψ : ℓ²(X, ℂ)} {z w : ℂ} (hφ : S φ = z • φ) (hψ : S ψ = w • ψ)
    (hn : resolventForm d ε φ ψ ≠ 0) : z = w := by
  rw [← inner_bandInverse hδ hd] at hn
  let R := bandInverse d ε δ hδ hd
  have hc : S (R ψ) = R (S ψ) :=
    DFunLike.congr_fun (commute_bandInverse_of_support hδ hd hS).eq ψ
  have hu : ∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b ↦
    (⟨S.toLinearMap, hi⟩ : ℓ²(X, ℂ) →ₗᵢ[ℂ] ℓ²(X, ℂ)).inner_map_map a b
  have hz : ‖z‖ = 1 := by
    have h := hi φ
    rw [hφ, norm_smul] at h
    refine mul_right_cancel₀ (show ‖φ‖ ≠ 0 from norm_ne_zero_iff.mpr fun h ↦
      hn (by rw [h, inner_zero_left])) ?_
    rwa [one_mul]
  have h := hu φ (R ψ)
  rw [hc, hφ, hψ, map_smul, inner_smul_left, inner_smul_right] at h
  have hz' : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  apply mul_right_cancel₀ hn
  change z * ⟪φ, R ψ⟫_ℂ = w * ⟪φ, R ψ⟫_ℂ
  rw [← h, ← mul_assoc, hz', one_mul]
  rw [h]

end LGT.PatternGap
