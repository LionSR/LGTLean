/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.SecondOrder

/-!
# Eigenvalue perturbation: Weyl's bound, compressions and a tail bound

On a finite-dimensional complex inner product space of dimension `n`, sort the eigenvalues of a
symmetric operator decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}`. This file compares the sorted eigenvalues
of two symmetric operators `H₁, H₂` whose difference is small only on part of the space.

* **Weyl's bound**: if `‖(H₂ - H₁) x‖ ≤ η ‖x‖` for every `x`, then
  `|λ_i(H₁) - λ_i(H₂)| ≤ η` for every `i`.
* **Compression**: the compression `P_U H|_U` of a symmetric operator to a subspace `U` is
  symmetric, so if the difference is small on `U`, the compressions of `H₁` and `H₂` have the
  same eigenvalues up to `η`, index by index (with multiplicity).
* **A tail bound**: let `H_j = S_j + g L` with `‖S_j‖ ≤ s`, `g > 0`, and `L` large off `U`,
  `t ‖x - P_U x‖² ≤ ⟨x, L x⟩`. Every vector `x` in the span of the eigenvectors of `H₁` with
  eigenvalues at most `e` has `‖x - P_U x‖ ≤ √((e + s) / (g t)) ‖x‖`: low-energy vectors lie
  close to `U`. If moreover `‖(H₂ - H₁) y‖ ≤ η ‖y‖` on `U`, then
  `|λ_i(H₁) - λ_i(H₂)| ≤ η + 4 s √((max (λ_i(H₁), λ_i(H₂)) + s) / (g t))`: the low eigenvalues
  of `H₁` and `H₂` agree, with multiplicity and in both directions, although `H₂ - H₁` need not
  be small off `U`.

The proofs are variational: the span of the eigenvectors of `H₁` with eigenvalues at most
`λ_i(H₁)` has dimension `n - i`, and on it the quadratic form of `H₂` is at most
`λ_i(H₁) + c` times `‖x‖²`, where `c` bounds the quadratic form of `H₂ - H₁` there; the upper
min–max step is `LinearMap.IsSymmetric.eigenvalue_le_of_trial_subspace` of QICLean. Writing
`x = y + z` with `y = P_U x`, the form of `H₂ - H₁` at `x` is the form at `y`, of size at most
`η ‖x‖²`, plus two cross terms of size at most `2 s ‖z‖ ‖x‖` each.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`,
next to the Weyl bound `Matrix.IsHermitian.abs_eigenvalues₀_sub_le` for matrices). It is stated
here while its interface is settled against its one application, the quantum-rotor limit of the
Gauss-law penalty in `LGTLean.Examples.PenaltyPlaquetteRotorWindow`, and moves with the next
QICLean pin, together with `LGT.Feshbach`.

Source: the rotor limit of Zohar, Cirac and Reznik, arXiv:1503.02312, lines 1786–1793 (the
regime "where the expectation value, as well as the uncertainty of `δ` are much smaller than
`N₀`") and lines 1809–1811 (the electric energy from local scattering). Weyl's perturbation
bound: R. Bhatia, *Matrix Analysis*, section III.2.

## Main definitions

* `LGT.Perturbation.compressOn` — the compression `P_U T|_U` of an operator to a subspace.

## Main results

* `LGT.Perturbation.isSymmetric_compressOn`, `LGT.Perturbation.norm_compressOn_sub_le` — the
  compression of a symmetric operator is symmetric, and compressing does not increase the
  difference of two operators.
* `LGT.Perturbation.eigenvalues_le_add_of_re_inner_le` — the variational comparison, up to a
  unitary.
* `LGT.Perturbation.abs_eigenvalues_sub_le_of_isometry`, `LGT.Perturbation.abs_eigenvalues_sub_le`
  — Weyl's bound for symmetric operators, up to a unitary and as usually stated.
* `LGT.Perturbation.norm_sub_starProjection_le_of_re_inner_le` — the tail bound.
* `LGT.Perturbation.abs_eigenvalues_sub_le_of_tail` — eigenvalues of two operators that agree
  only on `U`, both directions.
-/

namespace LGT

open Submodule

open scoped InnerProductSpace

namespace Perturbation

section Compression

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : Submodule ℂ F)
  [U.HasOrthogonalProjection]

/-- **The compression `P_U T|_U` of an operator to a subspace `U`.** -/
noncomputable def compressOn (T : F →ₗ[ℂ] F) : U →ₗ[ℂ] U :=
  (U.orthogonalProjectionOnto : F →ₗ[ℂ] U) ∘ₗ T ∘ₗ U.subtype

variable {U}

/-- The compression applied to `y` and coerced to `F` is `P_U (T y)`. -/
theorem coe_compressOn_apply (T : F →ₗ[ℂ] F) (y : U) :
    (compressOn U T y : F) = U.starProjection (T y) := by
  rfl

/-- **The compression of a symmetric operator is symmetric.** -/
theorem isSymmetric_compressOn {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) :
    (compressOn U T).IsSymmetric := by
  intro x y
  have hx : U.starProjection (x : F) = x := starProjection_eq_self_iff.mpr x.property
  have hy : U.starProjection (y : F) = y := starProjection_eq_self_iff.mpr y.property
  rw [coe_inner, coe_inner, coe_compressOn_apply, coe_compressOn_apply,
    U.inner_starProjection_left_eq_right, hy, hT, ← U.inner_starProjection_left_eq_right, hx]

/-- **Compressing does not increase the difference of two operators.** -/
theorem norm_compressOn_sub_le (S T : F →ₗ[ℂ] F) (y : U) :
    ‖(compressOn U T - compressOn U S) y‖ ≤ ‖(T - S) y‖ := by
  rw [← norm_coe, LinearMap.sub_apply, Submodule.coe_sub, coe_compressOn_apply,
    coe_compressOn_apply,
    ← map_sub, LinearMap.sub_apply]
  exact U.norm_starProjection_apply_le _

end Compression

section MinMax

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {n : ℕ}

/-- **The variational comparison up to a unitary**: if the quadratic form of `T` at `W x` is at most
that of `S` at `x` plus `c ‖x‖²`, for a unitary `W` and all `x` in the span of the eigenvectors of
`S` with eigenvalues at most `λ_i(S)` (sorted decreasingly), then `λ_i(T) ≤ λ_i(S) + c`. -/
theorem eigenvalues_le_add_of_re_inner_le {S : E →ₗ[ℂ] E} {T : F →ₗ[ℂ] F} (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) (hE : Module.finrank ℂ E = n) (W : E ≃ₗᵢ[ℂ] F) (i : Fin n) {c : ℝ}
    (h : ∀ x ∈ span ℂ (hS.eigenvectorBasis hE '' Set.Ici i),
      RCLike.re ⟪W x, T (W x)⟫_ℂ ≤ RCLike.re ⟪x, S x⟫_ℂ + c * ‖x‖ ^ 2) :
    hT.eigenvalues (W.toLinearEquiv.finrank_eq.symm.trans hE) i ≤ hS.eigenvalues hE i + c := by
  refine hT.eigenvalue_le_of_trial_subspace (W.toLinearEquiv.finrank_eq.symm.trans hE)
    ((span ℂ (hS.eigenvectorBasis hE '' Set.Ici i)).map (W.toLinearEquiv : E →ₗ[ℂ] F)) _ ?_ i ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := Feshbach.re_inner_apply_le_of_mem_span_Ici hS hE i hx
    have h2 := h x hx
    change RCLike.re ⟪W x, T (W x)⟫_ℂ ≤ _ * ‖W x‖ ^ 2
    rw [W.norm_map]
    linarith
  · rw [LinearEquiv.finrank_map_eq, Feshbach.finrank_span_eigenvectorBasis_Ici hS hE i]

/-- **Weyl's perturbation bound up to a unitary**: if `‖T W x - W S x‖ ≤ η ‖x‖` for a unitary `W`
and every `x`, the eigenvalues of `S` and `T`, sorted decreasingly, differ by at most `η` index by
index. Bhatia, *Matrix Analysis*, section III.2, for `W = 1`. -/
theorem abs_eigenvalues_sub_le_of_isometry {S : E →ₗ[ℂ] E} {T : F →ₗ[ℂ] F} (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) (hE : Module.finrank ℂ E = n) (W : E ≃ₗᵢ[ℂ] F) {η : ℝ}
    (hη : ∀ x, ‖T (W x) - W (S x)‖ ≤ η * ‖x‖) (i : Fin n) :
    |hS.eigenvalues hE i -
      hT.eigenvalues (W.toLinearEquiv.finrank_eq.symm.trans hE) i| ≤ η := by
  have h (x : E) : |RCLike.re ⟪W x, T (W x)⟫_ℂ - RCLike.re ⟪x, S x⟫_ℂ| ≤ η * ‖x‖ ^ 2 := by
    rw [← W.inner_map_map x (S x), ← map_sub, ← inner_sub_right]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [W.norm_map]
    nlinarith [mul_le_mul_of_nonneg_left (hη x) (norm_nonneg x)]
  have h1 := eigenvalues_le_add_of_re_inner_le (c := η) hS hT hE W i fun x _ ↦ by
    linarith [(abs_le.mp (h x)).2]
  have h2 := eigenvalues_le_add_of_re_inner_le (c := η) hT hS
      (W.toLinearEquiv.finrank_eq.symm.trans hE) W.symm i fun x _ ↦ by
    have h3 := (abs_le.mp (h (W.symm x))).1
    rw [W.apply_symm_apply, W.symm.norm_map] at h3
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

variable {S T : F →ₗ[ℂ] F}

/-- **Weyl's perturbation bound** for symmetric operators: if `‖(T - S) x‖ ≤ η ‖x‖` for every
`x`, the eigenvalues of `S` and `T`, sorted decreasingly, differ by at most `η` index by index.
Bhatia, *Matrix Analysis*, section III.2. -/
theorem abs_eigenvalues_sub_le (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ F = n) {η : ℝ} (h : ∀ x, ‖(T - S) x‖ ≤ η * ‖x‖) (i : Fin n) :
    |hS.eigenvalues hn i - hT.eigenvalues hn i| ≤ η :=
  abs_eigenvalues_sub_le_of_isometry hS hT hn (.refl ℂ F) h i

variable (U : Submodule ℂ F)

/-- **The quadratic form of an operator small on `U`**: if `‖D y‖ ≤ η ‖y‖` on `U`,
`‖D x‖ ≤ d ‖x‖` everywhere and `‖x - P_U x‖ ≤ τ ‖x‖`, then
`Re ⟨x, D x⟩ ≤ (η + 2 d τ) ‖x‖²`. -/
theorem re_inner_le_of_norm_sub_starProjection_le {D : F →ₗ[ℂ] F} {η d τ : ℝ} (hη : 0 ≤ η)
    (hd : 0 ≤ d) (hU : ∀ y ∈ U, ‖D y‖ ≤ η * ‖y‖) (hD : ∀ x, ‖D x‖ ≤ d * ‖x‖) {x : F}
    (hx : ‖x - U.starProjection x‖ ≤ τ * ‖x‖) :
    RCLike.re ⟪x, D x⟫_ℂ ≤ (η + 2 * d * τ) * ‖x‖ ^ 2 := by
  set y := U.starProjection x
  set z := x - y
  have hxyz : x = y + z := by simp [z]
  have hy : ‖y‖ ≤ ‖x‖ := U.norm_starProjection_apply_le x
  have hsplit : ⟪x, D x⟫_ℂ = ⟪y, D y⟫_ℂ + ⟪y, D z⟫_ℂ + ⟪z, D x⟫_ℂ := by
    have hDx : D x = D y + D z := by rw [← map_add, ← hxyz]
    calc ⟪x, D x⟫_ℂ = ⟪y + z, D x⟫_ℂ := by rw [← hxyz]
      _ = ⟪y, D x⟫_ℂ + ⟪z, D x⟫_ℂ := inner_add_left _ _ _
      _ = _ := by rw [hDx, inner_add_right, ← hDx]
  have h1 : ‖⟪y, D y⟫_ℂ‖ ≤ η * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := hU y (U.starProjection_apply_mem x)
    have h0 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith [mul_le_mul_of_nonneg_left this h0, mul_le_mul hy hy h0 (norm_nonneg x)]
  have h2 : ‖⟪y, D z⟫_ℂ‖ ≤ d * τ * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖y‖ * ‖D z‖ ≤ ‖x‖ * (d * ‖z‖) :=
          mul_le_mul hy (hD z) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ * (d * (τ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hd) (norm_nonneg _)
      _ = d * τ * ‖x‖ ^ 2 := by ring
  have h3 : ‖⟪z, D x⟫_ℂ‖ ≤ d * τ * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖z‖ * ‖D x‖ ≤ (τ * ‖x‖) * (d * ‖x‖) :=
          mul_le_mul hx (hD x) (norm_nonneg _) (le_trans (norm_nonneg _) hx)
      _ = d * τ * ‖x‖ ^ 2 := by ring
  rw [hsplit]
  calc RCLike.re (⟪y, D y⟫_ℂ + ⟪y, D z⟫_ℂ + ⟪z, D x⟫_ℂ)
      ≤ ‖⟪y, D y⟫_ℂ + ⟪y, D z⟫_ℂ + ⟪z, D x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖⟪y, D y⟫_ℂ‖ + ‖⟪y, D z⟫_ℂ‖ + ‖⟪z, D x⟫_ℂ‖ := norm_add₃_le
    _ ≤ (η + 2 * d * τ) * ‖x‖ ^ 2 := by linarith

/-- **Low-energy vectors lie close to `U`**: let `‖(H - g L) x‖ ≤ s ‖x‖` for every `x`, with
`g > 0`, and `t ‖x - P_U x‖² ≤ Re ⟨x, L x⟩` (the term `L` is at least `t` off `U`). If
`Re ⟨x, H x⟩ ≤ e ‖x‖²`, then `‖x - P_U x‖ ≤ √((e + s) / (g t)) ‖x‖`. -/
theorem norm_sub_starProjection_le_of_re_inner_le {H L : F →ₗ[ℂ] F} {s t g e : ℝ} (hg : 0 < g)
    (ht : 0 < t) (hs : ∀ x, ‖(H - (g : ℂ) • L) x‖ ≤ s * ‖x‖)
    (hL : ∀ x, t * ‖x - U.starProjection x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ) {x : F}
    (hx : RCLike.re ⟪x, H x⟫_ℂ ≤ e * ‖x‖ ^ 2) :
    ‖x - U.starProjection x‖ ≤ √((e + s) / (g * t)) * ‖x‖ := by
  have hH : H x = (H - (g : ℂ) • L) x + (g : ℂ) • L x := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply]
    abel
  have hre : RCLike.re ⟪x, H x⟫_ℂ =
      RCLike.re ⟪x, (H - (g : ℂ) • L) x⟫_ℂ + g * RCLike.re ⟪x, L x⟫_ℂ := by
    rw [hH, inner_add_right, inner_smul_right, map_add]
    simp
  have hS : -(s * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, (H - (g : ℂ) • L) x⟫_ℂ := by
    have h1 := RCLike.abs_re_le_norm ⟪x, (H - (g : ℂ) • L) x⟫_ℂ
    have h2 := norm_inner_le_norm (𝕜 := ℂ) x ((H - (g : ℂ) • L) x)
    have h3 := mul_le_mul_of_nonneg_left (hs x) (norm_nonneg x)
    rw [abs_le] at h1
    nlinarith
  have hz : ‖x - U.starProjection x‖ ^ 2 ≤ (e + s) / (g * t) * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hg ht)]
    nlinarith [mul_le_mul_of_nonneg_left (hL x) hg.le]
  calc ‖x - U.starProjection x‖ = √(‖x - U.starProjection x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((e + s) / (g * t) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hz
    _ = √((e + s) / (g * t)) * ‖x‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **One direction of the comparison of operators that agree only on `U`**: let
`H_j = S_j + g L` with `‖S_j‖ ≤ s`, `g > 0`, and `t ‖x - P_U x‖² ≤ Re ⟨x, L x⟩`, and let
`‖(H₂ - H₁) y‖ ≤ η ‖y‖` on `U`. Then
`λ_i(H₂) ≤ λ_i(H₁) + η + 4 s √((λ_i(H₁) + s) / (g t))`. -/
theorem eigenvalues_le_add_of_tail {H₁ H₂ L : F →ₗ[ℂ] F} (hH₁ : H₁.IsSymmetric)
    (hH₂ : H₂.IsSymmetric) (hn : Module.finrank ℂ F = n) {η s t g : ℝ} (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hg : 0 < g) (ht : 0 < t) (hU : ∀ y ∈ U, ‖(H₂ - H₁) y‖ ≤ η * ‖y‖)
    (hs₁ : ∀ x, ‖(H₁ - (g : ℂ) • L) x‖ ≤ s * ‖x‖) (hs₂ : ∀ x, ‖(H₂ - (g : ℂ) • L) x‖ ≤ s * ‖x‖)
    (hL : ∀ x, t * ‖x - U.starProjection x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ) (i : Fin n) :
    hH₂.eigenvalues hn i ≤ hH₁.eigenvalues hn i +
      (η + 2 * (2 * s) * √((hH₁.eigenvalues hn i + s) / (g * t))) := by
  have hD : ∀ x, ‖(H₂ - H₁) x‖ ≤ 2 * s * ‖x‖ := fun x ↦ by
    have : (H₂ - H₁) x = (H₂ - (g : ℂ) • L) x - (H₁ - (g : ℂ) • L) x := by
      simp only [LinearMap.sub_apply]
      abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith [hs₁ x, hs₂ x])
  refine eigenvalues_le_add_of_re_inner_le hH₁ hH₂ hn (.refl ℂ F) i fun x hx ↦ ?_
  have h := re_inner_le_of_norm_sub_starProjection_le U hη (by positivity) hU hD
    (norm_sub_starProjection_le_of_re_inner_le U hg ht hs₁ hL
      (Feshbach.re_inner_apply_le_of_mem_span_Ici hH₁ hn i hx))
  rw [LinearMap.sub_apply, inner_sub_right, map_sub] at h
  exact sub_le_iff_le_add'.mp h

/-- **The low eigenvalues of operators that agree only on `U`, both directions**: let
`H_j = S_j + g L` with `‖S_j‖ ≤ s`, `g > 0`, and `t ‖x - P_U x‖² ≤ Re ⟨x, L x⟩` (the term `L`
is at least `t` off `U`), and let `‖(H₂ - H₁) y‖ ≤ η ‖y‖` on `U`. Then, sorting the eigenvalues
decreasingly,
`|λ_i(H₁) - λ_i(H₂)| ≤ η + 4 s √((max (λ_i(H₁), λ_i(H₂)) + s) / (g t))`, which is small for
the low eigenvalues when `g t` is large. -/
theorem abs_eigenvalues_sub_le_of_tail {H₁ H₂ L : F →ₗ[ℂ] F} (hH₁ : H₁.IsSymmetric)
    (hH₂ : H₂.IsSymmetric) (hn : Module.finrank ℂ F = n) {η s t g : ℝ} (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hg : 0 < g) (ht : 0 < t) (hU : ∀ y ∈ U, ‖(H₂ - H₁) y‖ ≤ η * ‖y‖)
    (hs₁ : ∀ x, ‖(H₁ - (g : ℂ) • L) x‖ ≤ s * ‖x‖) (hs₂ : ∀ x, ‖(H₂ - (g : ℂ) • L) x‖ ≤ s * ‖x‖)
    (hL : ∀ x, t * ‖x - U.starProjection x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ) (i : Fin n) :
    |hH₁.eigenvalues hn i - hH₂.eigenvalues hn i| ≤
      η + 4 * s * √((max (hH₁.eigenvalues hn i) (hH₂.eigenvalues hn i) + s) / (g * t)) := by
  have hU' : ∀ y ∈ U, ‖(H₁ - H₂) y‖ ≤ η * ‖y‖ := fun y hy ↦ by
    rw [← neg_sub, LinearMap.neg_apply, norm_neg]
    exact hU y hy
  have h1 := eigenvalues_le_add_of_tail U hH₁ hH₂ hn hη hs0 hg ht hU hs₁ hs₂ hL i
  have h2 := eigenvalues_le_add_of_tail U hH₂ hH₁ hn hη hs0 hg ht hU' hs₂ hs₁ hL i
  have hgt : 0 < g * t := mul_pos hg ht
  have hm₁ : √((hH₁.eigenvalues hn i + s) / (g * t)) ≤
      √((max (hH₁.eigenvalues hn i) (hH₂.eigenvalues hn i) + s) / (g * t)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith [le_max_left (hH₁.eigenvalues hn i) (hH₂.eigenvalues hn i)]) hgt.le)
  have hm₂ : √((hH₂.eigenvalues hn i + s) / (g * t)) ≤
      √((max (hH₁.eigenvalues hn i) (hH₂.eigenvalues hn i) + s) / (g * t)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith [le_max_right (hH₁.eigenvalues hn i) (hH₂.eigenvalues hn i)]) hgt.le)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hm₁ hs0,
    mul_le_mul_of_nonneg_left hm₂ hs0]

end MinMax

end Perturbation

end LGT
