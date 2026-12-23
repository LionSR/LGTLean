/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The reduced resolvent of a block-diagonal operator with a gap

Let `K` be a subspace of a complex inner product space of any dimension, `P` the orthogonal
projection onto it, and `h` a symmetric operator which preserves `K`, and hence `Kᗮ`, with
`h ≥ g > 0` on `Kᗮ`. The *reduced resolvent* of `h` is the inverse of `h` on `Kᗮ`, extended by
zero to `K`; it is the map `R` with `R x ∈ Kᗮ` and `h (R x) = x - P x`, in the notation of
degenerate perturbation theory `R = (1 - P) h⁻¹ (1 - P)`. This file proves that it exists on a
Hilbert space, is unique, symmetric and bounded by `1 / g`, and the elementary inequality behind
the lower bounds of the Feshbach–Schur method (`LGT.Feshbach.sub_sq_div_le_re_inner_add`).

This file states no gauge theory, and belongs in QICLean.

Source: the reduced resolvent is `S₀ = (1 - P₀)(H₀ - E₀)⁻¹(1 - P₀)` of standard degenerate
perturbation theory, as in the comparison of perturbative methods of S. Bravyi, D. P. DiVincenzo
and D. Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675, `longSWpaper_v5.tex`, lines 232–305.
-/

namespace LGT

namespace Feshbach

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-- A symmetric operator which preserves `K` preserves `Kᗮ`. -/
theorem apply_mem_orthogonal_of_forall_mem {h : E →ₗ[ℂ] E} (hh : h.IsSymmetric)
    (hK : ∀ x ∈ K, h x ∈ K) {x : E} (hx : x ∈ Kᗮ) : h x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  exact fun u hu ↦ by rw [← hh]; exact hx _ (hK u hu)

/-- A symmetric operator which vanishes on `K` has its range in `Kᗮ`. -/
theorem apply_mem_orthogonal {H₀ : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {x : E} (_hx : x ∈ Kᗮ) : H₀ x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← hH₀, hK u hu, inner_zero_left]

/-- The lower bound of the quadratic form of `H₀` on `Kᗮ` bounds the norm from below:
`g ‖x‖ ≤ ‖H₀ x‖` there. -/
theorem mul_norm_le_norm_apply {H₀ : E →ₗ[ℂ] E} {Δ : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) {x : E} (hx : x ∈ Kᗮ) :
    Δ * ‖x‖ ≤ ‖H₀ x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖x‖ * (Δ * ‖x‖) = Δ * ‖x‖ ^ 2 := by ring
      _ ≤ RCLike.re ⟪x, H₀ x⟫_ℂ := hgap x hx
      _ ≤ ‖x‖ * ‖H₀ x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- **An operator which commutes with `h` preserves the kernel `K` of `h`**, if `h ≥ g > 0` on
`Kᗮ`. -/
theorem apply_mem_of_commute [K.HasOrthogonalProjection] {h D : E →ₗ[ℂ] E} {g : ℝ}
    (hK : ∀ x ∈ K, h x = 0) (hg : 0 < g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, h x⟫_ℂ)
    (hDh : ∀ x, D (h x) = h (D x)) {x : E} (hx : x ∈ K) : D x ∈ K := by
  have h1 := mul_norm_le_norm_apply hgap (K.sub_starProjection_mem_orthogonal (D x))
  rw [map_sub, ← hDh, hK x hx, map_zero, hK _ (K.starProjection_apply_mem _), sub_zero,
    norm_zero] at h1
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hg))]
  exact K.starProjection_apply_mem _

/-- Pythagoras' theorem for `K` and `Kᗮ`. -/
theorem norm_add_sq_of_mem_orthogonal {φ θ : E} (hφ : φ ∈ K) (hθ : θ ∈ Kᗮ) :
    ‖φ + θ‖ ^ 2 = ‖φ‖ ^ 2 + ‖θ‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), Submodule.inner_right_of_mem_orthogonal hφ hθ, map_zero, mul_zero,
    add_zero]

/-- **The square completed**: if `S ≥ g > 0` on `Kᗮ` and the component of `S x` in `Kᗮ` has norm
at most `ρ`, then adding a vector of `Kᗮ` to `x` lowers the quadratic form of `S` by at most
`ρ² / g`. -/
theorem sub_sq_div_le_re_inner_add [K.HasOrthogonalProjection] {S : E →ₗ[ℂ] E}
    (hS : S.IsSymmetric) {g ρ : ℝ} (hg : 0 < g)
    (hgap : ∀ θ ∈ Kᗮ, g * ‖θ‖ ^ 2 ≤ RCLike.re ⟪θ, S θ⟫_ℂ) {x θ : E} (hθ : θ ∈ Kᗮ)
    (hρ : ‖S x - K.starProjection (S x)‖ ≤ ρ) :
    RCLike.re ⟪x, S x⟫_ℂ - ρ ^ 2 / g ≤ RCLike.re ⟪x + θ, S (x + θ)⟫_ℂ := by
  have h1 : ⟪θ, S x⟫_ℂ = ⟪θ, S x - K.starProjection (S x)⟫_ℂ := by
    rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hθ,
      sub_zero]
  have h2 : RCLike.re ⟪x, S θ⟫_ℂ = RCLike.re ⟪θ, S x⟫_ℂ := by
    rw [← hS, inner_re_symm]
  have h3 : -(‖θ‖ * ρ) ≤ RCLike.re ⟪θ, S x⟫_ℂ := by
    rw [h1]
    exact neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hρ (norm_nonneg θ))))
  have h4 : 2 * (‖θ‖ * ρ) ≤ g * ‖θ‖ ^ 2 + ρ ^ 2 / g := by
    have h5 := mul_nonneg hg.le (sq_nonneg (‖θ‖ - ρ / g))
    have h6 : g * (‖θ‖ - ρ / g) ^ 2 = g * ‖θ‖ ^ 2 + ρ ^ 2 / g - 2 * (‖θ‖ * ρ) := by
      field_simp
      ring
    linarith
  have h7 := hgap θ hθ
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add, h2]
  linarith

/-- `‖x - P x‖ ≤ ‖x‖`. -/
theorem norm_sub_starProjection_le [K.HasOrthogonalProjection] (x : E) :
    ‖x - K.starProjection x‖ ≤ ‖x‖ := by
  rw [← K.starProjection_orthogonal_val]
  exact Kᗮ.norm_starProjection_apply_le x

section Resolvent

variable [K.HasOrthogonalProjection] {h R : E →ₗ[ℂ] E} {g : ℝ}

/-- `⟨R x, h y⟩ = ⟨x, y⟩` for `y ∈ Kᗮ`. -/
theorem inner_resolvent_apply (hh : h.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) (x : E) {y : E} (hy : y ∈ Kᗮ) :
    ⟪R x, h y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← hh, (hR x).2, inner_sub_left,
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem x) hy, sub_zero]

/-- The reduced resolvent of a symmetric operator is symmetric. -/
theorem isSymmetric_resolvent (hh : h.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) : R.IsSymmetric := fun x y ↦ by
  have h1 := inner_resolvent_apply hh hR x (hR y).1
  rw [(hR y).2, inner_sub_right, Submodule.inner_left_of_mem_orthogonal
    (K.starProjection_apply_mem y) (hR x).1, sub_zero] at h1
  exact h1

/-- **The reduced resolvent is bounded by the inverse gap.** -/
theorem norm_resolvent_apply_le (hg : 0 < g)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, h x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) (x : E) : ‖R x‖ ≤ g⁻¹ * ‖x‖ := by
  have h1 := mul_norm_le_norm_apply hgap (hR x).1
  rw [(hR x).2] at h1
  rw [← div_eq_inv_mul, le_div_iff₀ hg, mul_comm]
  exact h1.trans (norm_sub_starProjection_le x)

/-- **The reduced resolvent is determined by the gap**: if `z ∈ Kᗮ` and `h z = x - P x`, then
`R x = z`. In particular `R y = λ⁻¹ y` for an eigenvector `y ∈ Kᗮ` of `h` with eigenvalue
`λ ≠ 0`. -/
theorem resolvent_apply_eq (hg : 0 < g)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, h x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) {x z : E} (hz : z ∈ Kᗮ)
    (hHz : h z = x - K.starProjection x) : R x = z := by
  have h1 := mul_norm_le_norm_apply hgap (Kᗮ.sub_mem (hR x).1 hz)
  rw [map_sub, (hR x).2, hHz, sub_self, norm_zero] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h1 hg) (norm_nonneg _)))

/-- An operator which commutes with `h`, and is symmetric and preserves `K`, commutes with the
reduced resolvent. -/
theorem resolvent_apply_of_commute (hg : 0 < g)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, h x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) {D : E →ₗ[ℂ] E}
    (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hDh : ∀ x, D (h x) = h (D x)) (x : E) :
    R (D x) = D (R x) := by
  have hP : D (K.starProjection x) = K.starProjection (D x) :=
    (K.eq_starProjection_of_mem_of_inner_eq_zero (hDK _ (K.starProjection_apply_mem x))
      fun w hw ↦ by
        rw [← map_sub]
        exact Submodule.inner_left_of_mem_orthogonal hw (apply_mem_orthogonal_of_forall_mem hD hDK
          (K.sub_starProjection_mem_orthogonal x))).symm
  refine resolvent_apply_eq hg hgap hR (apply_mem_orthogonal_of_forall_mem hD hDK (hR x).1) ?_
  rw [← hDh, (hR x).2, map_sub, hP]

/-- **The reduced resolvent exists on a Hilbert space**: a symmetric operator which preserves `K`
and is bounded below by `g > 0` on `Kᗮ` is invertible on `Kᗮ`. -/
theorem exists_resolvent_of_forall_mem [CompleteSpace E] (hh : h.IsSymmetric)
    (hK : ∀ x ∈ K, h x ∈ K) (hg : 0 < g)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, h x⟫_ℂ) :
    ∃ R : E →ₗ[ℂ] E, ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x := by
  let T : Kᗮ →ₗ[ℂ] Kᗮ := h.restrict fun x hx ↦ apply_mem_orthogonal_of_forall_mem hh hK hx
  have hTs : T.IsSymmetric := hh.restrict_invariant _
  have hTb : ∀ y : Kᗮ, g * ‖y‖ ≤ ‖T y‖ := fun y ↦ mul_norm_le_norm_apply hgap y.property
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun y hy ↦ by
    have h1 := hTb y
    rw [hy, norm_zero] at h1
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hg) (norm_nonneg _))
  have hclosed : IsClosed (LinearMap.range T : Set Kᗮ) := by
    have ha : AntilipschitzWith (Real.toNNReal g⁻¹) T := by
      refine AddMonoidHomClass.antilipschitz_of_bound T fun y ↦ ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hg.le), ← div_eq_inv_mul, le_div_iff₀ hg, mul_comm]
      exact hTb y
    rw [LinearMap.coe_range]
    exact ha.isClosed_range ((⟨T, hTs.continuous⟩ : Kᗮ →L[ℂ] Kᗮ).uniformContinuous)
  have hrange : LinearMap.range T = ⊤ := by
    have : CompleteSpace (LinearMap.range T) := hclosed.completeSpace_coe
    refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun y hy ↦ hT ?_)
    rw [map_zero]
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [← hTs, inner_zero_right]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self T w) hy
  let e := LinearEquiv.ofBijective T ⟨hT, LinearMap.range_eq_top.mp hrange⟩
  refine ⟨Kᗮ.subtype ∘ₗ (e.symm : Kᗮ →ₗ[ℂ] Kᗮ) ∘ₗ
    (Kᗮ.orthogonalProjectionOnto : E →ₗ[ℂ] Kᗮ), fun x ↦ ⟨(e.symm _).property, ?_⟩⟩
  have h1 := congrArg Subtype.val (e.apply_symm_apply (Kᗮ.orthogonalProjectionOnto x))
  change h (e.symm (Kᗮ.orthogonalProjectionOnto x) : E) = _
  rw [Submodule.orthogonalProjectionOnto_orthogonal] at h1 ⊢
  exact h1

/-- The reduced resolvent of an operator which vanishes on `K`. -/
theorem exists_resolvent [CompleteSpace E] {H₀ : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) :
    ∃ R : E →ₗ[ℂ] E, ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x :=
  exists_resolvent_of_forall_mem hH₀ (fun x hx ↦ by rw [hK x hx]; exact K.zero_mem) hΔ hgap

/-- **`P V R` from `R V P`**: if `R V x = c V x` for `x ∈ K`, with `c` real, then
`P V R y = c P V y` for every `y`, by the symmetry of `P`, `V` and `R`. -/
theorem starProjection_apply_resolvent {V : E →ₗ[ℂ] E}
    (hh : h.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x) {c : ℝ}
    (hc : ∀ x ∈ K, R (V x) = (c : ℂ) • V x) (y : E) :
    K.starProjection (V (R y)) = (c : ℂ) • K.starProjection (V y) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [← K.inner_starProjection_left_eq_right, ← hV, ← isSymmetric_resolvent hh hR,
    hc _ (K.starProjection_apply_mem w), inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hV, K.inner_starProjection_left_eq_right]

end Resolvent

end Feshbach

end LGT
