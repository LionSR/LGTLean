/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandComparison

/-!
# Energy bounds above a band on subspaces with a symmetry

Let `H = d + T` on `ℓ²(X)`, with `d` the multiplication by a real function, possibly unbounded, and
`T` bounded and self-adjoint. `IsIsolatedBand F d T Ψ E Φ t γ` (`LGTLean/Reduction/SilentBand.lean`)
says that `Ψ 0, …, Ψ m` are orthonormal eigenvectors of `H` in the subspace `F` with the eigenvalues
`E k`, that `H ≥ γ` on the vectors of `F` orthogonal to all of them, and that `Φ` is another
orthonormal basis of the span of `Ψ 1, …, Ψ m` (the band), in which `H` has the matrix `t`.

This file bounds `⟪w, H w⟫` below for vectors `w ∈ F` in the domain of `H` that are orthogonal to
`Ψ 0` and to the eigenvectors of the band with energy below a number `b`: the bound is
`min γ b · ‖w‖²`. Two conditions give the orthogonality:

* `w ⟂ φ`, where `φ` is an eigenvector in the band such that every eigenvector of the band
  orthogonal to `φ` has energy at least `b`;
* `U w = -a w`, `a = ±1`, for a symmetry `U` of `H` that permutes the vectors `Φ` by an involution,
  where every eigenvector of the band with this sign has energy at least `b`.

## Main definitions

* `LGT.PatternGap.HasExcitationSeparation`: both bounds together.

## Main results

* `LGT.PatternGap.IsIsolatedBand.le_inner_of_band`,
  `LGT.PatternGap.IsIsolatedBand.le_inner_of_orthogonal_pair`,
  `LGT.PatternGap.IsIsolatedBand.le_inner_of_opposite`: the bounds.
* `LGT.PatternGap.HasExcitationSeparation.eq_smul`: uniqueness of the lowest excitation.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X I : Type*} [Fintype I] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ}
  {Φ : I → ℓ²(X, ℂ)} {t : Matrix I I ℂ} {γ : ℝ}

/-- Let `w ∈ F` be in the domain of `H`, orthogonal to `Ψ 0` and to every eigenvector of the band
with energy below `b`. Then `⟪w, H w⟫ ≥ min γ b · ‖w‖²`. -/
theorem IsIsolatedBand.le_inner_of_band (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) {b : ℝ} {w y : ℓ²(X, ℂ)} (hw : w ∈ F) (hw₀ : ⟪Ψ 0, w⟫_ℂ = 0)
    (hy : ∀ x, y x = (d x : ℂ) * w x + T w x)
    (hsmall : ∀ v ∈ Submodule.span ℂ (Set.range Φ), ∀ e : ℝ, e < b →
      (∀ x, (d x : ℂ) * v x + T v x = e * v x) → ⟪v, w⟫_ℂ = 0) :
    min γ b * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  refine le_inner_of_orthogonal_low hT h.mem h.orthonormal h.eigen
    (fun v hv z hz ho ↦ (mul_le_mul_of_nonneg_right (min_le_left γ b) (sq_nonneg _)).trans
      (h.gap v hv ho z hz)) hw (fun i ↦ ?_) hy
  refine Fin.cases (fun _ ↦ hw₀) (fun j hj ↦ ?_) i
  apply hsmall (Ψ j.succ) _ (E j.succ) (lt_of_lt_of_le hj (min_le_right _ _)) (h.eigen _)
  rw [h.span_eq]
  exact Submodule.subset_span (Set.mem_range_self j)

/-- Let `φ` be a normalized eigenvector in `F`, and suppose that every nonzero eigenvector in `F`
orthogonal to `φ` has energy at least `b`. Every eigenvector in `F` below `b` is then a multiple of
`φ`. -/
theorem eq_smul_of_orthogonal_bound (hT : IsSelfAdjoint T) {φ : ℓ²(X, ℂ)}
    {r b : ℝ} (hφ : φ ∈ F) (hn : ‖φ‖ = 1)
    (he : ∀ x, (d x : ℂ) * φ x + T φ x = r * φ x)
    (hbound : ∀ v ∈ F, v ≠ 0 → ∀ e : ℝ,
      (∀ x, (d x : ℂ) * v x + T v x = e * v x) → ⟪φ, v⟫_ℂ = 0 → b ≤ e)
    {w : ℓ²(X, ℂ)} {e : ℝ} (hw : w ∈ F)
    (hw' : ∀ x, (d x : ℂ) * w x + T w x = e * w x) (hb : e < b) :
    w = ⟪φ, w⟫_ℂ • φ := by
  by_cases h : r = e
  · subst r
    let v := w - ⟪φ, w⟫_ℂ • φ
    have hv : v ∈ F := F.sub_mem hw (F.smul_mem _ hφ)
    have ho : ⟪φ, v⟫_ℂ = 0 := by
      unfold v
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
      simp
    apply sub_eq_zero.mp
    by_contra hne
    refine hb.not_ge (hbound v hv hne e (fun x ↦ ?_) ho)
    simp only [v, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination hw' x - ⟪φ, w⟫_ℂ * he x
  have ho := inner_eq_zero_of_energy_ne hT h he hw'
  rw [ho, zero_smul]
  by_contra hne
  exact hb.not_ge (hbound w hw hne e hw' ho)

/-- Let `φ` be a normalized eigenvector in the band such that every eigenvector of the band
orthogonal to `φ` has energy at least `b`. Then `⟪w, H w⟫ ≥ min γ b · ‖w‖²` for all `w ∈ F` in the
domain of `H` orthogonal to `Ψ 0` and `φ`. -/
theorem IsIsolatedBand.le_inner_of_orthogonal_pair (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) {φ : ℓ²(X, ℂ)} {r b : ℝ}
    (hφ : φ ∈ Submodule.span ℂ (Set.range Φ)) (hn : ‖φ‖ = 1)
    (he : ∀ x, (d x : ℂ) * φ x + T φ x = r * φ x)
    (hbound : ∀ v ∈ Submodule.span ℂ (Set.range Φ), v ≠ 0 → ∀ e : ℝ,
      (∀ x, (d x : ℂ) * v x + T v x = e * v x) → ⟪φ, v⟫_ℂ = 0 → b ≤ e)
    {w y : ℓ²(X, ℂ)} (hw : w ∈ F) (hw₀ : ⟪Ψ 0, w⟫_ℂ = 0)
    (hwφ : ⟪φ, w⟫_ℂ = 0) (hy : ∀ x, y x = (d x : ℂ) * w x + T w x) :
    min γ b * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  refine h.le_inner_of_band hT hw hw₀ hy fun v hv e he' hv' ↦ ?_
  rw [eq_smul_of_orthogonal_bound hT hφ hn he hbound hv hv' he', inner_smul_left, hwφ, mul_zero]

/-- Let `U` be a symmetry of `H` that permutes the basis `Φ` of the band by an involution, and
`a = ±1`. If every eigenvector of the band with `U v = -a v` has energy at least `b`, then
`⟪w, H w⟫ ≥ min γ b · ‖w‖²` for all `w ∈ F` in the domain of `H` orthogonal to `Ψ 0` with
`U w = -a w`. Outside the band `U` need not be an involution. -/
theorem IsIsolatedBand.le_inner_of_opposite (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : IsEnergySymmetry d T F U)
    (ρ : I → I) (hρ : Function.Involutive ρ) (hΦ : ∀ i, U (Φ i) = Φ (ρ i))
    {a b : ℝ} (ha : a * a = 1)
    (hbound : ∀ v ∈ Submodule.span ℂ (Set.range Φ), v ≠ 0 → ∀ e : ℝ,
      (∀ x, (d x : ℂ) * v x + T v x = e * v x) → U v = -(a : ℂ) • v → b ≤ e)
    {w y : ℓ²(X, ℂ)} (hw : w ∈ F) (hw₀ : ⟪Ψ 0, w⟫_ℂ = 0)
    (hwU : U w = -(a : ℂ) • w) (hy : ∀ x, y x = (d x : ℂ) * w x + T w x) :
    min γ b * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  refine h.le_inner_of_band hT hw hw₀ hy fun v hv e he hv' ↦ ?_
  have hUv : U v ∈ Submodule.span ℂ (Set.range Φ) ∧ U (U v) = v := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    simp only [map_sum, map_smul, hΦ, hρ _]
    exact ⟨Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))), trivial⟩
  have ha' : (a : ℂ) * (a : ℂ) = 1 := by exact_mod_cast ha
  have hu : U v = (a : ℂ) • v := by
    apply sub_eq_zero.mp
    by_contra hn
    refine he.not_ge (hbound _ (Submodule.sub_mem _ hUv.1 (Submodule.smul_mem _ _ hv)) hn e
      (fun x ↦ ?_) ?_)
    · have h₁ := hU.energy v ((e : ℂ) • v) (fun x ↦ (hv' x).symm) x
      simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h₁ ⊢
      linear_combination -h₁ - (a : ℂ) * hv' x
    rw [map_sub, map_smul, hUv.2, neg_smul, smul_sub, smul_smul, ha', one_smul, neg_sub]
  have h₁ := hU.inner v w
  rw [hu, hwU, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, mul_neg,
    ha', neg_one_mul] at h₁
  apply (mul_eq_zero.mp (show (2 : ℂ) * ⟪v, w⟫_ℂ = 0 by
    rw [two_mul, ← neg_eq_iff_add_eq_zero, h₁])).resolve_left
  exact two_ne_zero

/-- Two lower bounds of `H = d + T` on vectors `w ∈ F` in its domain and orthogonal to `Ω`:
`⟪w, H w⟫ ≥ b₁ ‖w‖²` if `w` is also orthogonal to `φ`, and `⟪w, H w⟫ ≥ b₂ ‖w‖²` if `U w = -s w`. In
the application `Ω` is the ground state and `φ` the lowest excitation, with `U φ = s φ`. -/
structure HasExcitationSeparation (F : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ω φ : ℓ²(X, ℂ)) (s b₁ b₂ : ℝ) : Prop where
  /-- The bound on the vectors orthogonal to `Ω` and `φ`. -/
  orthogonal : ∀ w ∈ F, ⟪Ω, w⟫_ℂ = 0 → ⟪φ, w⟫_ℂ = 0 → ∀ y : ℓ²(X, ℂ),
    (∀ x, y x = (d x : ℂ) * w x + T w x) → b₁ * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re
  /-- The bound on the vectors orthogonal to `Ω` with the sign `-s`. -/
  opposite : ∀ w ∈ F, ⟪Ω, w⟫_ℂ = 0 → U w = -(s : ℂ) • w → ∀ y : ℓ²(X, ℂ),
    (∀ x, y x = (d x : ℂ) * w x + T w x) → b₂ * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re

variable {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω φ : ℓ²(X, ℂ)} {s b₁ b₂ : ℝ}

/-- The two bounds may be lowered. -/
theorem HasExcitationSeparation.mono (h : HasExcitationSeparation F d T U Ω φ s b₁ b₂)
    {c₁ c₂ : ℝ} (h₁ : c₁ ≤ b₁) (h₂ : c₂ ≤ b₂) :
    HasExcitationSeparation F d T U Ω φ s c₁ c₂ where
  orthogonal w hw h₀ hφ y hy := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans
    (h.orthogonal w hw h₀ hφ y hy)
  opposite w hw h₀ hU y hy := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
    (h.opposite w hw h₀ hU y hy)

/-- Let `φ` be a normalized eigenvector in `F` orthogonal to `Ω` with energy strictly below the
first bound. Every vector in the operator domain in `F`, orthogonal to `Ω` and of no higher mean
energy, is a multiple of `φ`. -/
theorem HasExcitationSeparation.eq_smul (h : HasExcitationSeparation F d T U Ω φ s b₁ b₂)
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : r < b₁) (hφ : φ ∈ F) (hn : ‖φ‖ = 1)
    (h₀ : ⟪Ω, φ⟫_ℂ = 0) (he : ∀ x, (d x : ℂ) * φ x + T φ x = r * φ x)
    {w y : ℓ²(X, ℂ)} (hw : w ∈ F) (hw₀ : ⟪Ω, w⟫_ℂ = 0)
    (hy : ∀ x, y x = (d x : ℂ) * w x + T w x)
    (hrw : (⟪w, y⟫_ℂ).re ≤ r * ‖w‖ ^ 2) : w = ⟪φ, w⟫_ℂ • φ := by
  let c := ⟪φ, w⟫_ℂ
  let v := w - c • φ
  let z := y - (c * r) • φ
  have hv : v ∈ F := F.sub_mem hw (F.smul_mem _ hφ)
  have ho : ⟪Ω, v⟫_ℂ = 0 := by simp [v, inner_sub_right, inner_smul_right, hw₀, h₀]
  have hp : ⟪φ, v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp [c]
  have hz (x : X) : z x = (d x : ℂ) * v x + T v x := by
    simp only [v, z, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hy]
    linear_combination c * he x
  have hφz : ⟪φ, z⟫_ℂ = 0 := by
    rw [← inner_energy_comm hT (z := (r : ℂ) • φ) (fun x ↦ (he x).symm) hz,
      inner_smul_left, hp, mul_zero]
  have hvφ : ⟪v, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, hp, map_zero]
  have hwv : w = v + c • φ := (sub_add_cancel _ _).symm
  have hyz : y = z + (c * r) • φ := (sub_add_cancel _ _).symm
  have hw' : ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [hwv, @norm_add_sq ℂ, inner_smul_right, hvφ, norm_smul, hn]
    simp
  have hm : (⟪w, y⟫_ℂ).re = (⟪v, z⟫_ℂ).re + r * ‖c‖ ^ 2 := by
    rw [hwv, hyz, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, hφz,
      inner_smul_right, hvφ, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp only [map_one, one_pow, mul_one, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.add_re, Complex.ofReal_re, mul_comm]
  rw [hw', hm] at hrw
  apply sub_eq_zero.mp
  by_contra hv'
  have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv') 2
  exact (mul_lt_mul_of_pos_right hr hpos).not_ge (by
    linarith only [hrw, h.orthogonal v hv ho hp z hz])

end LGT.PatternGap
