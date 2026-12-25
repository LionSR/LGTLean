/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTailDynamics
import LGTLean.Reduction.TrialGroundState
import QICLean.Analysis.Norm.UnitNormalizationDistance

/-!
# The ground state of a truncated Hamiltonian

Let `H = d + T` on `ℓ²(X)`, with an unbounded diagonal term `d` and a bounded self-adjoint operator
`T`, and let `Ω` be a normalized ground state of `H` with energy `E₀` and gap `Δ`: every finitely
supported `y ⟂ Ω` satisfies `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` (`LGT.FluxTail.IsGappedGroundState`). Let
`B ⊆ X` be a finite set of configurations, given as the range of an embedding `e : I ↪ X`, and let
`H_B` be the matrix of `H` on `B` (`LGT.FluxTail.boxMatrix`).

If the weight of `Ω` outside `B` is at most `η²`, `‖T‖ ≤ τ` and `4 τ η ≤ Δ`, `η ≤ 1/2`, then `H_B`
has a unique ground state `Φ`, of energy at most `E₀ + 2 τ η` and with a gap of at least `Δ/2`, and
for a suitable phase of `Φ`

`‖Ω - Φ‖ ≤ 2 η (1 + 2 τ / Δ)`

(`LGT.FluxTail.exists_isGapped_boxMatrix`). The norm `τ` of all of `T` grows with the volume. It is
not needed: with `‖1_B T 1_{Bᶜ} Ω‖ ≤ ρ` in place of `τ η` the same holds
(`LGT.FluxTail.exists_isGapped_boxMatrix_of_crossing`), and this norm is a sum over the terms that
cross the boundary of the box, each weighted with the part of `Ω` that lies outside at the sites of
the term (`LGT.FluxTail.norm_cut_hoppingPart_cut_compl_le`). The trial state is the normalized
restriction of `Ω` to `B`: since `d` commutes with the restriction, it is an eigenvector of `H_B` up
to the vector `1_B T 1_{Bᶜ} Ω` of norm at most `τ η`, and every vector on `B` orthogonal to it is
orthogonal to `Ω`, so that the gap of `H` bounds its energy.

For the operators of `LGT.FluxTail.HopData` the hypotheses are stated with the action and the energy
form of the data, `LGT.FluxTail.HopData.IsGappedGroundState`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.IsGappedGroundState`, `LGT.FluxTail.HopData.IsGappedGroundState` — a normalized
  ground state with a gap.
* `LGT.FluxTail.boxIncl` — functions on the box as functions on `X`.
* `LGT.FluxTail.boxMatrix` — the matrix of the truncated Hamiltonian.

## Main results

* `LGT.FluxTail.exists_isGapped_boxMatrix_of_crossing` — the same as the next theorem, with the
  terms across the boundary of the box in place of the norm of `T`.
* `LGT.FluxTail.exists_isGapped_boxMatrix` — **the truncated Hamiltonian has a gapped ground state
  close to the exact one**.
* `LGT.FluxTail.boxMatrix_hoppingPart_apply` — the matrix elements for `LGT.FluxTail.HopData`.
-/

open scoped ENNReal ComplexConjugate lp InnerProductSpace
open Matrix ManyBody

noncomputable section

namespace LGT

namespace FluxTail

variable {X K I : Type*}

/-! ### Gapped ground states -/

/-- `Ω` is **a normalized ground state with gap `Δ`** of `H = d + T`, `d` a diagonal term and `T` a
bounded operator on `ℓ²(X)`: `‖Ω‖ = 1`, `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every
finitely supported `y` orthogonal to `Ω`. -/
structure IsGappedGroundState (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ω : ℓ²(X, ℂ))
    (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  eigen : ∀ x, d x * Ω x + T Ω x = E₀ * Ω x
  gap : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → ⟪Ω, y⟫_ℂ = 0 →
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re

/-! ### The weight outside a box -/

/-- The weight on a smaller set is smaller. -/
theorem norm_cut_le_of_subset {S B : Set X} (h : S ⊆ B) (ψ : ℓ²(X, ℂ)) :
    ‖cut S ψ‖ ≤ ‖cut B ψ‖ := by
  have h1 : cut S ψ = cut S (cut B ψ) := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, cut_apply_of_mem (h hx)]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  rw [h1]
  exact norm_cut_apply_le _ _

/-- The weight on a union is at most the sum of the weights. -/
theorem norm_cut_le_sum {L : Type*} (s : Finset L) {B : Set X} {S : L → Set X}
    (hB : ∀ x ∈ B, ∃ e ∈ s, x ∈ S e) (ψ : ℓ²(X, ℂ)) : ‖cut B ψ‖ ≤ ∑ e ∈ s, ‖cut (S e) ψ‖ := by
  have h1 := norm_sq_cut_le_sum (L := s) (S := fun e ↦ S e)
    (fun x hx ↦ (hB x hx).elim fun e he ↦ ⟨⟨e, he.1⟩, he.2⟩) ψ
  rw [Finset.sum_coe_sort s fun e ↦ ‖cut (S e) ψ‖ ^ 2] at h1
  exact le_of_sq_le_sq (h1.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun e _ ↦ norm_nonneg _))
    (Finset.sum_nonneg fun e _ ↦ norm_nonneg _)

/-! ### Functions on the box -/

section Box

variable [Fintype I] (e : I ↪ X)

/-- A function on the box as a function on `X` that vanishes outside the box. -/
def boxIncl : EuclideanSpace ℂ I →ₗᵢ[ℂ] ℓ²(X, ℂ) where
  toFun v := ⟨Function.extend e v 0, by
    refine memℓp_two_iff.2 (summable_of_hasFiniteSupport ?_)
    refine (Set.finite_range e).subset fun x hx ↦ ?_
    by_contra h
    exact hx (by simp [Function.extend_apply' _ _ _ h])⟩
  map_add' v w := lp.ext <| funext fun x ↦ by
    by_cases h : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := h
      rw [lp.coeFn_add, Pi.add_apply]
      simp [e.injective.extend_apply]
    · rw [lp.coeFn_add, Pi.add_apply]
      simp [Function.extend_apply' _ _ _ h]
  map_smul' c v := lp.ext <| funext fun x ↦ by
    by_cases h : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := h
      simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← tsum_norm_sq, EuclideanSpace.norm_sq_eq, ← tsum_fintype (L := .unconditional _)]
    refine (e.injective.tsum_eq fun x hx ↦ ?_).symm.trans (tsum_congr fun i ↦ ?_)
    · by_contra h
      exact hx (by simp [Function.extend_apply' _ _ _ h])
    · simp [e.injective.extend_apply]

@[simp]
theorem boxIncl_apply_self (v : EuclideanSpace ℂ I) (i : I) : boxIncl e v (e i) = v i :=
  e.injective.extend_apply _ _ _

theorem boxIncl_apply_of_notMem (v : EuclideanSpace ℂ I) {x : X} (hx : x ∉ Set.range e) :
    boxIncl e v x = 0 :=
  Function.extend_apply' _ _ _ hx

theorem finite_support_boxIncl (v : EuclideanSpace ℂ I) :
    (Function.support (boxIncl e v)).Finite :=
  (Set.finite_range e).subset fun _ hx ↦ by_contra fun h ↦ hx (boxIncl_apply_of_notMem e v h)

/-- The restriction of a function on `X` to the box. -/
def boxRestr (ψ : ℓ²(X, ℂ)) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i ↦ ψ (e i)

omit [Fintype I] in
@[simp]
theorem boxRestr_apply (ψ : ℓ²(X, ℂ)) (i : I) : boxRestr e ψ i = ψ (e i) :=
  rfl

/-- The restriction to the box, extended by zero, is the projection `1_B`. -/
theorem boxIncl_boxRestr (ψ : ℓ²(X, ℂ)) : boxIncl e (boxRestr e ψ) = cut (Set.range e) ψ := by
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hx : x ∈ Set.range e
  · rw [cut_apply_of_mem hx]
    obtain ⟨i, rfl⟩ := hx
    rw [boxIncl_apply_self, boxRestr_apply]
  · rw [cut_apply_of_notMem hx, boxIncl_apply_of_notMem e _ hx]

/-- Restriction to the box is the adjoint of the inclusion. -/
theorem inner_boxIncl (v : EuclideanSpace ℂ I) (ψ : ℓ²(X, ℂ)) :
    ⟪boxIncl e v, ψ⟫_ℂ = ⟪v, boxRestr e ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, PiLp.inner_apply, ← tsum_fintype (L := .unconditional _)]
  refine (e.injective.tsum_eq fun x hx ↦ ?_).symm.trans (tsum_congr fun i ↦ ?_)
  · by_contra h
    exact hx (by simp [boxIncl_apply_of_notMem e v h])
  · rw [boxIncl_apply_self, boxRestr_apply]

theorem norm_boxRestr_le (ψ : ℓ²(X, ℂ)) : ‖boxRestr e ψ‖ ≤ ‖ψ‖ := by
  rw [← (boxIncl e).norm_map, boxIncl_boxRestr]
  exact norm_cut_apply_le _ _

/-! ### The matrix of the truncated Hamiltonian -/

variable [DecidableEq I]

/-- **The matrix of `H = d + T` on the box**, with the elements `⟨e i, H e j⟩`. -/
def boxMatrix (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Matrix I I ℂ :=
  diagonal (fun i ↦ (d (e i) : ℂ)) +
    Matrix.of fun i j ↦ T (boxIncl e (EuclideanSpace.single j 1)) (e i)

variable {e} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem toEuclideanLin_boxMatrix (v : EuclideanSpace ℂ I) (i : I) :
    toEuclideanLin (boxMatrix e d T) v i = d (e i) * v i + T (boxIncl e v) (e i) := by
  rw [toLpLin_apply, boxMatrix, add_mulVec, WithLp.ofLp_toLp, Pi.add_apply, mulVec_diagonal]
  congr 1
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hT : T (boxIncl e v) = ∑ j, v j • T (boxIncl e (EuclideanSpace.single j 1)) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  rw [hT, sum_smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The matrix elements of `T` on the box. -/
theorem apply_boxIncl_single (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (i j : I) :
    T (boxIncl e (EuclideanSpace.single j 1)) (e i) =
      ⟪boxIncl e (EuclideanSpace.single i 1), T (boxIncl e (EuclideanSpace.single j 1))⟫_ℂ := by
  rw [inner_boxIncl, EuclideanSpace.inner_single_left, map_one, one_mul, boxRestr_apply]

/-- The truncated Hamiltonian is Hermitian. -/
theorem isHermitian_boxMatrix (hT : IsSelfAdjoint T) : (boxMatrix e d T).IsHermitian := by
  refine (isHermitian_diagonal_of_self_adjoint _
    (funext fun i ↦ Complex.conj_ofReal (d (e i)))).add ?_
  ext i j
  rw [conjTranspose_apply, of_apply, of_apply, apply_boxIncl_single, apply_boxIncl_single,
    Complex.star_def, inner_conj_symm]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) _ _

/-- The energy of a function on the box under the truncated Hamiltonian is its energy under `H`. -/
theorem re_inner_boxMatrix (v : EuclideanSpace ℂ I) :
    (⟪v, toEuclideanLin (boxMatrix e d T) v⟫_ℂ).re =
      ∑' x, d x * ‖boxIncl e v x‖ ^ 2 + (⟪boxIncl e v, T (boxIncl e v)⟫_ℂ).re := by
  have h1 : ∑' x, d x * ‖boxIncl e v x‖ ^ 2 = ∑ i, d (e i) * ‖v i‖ ^ 2 := by
    rw [← tsum_fintype (L := .unconditional _)]
    refine (e.injective.tsum_eq fun x hx ↦ ?_).symm.trans (tsum_congr fun i ↦ ?_)
    · by_contra h
      exact hx (by simp [boxIncl_apply_of_notMem e v h])
    · rw [boxIncl_apply_self]
  rw [h1, inner_boxIncl, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_boxMatrix, boxRestr_apply, inner_add_right, Complex.add_re]
  congr 1
  rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **The restriction of an eigenvector to a box as a trial state.** Let `Ω` be a normalized
eigenvector of `H = d + T` on `ℓ²(X)` with the eigenvalue `E₀`. Let the weight of `Ω` outside a
finite box `B` be at most `η²`, `η ≤ 1/2`, and let `‖1_B T 1_{Bᶜ} Ω‖ ≤ ρ`. The normalized
restriction `φ` of `Ω` to the box satisfies `‖H_B φ - E₀ φ‖ ≤ 2 ρ` and `‖Ω - φ‖ ≤ 2 η`. -/
theorem exists_trial_state_of_crossing {Ω : ℓ²(X, ℂ)} {E₀ : ℝ} (hΩ : ‖Ω‖ = 1)
    (heigen : ∀ x, d x * Ω x + T Ω x = E₀ * Ω x) {η ρ : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hη2 : η ≤ 1 / 2)
    (hρ : ‖cut (Set.range e) (T (cut (Set.range e)ᶜ Ω))‖ ≤ ρ) :
    ∃ (c : ℂ) (φ : EuclideanSpace ℂ I), c ≠ 0 ∧ φ = c • boxRestr e Ω ∧ ‖φ‖ = 1 ∧
      ‖toEuclideanLin (boxMatrix e d T) φ - (E₀ : ℂ) • φ‖ ≤ 2 * ρ ∧
      ‖Ω - boxIncl e φ‖ ≤ 2 * η := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  set ψ : EuclideanSpace ℂ I := boxRestr e Ω with hψ
  have hJψ : boxIncl e ψ = cut (Set.range e) Ω := boxIncl_boxRestr e Ω
  have hsub : Ω - boxIncl e ψ = cut (Set.range e)ᶜ Ω := by rw [hJψ, sub_cut_apply]
  -- the norm of the trial state
  have hn : 1 / 2 ≤ ‖ψ‖ := by
    have h1 := norm_sub_norm_le Ω (boxIncl e ψ)
    rw [hsub, hΩ, (boxIncl e).norm_map] at h1
    linarith
  have hn0 : 0 < ‖ψ‖ := by linarith
  have hψ0 : ψ ≠ 0 := norm_pos_iff.1 hn0
  set φ : EuclideanSpace ℂ I := (‖ψ‖ : ℂ)⁻¹ • ψ with hφ
  have hφ1 : ‖φ‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hψ0
  -- the residual
  have hres0 : toEuclideanLin (boxMatrix e d T) ψ - (E₀ : ℂ) • ψ =
      -boxRestr e (T (cut (Set.range e)ᶜ Ω)) := by
    ext i
    have h2 : T (boxIncl e ψ) = T Ω - T (cut (Set.range e)ᶜ Ω) := by
      rw [← map_sub, ← hsub, sub_sub_cancel]
    have h3 : T (boxIncl e ψ) (e i) = T Ω (e i) - T (cut (Set.range e)ᶜ Ω) (e i) := by
      rw [h2]
      rfl
    have h4 := heigen (e i)
    change toEuclideanLin (boxMatrix e d T) ψ i - (E₀ : ℂ) * ψ i =
      -T (cut (Set.range e)ᶜ Ω) (e i)
    rw [toEuclideanLin_boxMatrix, h3, hψ, boxRestr_apply]
    linear_combination h4
  have hres : ‖toEuclideanLin (boxMatrix e d T) φ - (E₀ : ℂ) • φ‖ ≤ 2 * ρ := by
    have h2 : toEuclideanLin (boxMatrix e d T) φ - (E₀ : ℂ) • φ =
        (‖ψ‖ : ℂ)⁻¹ • -boxRestr e (T (cut (Set.range e)ᶜ Ω)) := by
      rw [← hres0, hφ, map_smul, smul_sub, smul_comm (E₀ : ℂ)]
    have h3 : ‖boxRestr e (T (cut (Set.range e)ᶜ Ω))‖ ≤ ρ := by
      rw [← (boxIncl e).norm_map, boxIncl_boxRestr]
      exact hρ
    rw [h2, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn0.le,
      inv_mul_le_iff₀ hn0]
    nlinarith
  refine ⟨(‖ψ‖ : ℂ)⁻¹, φ, inv_ne_zero (by exact_mod_cast hn0.ne'), hφ, hφ1, hres, ?_⟩
  have h6 := norm_inv_norm_smul_sub_le_two_mul hΩ (Φ := boxIncl e ψ)
    (norm_pos_iff.1 (by rw [(boxIncl e).norm_map]; exact hn0))
  rw [(boxIncl e).norm_map, ← map_smul, ← hφ, norm_sub_rev, norm_sub_rev (boxIncl e ψ),
    hsub] at h6
  linarith

/-- **The truncated Hamiltonian has a gapped ground state close to the exact one**, with an error
that sees the terms across the boundary of the box only. Let `Ω` be a normalized ground state of
`H = d + T` on `ℓ²(X)` with energy `E₀` and gap `Δ`, `T` bounded and self-adjoint. Let the weight of
`Ω` outside a finite box `B` be at most `η²`, `η ≤ 1/2`, and let `‖1_B T 1_{Bᶜ} Ω‖ ≤ ρ` with
`4 ρ ≤ Δ`. Then the matrix `H_B` of `H` on the box has a unique ground state `Φ`, of energy at most
`E₀ + 2 ρ`, the gap above it is at least `Δ/2`, and `‖Ω - Φ‖ ≤ 2 η + 4 ρ / Δ` for a suitable phase
of `Φ`. The norm of `T`, which grows with the volume, does not enter. -/
theorem exists_isGapped_boxMatrix_of_crossing (hT : IsSelfAdjoint T) {Ω : ℓ²(X, ℂ)}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (h : IsGappedGroundState d T Ω E₀ Δ) {η ρ : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hη2 : η ≤ 1 / 2)
    (hρ : ‖cut (Set.range e) (T (cut (Set.range e)ᶜ Ω))‖ ≤ ρ) (hsmall : 4 * ρ ≤ Δ) :
    ∃ (E : ℝ) (Φ : EuclideanSpace ℂ I), E ≤ E₀ + 2 * ρ ∧ ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix e d T) E (Δ / 2) ∧
      groundSpace (boxMatrix e d T) E = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl e Φ‖ ≤ 2 * η + 4 * ρ / Δ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  obtain ⟨c, φ, hc, hφ, hφ1, hres, h5⟩ :=
    exists_trial_state_of_crossing h.norm_eq_one h.eigen hη hη2 hρ
  -- vectors on the box orthogonal to the trial state
  have horth (v : EuclideanSpace ℂ I) (hv : ⟪φ, v⟫_ℂ = 0) :
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (boxMatrix e d T) v⟫_ℂ).re := by
    have h2 : ⟪boxRestr e Ω, v⟫_ℂ = 0 := by
      rw [hφ, inner_smul_left] at hv
      exact (mul_eq_zero.1 hv).resolve_left (by simpa using hc)
    have h3 : ⟪Ω, boxIncl e v⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_boxIncl, inner_conj_symm]
      exact h2
    have h4 := h.gap (boxIncl e v) (finite_support_boxIncl e v) h3
    rwa [(boxIncl e).norm_map, ← re_inner_boxMatrix] at h4
  have hlt : 2 * ρ < Δ := by linarith
  obtain ⟨E, Φ, hE, hΦ, hgap, hspan, hdist⟩ :=
    exists_isGapped_of_trial_state (isHermitian_boxMatrix hT) hlt hφ1 hres horth
  refine ⟨E, Φ, hE, hΦ, hgap.mono (by linarith), hspan, ?_⟩
  have h7 : ‖Ω - boxIncl e Φ‖ ≤ ‖Ω - boxIncl e φ‖ + ‖φ - Φ‖ := by
    rw [← (boxIncl e).norm_map (φ - Φ), map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h8 : √2 * (2 * ρ) / Δ ≤ 4 * ρ / Δ := by
    have h9 : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
    rw [show 4 * ρ = 2 * (2 * ρ) by ring]
    gcongr
  linarith

/-- **The truncated Hamiltonian has a gapped ground state close to the exact one.** Let `Ω` be a
normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀` and gap `Δ`, where `T` is bounded
and self-adjoint with `‖T‖ ≤ τ`, and let the weight of `Ω` outside a finite box be at most `η²`,
with `η ≤ 1/2` and `4 τ η ≤ Δ`. Then the matrix `H_B` of `H` on the box has a unique ground state
`Φ`, of energy at most `E₀ + 2 τ η`, the gap above it is at least `Δ/2`, and
`‖Ω - Φ‖ ≤ 2 η (1 + 2 τ / Δ)` for a suitable phase of `Φ`. -/
theorem exists_isGapped_boxMatrix (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ) {Ω : ℓ²(X, ℂ)}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (h : IsGappedGroundState d T Ω E₀ Δ) {η : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hη2 : η ≤ 1 / 2) (hsmall : 4 * τ * η ≤ Δ) :
    ∃ (E : ℝ) (Φ : EuclideanSpace ℂ I), E ≤ E₀ + 2 * τ * η ∧ ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix e d T) E (Δ / 2) ∧
      groundSpace (boxMatrix e d T) E = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl e Φ‖ ≤ 2 * η * (1 + 2 * τ / Δ) := by
  obtain ⟨E, Φ, hE, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_boxMatrix_of_crossing (ρ := τ * η)
    hT hΔ h hη hη2 ((norm_cut_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hτ hη (norm_nonneg _) ((norm_nonneg _).trans hτ)))) (by linarith)
  exact ⟨E, Φ, by linarith, hΦ, hgap, hspan, hdist.trans_eq (by ring)⟩

end Box

/-! ### Weighted permutations -/

section HopData

variable [Fintype K] (𝓗 : HopData X K)

/-- The energy form of `LGT.FluxTail.HopData` is the form of the diagonal term plus that of the
hopping part. -/
theorem form_eq (ψ : ℓ²(X, ℂ)) :
    𝓗.form ψ = ∑' x, 𝓗.diag x * ‖ψ x‖ ^ 2 + (⟪ψ, hoppingPart 𝓗 ψ⟫_ℂ).re := by
  rw [HopData.form, hoppingPart, _root_.sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ⟪ψ, hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) ψ⟫_ℂ =
      ∑' x, conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)) := by
    rw [lp.inner_eq_tsum]
    exact tsum_congr fun x ↦ by rw [RCLike.inner_apply, hopOp_apply, mul_comm]
  rw [_root_.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, Complex.add_re,
    ← h1, ← inner_conj_symm (hopOp _ _ _ ψ), Complex.conj_re, two_mul]

/-- `Ω` is **a normalized ground state with gap `Δ`** of the operator `H` of
`LGT.FluxTail.HopData`: `‖Ω‖ = 1`, `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every
finitely supported `y` orthogonal to `Ω`. That `E₀` is a lower bound of the energy follows
(`LGT.FluxTail.HopData.IsGappedGroundState.isLowerBound`). -/
structure HopData.IsGappedGroundState (Ω : ℓ²(X, ℂ)) (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  eigen : ∀ x, 𝓗.act Ω x = E₀ * Ω x
  gap : ∀ y : X →₀ ℂ, ∑ x ∈ y.support, conj (Ω x) * y x = 0 →
    (E₀ + Δ) * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y

/-- A weighted permutation carries into `B` only what lies on the set `S` that contains the points
outside `B` which the permutation reaches from `B`. -/
theorem norm_cut_hopOp_cut_compl_le (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X)
    {B S : Set X} (hS : ∀ x ∈ B, σ x ∉ B → σ x ∈ S) (ψ : ℓ²(X, ℂ)) :
    ‖cut B (hopOp c hc σ (cut Bᶜ ψ))‖ ≤ |C| * ‖cut S ψ‖ := by
  have h1 : cut B (hopOp c hc σ (cut Bᶜ ψ)) = cut B (hopOp c hc σ (cut (Bᶜ ∩ S) ψ)) :=
    lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ B
      · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hopOp_apply, hopOp_apply]
        by_cases hσ : σ x ∈ B
        · rw [cut_apply_of_notMem (by simpa using hσ),
            cut_apply_of_notMem fun h : σ x ∈ Bᶜ ∩ S ↦ h.1 hσ]
        · rw [cut_apply_of_mem (by simpa using hσ),
            cut_apply_of_mem (show σ x ∈ Bᶜ ∩ S from ⟨hσ, hS x hx hσ⟩)]
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  rw [h1]
  refine (norm_cut_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  exact mul_le_mul (norm_hopOp_le _ _ _) (norm_cut_le_of_subset Set.inter_subset_right ψ)
    (norm_nonneg _) (abs_nonneg C)

/-- **The terms across the boundary of a set**: what the hopping part carries from `Bᶜ` into `B` is
bounded term by term, by the weight of the function on the points outside `B` that the term reaches
from `B`. -/
theorem norm_cut_hoppingPart_cut_compl_le {B : Set X}
    {S : K → Set X} (hS : ∀ k, ∀ x ∈ B, 𝓗.perm k x ∉ B → 𝓗.perm k x ∈ S k)
    (hS' : ∀ k, ∀ x ∈ B, (𝓗.perm k).symm x ∉ B → (𝓗.perm k).symm x ∈ S k) (ψ : ℓ²(X, ℂ)) :
    ‖cut B (hoppingPart 𝓗 (cut Bᶜ ψ))‖ ≤ 2 * ∑ k, |𝓗.bound k| * ‖cut (S k) ψ‖ := by
  rw [hoppingPart, _root_.sum_apply, map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ ↦ ?_
  rw [_root_.add_apply, map_add, adjoint_hopOp, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_cut_hopOp_cut_compl_le _ _ _ (hS k) ψ) (norm_cut_hopOp_cut_compl_le _ _ _ (hS' k) ψ))

/-- The hopping part at a configuration. -/
theorem hoppingPart_apply (ψ : ℓ²(X, ℂ)) (x : X) :
    hoppingPart 𝓗 ψ x = ∑ k, (𝓗.coeff k x * ψ (𝓗.perm k x) +
      conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x)) := by
  rw [hoppingPart, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [adjoint_hopOp]; rfl

variable {𝓗} in
/-- A gapped ground state of `LGT.FluxTail.HopData` is one of the diagonal term plus the hopping
part. -/
theorem HopData.IsGappedGroundState.isGappedGroundState {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : 𝓗.IsGappedGroundState Ω E₀ Δ) :
    FluxTail.IsGappedGroundState 𝓗.diag (hoppingPart 𝓗) Ω E₀ Δ where
  norm_eq_one := h.norm_eq_one
  eigen x := by rw [← act_eq, h.eigen]
  gap y hy horth := by
    set Y : X →₀ ℂ := Finsupp.ofSupportFinite y hy with hY
    have hYy : (Y : X → ℂ) = y := Finsupp.ofSupportFinite_coe
    have h1 := h.gap Y (by
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := Y.support) fun x hx ↦ by
        rw [← hYy, Finsupp.notMem_support_iff.1 hx, inner_zero_right]] at horth
      rw [← horth]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [RCLike.inner_apply, hYy, mul_comm])
    rwa [hYy, tsum_norm_sq, form_eq] at h1

/-- The matrix elements of the hopping part on the box: `⟨x, (A_k + A_k†) y⟩` is
`c_k(x)` for `σ_k x = y`, plus the complex conjugate of `c_k(y)` for `σ_k y = x`. -/
theorem boxMatrix_hoppingPart_apply [Fintype I] [DecidableEq I] [DecidableEq X] (e : I ↪ X)
    (i j : I) :
    boxMatrix e 𝓗.diag (hoppingPart 𝓗) i j = (if i = j then (𝓗.diag (e i) : ℂ) else 0) +
      ∑ k, ((if 𝓗.perm k (e i) = e j then 𝓗.coeff k (e i) else 0) +
        if 𝓗.perm k (e j) = e i then conj (𝓗.coeff k (e j)) else 0) := by
  have hs (x : X) : boxIncl e (EuclideanSpace.single j 1) x = if x = e j then 1 else 0 := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hx
      simp [boxIncl_apply_self]
    · rw [boxIncl_apply_of_notMem e _ hx, ite_eq_right]
      rintro rfl
      exact hx ⟨j, rfl⟩
  rw [boxMatrix, Matrix.add_apply, diagonal_apply, of_apply, hoppingPart_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hs, hs]
  congr 1
  · simp
  · by_cases h : 𝓗.perm k (e j) = e i
    · rw [ite_eq_left h, ← h, Equiv.symm_apply_apply]
      simp
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rw [Equiv.symm_apply_eq]
      exact fun h' ↦ h h'.symm

end HopData

end FluxTail

end LGT
