/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundStateClustering
import LGTLean.Reduction.BoxCompression

/-!
# Exponential clustering without a cutoff

Let `H = ∑_e u_e(x_e) + ∑_k T_k` on `ℓ²(𝔼 → κ)`, finitely many sites with any number of states,
with real functions `u_e` of any size and bounded self-adjoint operators `T_k` on the sites in
`S k`. Let `v` bound the sum of `‖T_k‖` over the terms whose supports meet that of a given term. If
`Ω` is a ground state with a gap `Δ` (`LGT.FluxTail.IsGappedGroundState`), then for `B` on sites
with `d = 0` and `X` on the sites `Z` with `d ≥ r ≥ 1`, `d` a function that changes by at most one
within the support of a term,

`|⟨B X⟩ - ⟨B⟩ ⟨X⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ r}`,

with `C` and `κ > 0` that depend on `Δ` and `v` only (`LGT.FluxTail.exists_clustering`). **There is
no cutoff, no restriction on the shape of the lattice or its dimension, and the functions `u_e` do
not enter.** The gap is a hypothesis.

*Proof.* On a large enough finite box the matrix of `H` has a unique ground state near `Ω`, with a
gap of at least `Δ/2` (`LGT.FluxTail.exists_isGapped_boxMatrix`), and its correlations decay with
constants that do not depend on the box (`ManyBody.exists_clustering_onsite`). How large the box has
to be depends on the system, but this does not matter: the box is removed at a fixed system.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {E κ : Type*} [Fintype E]

/-- **The matrices on a box are multiplicative** for operators on disjoint sets of sites. -/
theorem compressMatrix_boxConfig_mul [DecidableEq E] {A A' : Finset E} (hA : Disjoint A A')
    {O O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region A)
    (hO' : O' ∈ (configNet E κ).region A') (s : E → Finset κ) :
    compressMatrix (boxConfig s) (O * O') =
      compressMatrix (boxConfig s) O * compressMatrix (boxConfig s) O' := by
  classical
  ext x y
  set z : ∀ e, s e := A.piecewise y x with hz
  have hzz : boxConfig s z = A.piecewise (boxConfig s y) (boxConfig s x) := funext fun e ↦ by
    by_cases he : e ∈ A <;> simp [boxConfig, hz, he]
  rw [Matrix.mul_apply, compressMatrix_apply, configNet_mul_apply hA hO hO', ← hzz,
    Finset.sum_eq_single z]
  · rfl
  · intro w _ hw
    obtain ⟨e, he⟩ := Function.ne_iff.1 hw
    rw [compressMatrix_apply, compressMatrix_apply]
    by_cases heA : e ∈ A
    · rw [(mem_configNet_region_iff.1 hO').1 _ _ ⟨e, Finset.disjoint_left.1 hA heA, fun h ↦ he ?_⟩,
        mul_zero]
      rw [hz, Finset.piecewise_eq_of_mem _ _ _ heA]
      exact Subtype.ext h
    · rw [(mem_configNet_region_iff.1 hO).1 _ _ ⟨e, heA, fun h ↦ he ?_⟩, zero_mul]
      rw [hz, Finset.piecewise_eq_of_notMem _ _ _ heA]
      exact (Subtype.ext h).symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end ManyBody

namespace LGT

namespace FluxTail

variable {𝔼 κ K : Type*} [Fintype 𝔼] [Fintype K]

omit [Fintype 𝔼] in
/-- Every vector is small outside a finite box. -/
theorem exists_norm_cut_compl_boxConfig_lt (Ω : ConfigL2 𝔼 κ) {η : ℝ} (hη : 0 < η) :
    ∃ s : 𝔼 → Finset κ, ‖cut (Set.range (boxConfig s))ᶜ Ω‖ < η := by
  classical
  obtain ⟨F, hF⟩ := ((tendsto_cut Ω).eventually (Metric.ball_mem_nhds Ω hη)).exists
  refine ⟨fun e ↦ F.image fun k ↦ k e, lt_of_le_of_lt ?_ (mem_ball_iff_norm'.1 hF)⟩
  rw [sub_cut_apply]
  refine norm_cut_le_of_subset (Set.compl_subset_compl.2 fun k hk ↦ ?_) Ω
  exact ⟨fun e ↦ ⟨k e, Finset.mem_image_of_mem _ hk⟩, rfl⟩

/-- The expectation value on the box. -/
theorem inner_boxIncl_apply {X I : Type*} [Fintype I] [DecidableEq I] (e : I ↪ X)
    (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Φ : EuclideanSpace ℂ I) :
    ⟪boxIncl e Φ, O (boxIncl e Φ)⟫_ℂ = ⟪Φ, toEuclideanCLM (𝕜 := ℂ) (compressMatrix e O) Φ⟫_ℂ := by
  rw [inner_boxIncl]
  congr 1
  exact (WithLp.ofLp_injective 2 (boxRestr_apply_boxIncl O Φ))

/-- The matrix of the Hamiltonian on a box as a sum of terms on single sites and of the others. -/
theorem boxMatrix_eq_sum [DecidableEq 𝔼] [DecidableEq κ] (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ)
    (T : K → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ k, T k) =
      ∑ e, diagonal (fun x : Config (fun e ↦ s e) ↦ (u e (x e) : ℂ)) +
        ∑ k, compressMatrix (boxConfig s) (T k) := by
  rw [boxMatrix_eq_add_compressMatrix]
  congr 1
  · ext x y
    rw [Matrix.sum_apply]
    simp only [diagonal_apply]
    split_ifs with h
    · rw [Complex.ofReal_sum]
      rfl
    · exact Finset.sum_const_zero.symm
  · ext x y
    rw [compressMatrix_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply, Matrix.sum_apply]
    rfl

private theorem norm_inner_sub_inner_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω φ : 𝓗} (hΩ : ‖Ω‖ = 1) (hφ : ‖φ‖ = 1) (O : 𝓗 →L[ℂ] 𝓗) :
    ‖⟪Ω, O Ω⟫_ℂ - ⟪φ, O φ⟫_ℂ‖ ≤ 2 * ‖O‖ * ‖Ω - φ‖ := by
  have h1 : ⟪Ω, O Ω⟫_ℂ - ⟪φ, O φ⟫_ℂ = ⟪Ω - φ, O Ω⟫_ℂ + ⟪φ, O (Ω - φ)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) (Ω - φ) (O Ω)).trans
    (mul_le_mul_of_nonneg_left (O.le_opNorm Ω) (norm_nonneg _))
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) φ (O (Ω - φ))).trans
    (mul_le_mul_of_nonneg_left (O.le_opNorm (Ω - φ)) (norm_nonneg _))
  rw [hΩ] at h2
  rw [hφ] at h3
  linarith

/-- The covariance of two operators changes by at most `6 ‖B‖ ‖X‖ ‖Ω - φ‖` between unit vectors. -/
theorem norm_covariance_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω φ : 𝓗} (hΩ : ‖Ω‖ = 1) (hφ : ‖φ‖ = 1) (B X : 𝓗 →L[ℂ] 𝓗) :
    ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
      ‖⟪φ, (B * X) φ⟫_ℂ - ⟪φ, B φ⟫_ℂ * ⟪φ, X φ⟫_ℂ‖ + 6 * ‖B‖ * ‖X‖ * ‖Ω - φ‖ := by
  have hb {ξ : 𝓗} (hξ : ‖ξ‖ = 1) (O : 𝓗 →L[ℂ] 𝓗) : ‖⟪ξ, O ξ⟫_ℂ‖ ≤ ‖O‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h := O.le_opNorm ξ
    rw [hξ, mul_one] at h
    rwa [hξ, one_mul]
  have h1 := norm_inner_sub_inner_le hΩ hφ (B * X)
  have h2 := norm_inner_sub_inner_le hΩ hφ B
  have h3 := norm_inner_sub_inner_le hΩ hφ X
  have h4 : ⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ =
      (⟪φ, (B * X) φ⟫_ℂ - ⟪φ, B φ⟫_ℂ * ⟪φ, X φ⟫_ℂ) +
        ((⟪Ω, (B * X) Ω⟫_ℂ - ⟪φ, (B * X) φ⟫_ℂ) -
          ((⟪Ω, B Ω⟫_ℂ - ⟪φ, B φ⟫_ℂ) * ⟪Ω, X Ω⟫_ℂ +
            ⟪φ, B φ⟫_ℂ * (⟪Ω, X Ω⟫_ℂ - ⟪φ, X φ⟫_ℂ))) := by ring
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  have h5 : ‖(⟪Ω, B Ω⟫_ℂ - ⟪φ, B φ⟫_ℂ) * ⟪Ω, X Ω⟫_ℂ‖ ≤ 2 * ‖B‖ * ‖Ω - φ‖ * ‖X‖ := by
    rw [norm_mul]
    exact mul_le_mul h2 (hb hΩ X) (norm_nonneg _) (by positivity)
  have h6 : ‖⟪φ, B φ⟫_ℂ * (⟪Ω, X Ω⟫_ℂ - ⟪φ, X φ⟫_ℂ)‖ ≤ ‖B‖ * (2 * ‖X‖ * ‖Ω - φ‖) := by
    rw [norm_mul]
    exact mul_le_mul (hb hφ B) h3 (norm_nonneg _) (norm_nonneg _)
  have h7 : 2 * ‖B * X‖ * ‖Ω - φ‖ ≤ 2 * (‖B‖ * ‖X‖) * ‖Ω - φ‖ := by
    gcongr
    exact norm_mul_le B X
  have h8 := norm_add_le ((⟪Ω, B Ω⟫_ℂ - ⟪φ, B φ⟫_ℂ) * ⟪Ω, X Ω⟫_ℂ)
    (⟪φ, B φ⟫_ℂ * (⟪Ω, X Ω⟫_ℂ - ⟪φ, X φ⟫_ℂ))
  linarith

/-- **Exponential clustering without a cutoff.** For every `Δ > 0` and `v > 0` there are `C` and
`κ₀ > 0` such that: let `H = ∑_e u_e(x_e) + ∑_k T_k` on `ℓ²(𝔼 → κ)`, `𝔼` finite, with bounded
self-adjoint operators `T_k` on the sites in `S k` and with `v` at least the sum of `‖T_k‖` over the
terms that meet a given one, and let `Ω` be a normalized ground state with the gap `Δ`. Let `d`
change by at most one within the support of a term. For bounded operators `B` on sites with `d = 0`
and `X` on sites `Z` with `d ≥ r ≥ 1`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`.
The functions `u_e`, the numbers of sites and of states do not enter. -/
theorem exists_clustering {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K]
      {S : K → Finset 𝔼} {T : K → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {u : 𝔼 → κ → ℝ}
      {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, (∀ k, T k ∈ (configNet 𝔼 κ).region (S k)) →
      (∀ k, IsSelfAdjoint (T k)) → (∀ j, ∑ k ∈ near S j, ‖T k‖ ≤ v) →
      IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ k, T k) Ω E₀ Δ →
      ∀ {d : 𝔼 → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) →
      ∀ {Y Z : Finset 𝔼}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, B ∈ (configNet 𝔼 κ).region Y →
        X ∈ (configNet 𝔼 κ).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := exists_clustering_onsite (half_pos hΔ) hv0
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro 𝔼 κ K _ _ _ S T u Ω E₀ hT hTs hv hΩ d hd Y Z hY r hr hZ B X hB hX
  have hYZ : Disjoint Y Z := Finset.disjoint_left.2 fun x h1 h2 ↦ by
    have h3 := hZ x h2
    have h4 := hY x h1
    omega
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a box on which the ground state is close to `Ω`
  set τ : ℝ := ‖∑ k, T k‖
  have hτ : 0 ≤ τ := norm_nonneg _
  set a : ℝ := 6 * ‖B‖ * ‖X‖ * (2 * (1 + 2 * τ / Δ)) with ha
  have ha0 : 0 ≤ a := by positivity
  set η : ℝ := min (1 / 2) (min (Δ / (4 * τ + 1)) (ε / (a + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : 4 * τ * η ≤ Δ := by
    have h1 : η ≤ Δ / (4 * τ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hη3 : a * η ≤ ε := by
    have h1 : η ≤ ε / (a + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨s, hs⟩ := exists_norm_cut_compl_boxConfig_lt Ω hη0
  obtain ⟨E₁, Φ, -, hΦ1, hgap, hline, hdist⟩ := exists_isGapped_boxMatrix (e := boxConfig s)
    (isSelfAdjoint_sum _ fun k _ ↦ hTs k) le_rfl hΔ hΩ hs.le hη1 hη2
  rw [boxMatrix_eq_sum] at hgap hline
  have h1 := H (𝒳 := fun e ↦ s e) (S := S)
    (D := fun e ↦ diagonal fun x : Config (fun e ↦ s e) ↦ (u e (x e) : ℂ))
    (h := fun k ↦ compressMatrix (boxConfig s) (T k))
    (fun e ↦ diagonal_mem_supportedOperators fun x y h ↦ by
      rw [h e (Finset.mem_singleton_self e)])
    (fun e ↦ isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
    (fun k ↦ compressMatrix_boxConfig_mem (hT k) s)
    (fun k ↦ by
      rw [IsHermitian, conjTranspose_compressMatrix, ← ContinuousLinearMap.star_eq_adjoint,
        (hTs k).star_eq])
    (fun j ↦ (Finset.sum_le_sum fun k _ ↦ norm_compressMatrix_le _ _).trans (hv j)) hgap hline hΦ1
    hd hY hr hZ (compressMatrix_boxConfig_mem hB s) (compressMatrix_boxConfig_mem hX s)
  rw [← compressMatrix_boxConfig_mul hYZ hB hX, ← inner_boxIncl_apply, ← inner_boxIncl_apply,
    ← inner_boxIncl_apply] at h1
  have h2 := norm_covariance_sub_le hΩ.norm_eq_one
    (((boxIncl (boxConfig s)).norm_map Φ).trans hΦ1) B X
  refine h2.trans (add_le_add (h1.trans ?_) ?_)
  · have h3 := norm_compressMatrix_le (boxConfig s) B
    have h4 := norm_compressMatrix_le (boxConfig s) X
    gcongr
  · refine le_trans ?_ hη3
    refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans (le_of_eq ?_)
    rw [ha]
    ring

end FluxTail

end LGT
