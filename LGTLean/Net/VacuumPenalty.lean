/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.GappedVacua
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# A penalty that selects one of several vacua

Let `W` be a gapped space of low states of `H` with the orthonormal basis `v_j`
(`LGT.IsGappedVacua`), and `A` a Hermitian matrix, `‖A‖ ≤ 1`, that is diagonal between the `v_j`,
with values `m_j` at mutual distance at least `ε`. For example `A` is an order parameter and the
`v_j` are the vacua.

`LGT.IsGappedVacua.exists_groundState_penalty`: if `X` is near the filtered operator
`Ã = ∫ f(t) e^{itH} A e^{-itH} dt`, then **`H + (4 Δ/ε²) (X - m_j)²` has a unique ground state,
with a gap `Δ/2`, near `v_j`**. The point is that `Ã` maps `W` and its orthogonal complement to
themselves, so that `(Ã - m_j)²` is near `(m_i - m_j)²` on `v_i`. This is false for `(A - m_j)²`,
since the compression of `A²` is not the square of that of `A`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix SpectralFilter ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]

namespace IsGappedVacua

variable {H A : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E₀ δ Δ : ℝ} {m : J → ℝ}

local notation "𝐖" => Submodule.span ℂ (Set.range v)

omit [DecidableEq n] [DecidableEq J] in
theorem eq_sum_inner (hv : Orthonormal ℂ v) {y : EuclideanSpace ℂ n} (hy : y ∈ 𝐖) :
    y = ∑ i, ⟪v i, y⟫_ℂ • v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hv.inner_right_fintype]

omit [DecidableEq J] in
theorem norm_sq_sum_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {v : J → F}
    (hv : Orthonormal ℂ v) (c : J → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖∑ i, c i • v i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Eq.trans (by simp) (h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [Complex.conj_mul']
  exact_mod_cast h2

/-- **The filtered operator is nearly diagonal** between the vectors `v_i`. -/
theorem norm_filterIntegral_sub_diagonal_le (h : IsGappedVacua H v E₀ δ Δ) {p : ℕ} (hp : 1 ≤ p)
    {s κ : ℝ} (hs : 0 < s) (hsΔ : s ≤ Δ - δ)
    (hκ : ∀ ω, |ω| ≤ δ → |spectralCutoff p s ω - 1| ≤ κ) (hκ0 : 0 ≤ κ) (hA1 : ‖A‖ ≤ 1)
    (hdiag : ∀ i j, ⟪v i, toEuclideanLin A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0)
    {y : EuclideanSpace ℂ n} (hy : y ∈ 𝐖) :
    ‖toEuclideanLin (filterIntegral p s H A) y - ∑ i, ((m i : ℂ) * ⟪v i, y⟫_ℂ) • v i‖ ≤
      κ * Fintype.card J ^ 2 * ‖y‖ := by
  set y' := ∑ i, ((m i : ℂ) * ⟪v i, y⟫_ℂ) • v i with hy'
  set z := toEuclideanLin (filterIntegral p s H A) y - y' with hz
  have hvW : ∀ i, v i ∈ 𝐖 := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hy'W : y' ∈ 𝐖 := (𝐖).sum_mem fun i _ ↦ (𝐖).smul_mem _ (hvW i)
  have hzW : z ∈ 𝐖 := (𝐖).sub_mem (h.filterIntegral_mem hp hs hsΔ A hy) hy'W
  -- the compression of `A` is diagonal
  have h1 : ⟪z, toEuclideanLin A y - y'⟫_ℂ = 0 := by
    have h2 : ∀ i, ⟪v i, toEuclideanLin A y - y'⟫_ℂ = 0 := fun i ↦ by
      rw [inner_sub_right, hy', h.orthonormal.inner_right_fintype]
      conv_lhs => rw [eq_sum_inner h.orthonormal hy]
      rw [map_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, inner_smul_right, hdiag, ite_eq_left rfl,
          h.orthonormal.inner_right_fintype]
        ring
      · intro l _ hl
        rw [map_smul, inner_smul_right, hdiag, ite_eq_right hl.symm, mul_zero]
      · exact fun h0 ↦ absurd (Finset.mem_univ i) h0
    rw [eq_sum_inner h.orthonormal hzW, sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, h2, mul_zero]
  have h2 : ⟪z, z⟫_ℂ = ⟪z, toEuclideanLin (filterIntegral p s H A - A) y⟫_ℂ := by
    have h3 : z = toEuclideanLin (filterIntegral p s H A - A) y + (toEuclideanLin A y - y') := by
      rw [map_sub, LinearMap.sub_apply, hz]
      abel
    conv_lhs => rw [h3, inner_add_right, ← h3, h1, add_zero]
  have h3 := h.norm_inner_filterIntegral_sub_le (by linarith) hp hs hκ hκ0 A hzW hy
  rw [← h2, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖z‖ ^ 2 ≤ κ * Fintype.card J ^ 2 * ‖A‖ * ‖z‖ * ‖y‖ := by
    simpa using h3
  have h5 : κ * Fintype.card J ^ 2 * ‖A‖ * ‖z‖ * ‖y‖ ≤ κ * Fintype.card J ^ 2 * ‖z‖ * ‖y‖ := by
    have h6 : κ * Fintype.card J ^ 2 * ‖A‖ ≤ κ * Fintype.card J ^ 2 :=
      mul_le_of_le_one_right (by positivity) hA1
    gcongr
  rcases (norm_nonneg z).eq_or_lt with h6 | h6
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_left ?_ h6
    nlinarith

/-- **A penalty that selects the vacuum `v_j`.** Let `A`, `‖A‖ ≤ 1`, be diagonal between the `v_i`
with values `m_i` at mutual distance at least `ε`, let `X` be Hermitian within `η` of the filtered
operator, let the filter be within `κ` of one at the frequencies up to `δ`, and let
`κ q² + η ≤ θ ε / 2` and `δ ≤ θ Δ` with `θ ≤ 1/6`. Then `H + (4 Δ / ε²) (X - m_j)²` has a unique
ground state `χ` with a gap `Δ / 2`, its energy lies in `[E₀, E₀ + 2 θ Δ]`, and
`1 - |⟨χ, v_j⟩|² ≤ 4 θ`. -/
theorem exists_groundState_penalty (h : IsGappedVacua H v E₀ δ Δ) (hΔ : 0 < Δ) {p : ℕ}
    (hp : 1 ≤ p) {s κ : ℝ} (hs : 0 < s) (hsΔ : s ≤ Δ - δ)
    (hκ : ∀ ω, |ω| ≤ δ → |spectralCutoff p s ω - 1| ≤ κ) (hκ0 : 0 ≤ κ) (hA : A.IsHermitian)
    (hA1 : ‖A‖ ≤ 1)
    (hdiag : ∀ i j, ⟪v i, toEuclideanLin A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ i j, i ≠ j → ε ≤ |m i - m j|) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) {η : ℝ} (hη : ‖filterIntegral p s H A - X‖ ≤ η) {θ : ℝ} (hθ : θ ≤ 1 / 6)
    (hθ1 : κ * Fintype.card J ^ 2 + η ≤ θ * ε / 2) (hθ2 : δ ≤ θ * Δ) (j : J) :
    ∃ (χ : EuclideanSpace ℂ n) (E' : ℝ), ‖χ‖ = 1 ∧
      let M := H + ((4 * Δ / ε ^ 2 : ℝ) : ℂ) • ((X - (m j : ℂ) • 1) * (X - (m j : ℂ) • 1))
      M.IsHermitian ∧ toEuclideanLin M χ = (E' : ℂ) • χ ∧ E₀ ≤ E' ∧ E' ≤ E₀ + 2 * θ * Δ ∧
      IsGapped M E' (Δ / 2) ∧ groundSpace M E' = Submodule.span ℂ {χ} ∧
      1 - ‖⟪χ, v j⟫_ℂ‖ ^ 2 ≤ 4 * θ := by
  set F := filterIntegral p s H A with hF
  set ρ := κ * Fintype.card J ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hθ0 : 0 ≤ θ := by
    by_contra! h0
    nlinarith [mul_neg_of_neg_of_pos h0 hε]
  set lam : ℝ := 4 * Δ / ε ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set Y := X - (m j : ℂ) • (1 : Matrix n n ℂ) with hY
  have hYh : Y.IsHermitian := by
    refine hX.sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  set M := H + (lam : ℂ) • (Y * Y) with hM
  have hYY : (Y * Y).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hYh.eq]
  have hMh : M.IsHermitian := by
    refine h.isHermitian.add ?_
    rw [IsHermitian, conjTranspose_smul, hYY.eq, Complex.star_def, Complex.conj_ofReal]
  -- the form of `M`
  have hform : ∀ y, (⟪y, toEuclideanLin M y⟫_ℂ).re =
      (⟪y, toEuclideanLin H y⟫_ℂ).re + lam * ‖toEuclideanLin Y y‖ ^ 2 := fun y ↦ by
    have h1 : toEuclideanLin (Y * Y) y = toEuclideanLin Y (toEuclideanLin Y y) := by
      apply WithLp.ofLp_injective 2
      simp only [toLpLin_apply, mulVec_mulVec]
    rw [hM, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, h1, inner_toEuclideanLin_comm hYh, inner_self_eq_norm_sq_to_K,
      Complex.add_re, Complex.re_ofReal_mul]
    norm_cast
  -- `Y` against the filtered operator
  have hYF : ∀ y, ‖toEuclideanLin Y y - (toEuclideanLin F y - (m j : ℂ) • y)‖ ≤ η * ‖y‖ := by
    intro y
    have h1 : toEuclideanLin Y y - (toEuclideanLin F y - (m j : ℂ) • y) =
        -toEuclideanLin (F - X) y := by
      have h2 : toEuclideanLin (1 : Matrix n n ℂ) y = y := by
        apply WithLp.ofLp_injective 2
        simp
      rw [hY, map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, h2]
      abel
    rw [h1, norm_neg]
    exact (Matrix.norm_toEuclideanLin_apply_le _ _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  have hdiagF : ∀ y ∈ 𝐖, ‖toEuclideanLin F y - ∑ i, ((m i : ℂ) * ⟪v i, y⟫_ℂ) • v i‖ ≤ ρ * ‖y‖ :=
    fun y hy ↦ h.norm_filterIntegral_sub_diagonal_le hp hs hsΔ hκ hκ0 hA1 hdiag hy
  have hvW : ∀ i, v i ∈ 𝐖 := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hv1 : ∀ i, ‖v i‖ = 1 := h.orthonormal.1
  -- the energy of `v_j`
  have hsmall : lam * (ρ + η) ^ 2 ≤ θ * Δ := by
    have h1 : (ρ + η) ^ 2 ≤ (θ * ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hθ1 2
    calc lam * (ρ + η) ^ 2 ≤ lam * (θ * ε / 2) ^ 2 := mul_le_mul_of_nonneg_left h1 hlam0.le
      _ = θ * (θ * Δ) := by rw [hlam]; field_simp; ring
      _ ≤ 1 * (θ * Δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = θ * Δ := one_mul _
  have hvj : (⟪v j, toEuclideanLin M (v j)⟫_ℂ).re ≤ E₀ + 2 * θ * Δ := by
    have h1 : ‖toEuclideanLin Y (v j)‖ ≤ ρ + η := by
      have h2 : ∑ i, ((m i : ℂ) * ⟪v i, v j⟫_ℂ) • v i = (m j : ℂ) • v j := by
        rw [Finset.sum_eq_single j]
        · rw [inner_self_eq_norm_sq_to_K, hv1]
          simp
        · intro i _ hi
          rw [h.orthonormal.2 hi, mul_zero, zero_smul]
        · exact fun h0 ↦ absurd (Finset.mem_univ j) h0
      have h3 := hdiagF (v j) (hvW j)
      have h4 := hYF (v j)
      rw [h2, hv1, mul_one] at h3
      rw [hv1, mul_one] at h4
      have h5 := norm_add_le (toEuclideanLin Y (v j) - (toEuclideanLin F (v j) - (m j : ℂ) • v j))
        (toEuclideanLin F (v j) - (m j : ℂ) • v j)
      rw [sub_add_cancel] at h5
      linarith
    rw [hform]
    have h2 := h.energy_le (v j) (hvW j)
    rw [hv1, one_pow, mul_one] at h2
    have h3 : lam * ‖toEuclideanLin Y (v j)‖ ^ 2 ≤ lam * (ρ + η) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hlam0.le
    linarith
  -- the energy of the vectors orthogonal to `v_j`
  have horth : ∀ y, ⟪v j, y⟫_ℂ = 0 →
      (E₀ + 2 * θ * Δ + Δ / 2) * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin M y⟫_ℂ).re := by
    intro y hy0
    obtain ⟨w, hw, u, hu, rfl⟩ := (𝐖).exists_add_mem_mem_orthogonal y
    have hvu : ⟪v j, u⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hu _ (hvW j)
    have hvw : ⟪v j, w⟫_ℂ = 0 := by rwa [inner_add_right, hvu, add_zero] at hy0
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) w u
      ((Submodule.mem_orthogonal _ _).1 hu w hw)
    -- the filtered operator on `w`
    have h1 : (ε - ρ) * ‖w‖ ≤ ‖toEuclideanLin F w - (m j : ℂ) • w‖ := by
      have h2 := hdiagF w hw
      have h3 : ε * ‖w‖ ≤ ‖∑ i, ((m i : ℂ) * ⟪v i, w⟫_ℂ) • v i - (m j : ℂ) • w‖ := by
        have h4 : ∑ i, ((m i : ℂ) * ⟪v i, w⟫_ℂ) • v i - (m j : ℂ) • w =
            ∑ i, (((m i - m j : ℝ) : ℂ) * ⟪v i, w⟫_ℂ) • v i := by
          conv_lhs => rw [eq_sum_inner h.orthonormal hw]
          simp only [h.orthonormal.inner_right_fintype, Finset.smul_sum, smul_smul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul]
          push_cast
          ring_nf
        have h5 : (ε * ‖w‖) ^ 2 ≤ ‖∑ i, (((m i - m j : ℝ) : ℂ) * ⟪v i, w⟫_ℂ) • v i‖ ^ 2 := by
          rw [norm_sq_sum_smul h.orthonormal, mul_pow]
          conv_lhs => rw [eq_sum_inner h.orthonormal hw]
          rw [norm_sq_sum_smul h.orthonormal, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          by_cases hij : i = j
          · rw [hij, hvw]
            simp
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (hsep i j hij) 2)
              (sq_nonneg _)
        rw [h4]
        exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h5
      have h6 := norm_sub_norm_le (∑ i, ((m i : ℂ) * ⟪v i, w⟫_ℂ) • v i - (m j : ℂ) • w)
        (toEuclideanLin F w - (m j : ℂ) • w)
      have h7 : (∑ i, ((m i : ℂ) * ⟪v i, w⟫_ℂ) • v i - (m j : ℂ) • w) -
          (toEuclideanLin F w - (m j : ℂ) • w) =
          -(toEuclideanLin F w - ∑ i, ((m i : ℂ) * ⟪v i, w⟫_ℂ) • v i) := by abel
      rw [h7, norm_neg] at h6
      linarith
    -- the filtered operator does not mix the two parts
    have h2 : ‖toEuclideanLin F w - (m j : ℂ) • w‖ ≤
        ‖toEuclideanLin F (w + u) - (m j : ℂ) • (w + u)‖ := by
      have h3 : toEuclideanLin F w - (m j : ℂ) • w ∈ 𝐖 :=
        (𝐖).sub_mem (h.filterIntegral_mem hp hs hsΔ A hw) ((𝐖).smul_mem _ hw)
      have h4 : toEuclideanLin F u - (m j : ℂ) • u ∈ (𝐖)ᗮ :=
        (𝐖)ᗮ.sub_mem (h.filterIntegral_mem_orthogonal hp hs hsΔ hA hu) ((𝐖)ᗮ.smul_mem _ hu)
      have h5 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
        ((Submodule.mem_orthogonal _ _).1 h4 _ h3)
      have h6 : toEuclideanLin F (w + u) - (m j : ℂ) • (w + u) =
          (toEuclideanLin F w - (m j : ℂ) • w) + (toEuclideanLin F u - (m j : ℂ) • u) := by
        rw [map_add, smul_add]
        abel
      rw [h6]
      nlinarith [norm_nonneg (toEuclideanLin F w - (m j : ℂ) • w), norm_nonneg
        ((toEuclideanLin F w - (m j : ℂ) • w) + (toEuclideanLin F u - (m j : ℂ) • u)),
        mul_self_nonneg ‖toEuclideanLin F u - (m j : ℂ) • u‖]
    have h3 : ‖toEuclideanLin F (w + u) - (m j : ℂ) • (w + u)‖ ≤
        ‖toEuclideanLin Y (w + u)‖ + η * ‖w + u‖ := by
      have h4 := hYF (w + u)
      rw [norm_sub_rev] at h4
      have h5 := norm_add_le (toEuclideanLin F (w + u) - (m j : ℂ) • (w + u) -
        toEuclideanLin Y (w + u)) (toEuclideanLin Y (w + u))
      rw [sub_add_cancel] at h5
      linarith
    -- the penalty on `w`
    have hρε : ρ + η ≤ ε / 12 := hθ1.trans (by nlinarith)
    have h4 : (11 / 12 * ε) * ‖w‖ ≤ ‖toEuclideanLin Y (w + u)‖ + η * ‖w + u‖ := by
      refine le_trans ?_ (h1.trans (h2.trans h3))
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith
    have h5 : ε ^ 2 / 4 * ‖w‖ ^ 2 ≤ ‖toEuclideanLin Y (w + u)‖ ^ 2 + η ^ 2 * ‖w + u‖ ^ 2 := by
      have h6 : ((11 / 12 * ε) * ‖w‖) ^ 2 ≤ (‖toEuclideanLin Y (w + u)‖ + η * ‖w + u‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
      nlinarith [sq_nonneg (‖toEuclideanLin Y (w + u)‖ - η * ‖w + u‖), sq_nonneg (ε * ‖w‖)]
    have h6 : Δ * ‖w‖ ^ 2 ≤ lam * ‖toEuclideanLin Y (w + u)‖ ^ 2 + θ * Δ * ‖w + u‖ ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left h5 hlam0.le
      have h8 : lam * (ε ^ 2 / 4 * ‖w‖ ^ 2) = Δ * ‖w‖ ^ 2 := by rw [hlam]; field_simp
      have h9 : lam * η ^ 2 ≤ θ * Δ := le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hη0 (by linarith) 2) hlam0.le) hsmall
      have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖w + u‖)
      rw [h8] at h7
      linarith
    rw [hform, h.inner_add hw hu, Complex.add_re]
    have h7 := h.le_energy w hw
    have h8 := h.gap u hu
    have h9 : ‖w + u‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 := by rw [sq, hnorm]; ring
    have h10 : 0 ≤ (1 / 6 - θ) * (Δ * ‖w + u‖ ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h11 : E₀ * ‖w + u‖ ^ 2 = E₀ * ‖w‖ ^ 2 + E₀ * ‖u‖ ^ 2 := by rw [h9]; ring
    have h12 : Δ * ‖w + u‖ ^ 2 = Δ * ‖w‖ ^ 2 + Δ * ‖u‖ ^ 2 := by rw [h9]; ring
    linarith
  obtain ⟨χ, E', hχ, hχE, hE', hgap, hgs, hov⟩ :=
    exists_groundState_of_trial hMh (hv1 j) (half_pos hΔ) hvj horth
  have hE₀ : E₀ ≤ E' := by
    have h1 := h.le_inner hΔ.le χ
    have h2 := hform χ
    rw [hχE, inner_smul_right, inner_self_eq_norm_sq_to_K, hχ] at h2
    rw [hχ] at h1
    have h3 : 0 ≤ lam * ‖toEuclideanLin Y χ‖ ^ 2 := by positivity
    have h4 : ((E' : ℂ) * ((1 : ℝ) : ℂ) ^ 2).re = E' := by simp
    have h5 : E' = (⟪χ, toEuclideanLin H χ⟫_ℂ).re + lam * ‖toEuclideanLin Y χ‖ ^ 2 := by
      rw [← h2]
      exact h4.symm
    linarith
  refine ⟨χ, E', hχ, hMh, hχE, hE₀, hE', hgap, hgs, ?_⟩
  have h1 : Δ / 2 * (1 - ‖⟪χ, v j⟫_ℂ‖ ^ 2) ≤ Δ / 2 * (4 * θ) := by linarith
  exact le_of_mul_le_mul_left h1 (half_pos hΔ)

end IsGappedVacua

end LGT

end
