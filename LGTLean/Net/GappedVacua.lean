/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Spectral.Filter.PositiveReplacement

/-!
# A gapped space of low states, and filtered operators on it

Let `W` be the span of finitely many orthonormal vectors `v_j`, invariant under a Hermitian matrix
`H`, with energies in `[E₀, E₀ + δ]` on `W` and at least `E₀ + Δ` on the orthogonal complement
(`LGT.IsGappedVacua`). This is what one expects for the vacua of a broken discrete symmetry in a
finite volume. The `v_j` need not be eigenvectors.

* `LGT.IsGappedVacua.eigenvector_cases`: an eigenvector of `H` in an eigenbasis lies in `W` or is
  orthogonal to it.
* `LGT.IsGappedVacua.filterIntegral_mem`: **the filtered operator
  `Ã = ∫ f(t) e^{itH} A e^{-itH} dt` maps `W` to `W`** if the filter vanishes at the frequencies
  larger than `s ≤ Δ - δ`.
* `LGT.IsGappedVacua.norm_filterIntegral_sub_le`: if the filter is within `κ` of one at the
  frequencies up to `δ`, then `Ã` is within `κ q² ‖A‖` of the compression of `A` to `W`, `q` the
  number of the `v_j`.

The filter is the one of QICLean, `SpectralFilter.filterIntegral`. The file mentions no gauge theory
and belongs in QICLean.
-/

open Matrix SpectralFilter ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n J : Type*} [Fintype n] [DecidableEq n]

/-- `‖M x‖ ≤ ‖M‖ ‖x‖`. -/
theorem norm_toEuclideanLin_le (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ :=
  l2_opNorm_mulVec M x

theorem inner_toEuclideanLin_comm {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℂ n) : ⟪x, toEuclideanLin M y⟫_ℂ = ⟪toEuclideanLin M x, y⟫_ℂ :=
  ((isSymmetric_toEuclideanLin_iff.2 hM) x y).symm

/-- **A gapped space of low states** of the Hermitian matrix `H`: the `v_j` are orthonormal, their
span is invariant under `H`, the energies on the span lie in `[E₀, E₀ + δ]`, and the energy of the
vectors orthogonal to the span is at least `E₀ + Δ`. -/
structure IsGappedVacua (H : Matrix n n ℂ) (v : J → EuclideanSpace ℂ n) (E₀ δ Δ : ℝ) : Prop where
  /-- The matrix is Hermitian. -/
  isHermitian : H.IsHermitian
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal ℂ v
  /-- The span is invariant. -/
  map_mem : ∀ j, toEuclideanLin H (v j) ∈ Submodule.span ℂ (Set.range v)
  /-- The energies on the span are at least `E₀`. -/
  le_energy : ∀ y ∈ Submodule.span ℂ (Set.range v),
    E₀ * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin H y⟫_ℂ).re
  /-- The energies on the span are at most `E₀ + δ`. -/
  energy_le : ∀ y ∈ Submodule.span ℂ (Set.range v),
    (⟪y, toEuclideanLin H y⟫_ℂ).re ≤ (E₀ + δ) * ‖y‖ ^ 2
  /-- The gap above the span. -/
  gap : ∀ y ∈ (Submodule.span ℂ (Set.range v))ᗮ,
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin H y⟫_ℂ).re

namespace IsGappedVacua

variable {H : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E₀ δ Δ : ℝ}

local notation "𝐖" => Submodule.span ℂ (Set.range v)

include H E₀ δ Δ in
theorem mem_of_mem (h : IsGappedVacua H v E₀ δ Δ) {y : EuclideanSpace ℂ n} (hy : y ∈ 𝐖) :
    toEuclideanLin H y ∈ 𝐖 := by
  have h1 : 𝐖 ≤ (𝐖).comap (toEuclideanLin H) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h.map_mem j
  exact h1 hy

theorem mem_orthogonal (h : IsGappedVacua H v E₀ δ Δ) {y : EuclideanSpace ℂ n} (hy : y ∈ (𝐖)ᗮ) :
    toEuclideanLin H y ∈ (𝐖)ᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  rw [inner_toEuclideanLin_comm h.isHermitian]
  exact hy _ (h.mem_of_mem hx)

/-- The energy is the sum of those of the parts in `W` and in its complement. -/
theorem inner_add (h : IsGappedVacua H v E₀ δ Δ) {w u : EuclideanSpace ℂ n} (hw : w ∈ 𝐖)
    (hu : u ∈ (𝐖)ᗮ) : ⟪w + u, toEuclideanLin H (w + u)⟫_ℂ =
      ⟪w, toEuclideanLin H w⟫_ℂ + ⟪u, toEuclideanLin H u⟫_ℂ := by
  have h1 := (Submodule.mem_orthogonal _ _).1 (h.mem_orthogonal hu) w hw
  have h2 := (Submodule.mem_orthogonal' _ _).1 hu _ (h.mem_of_mem hw)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]
  ring

/-- The energies are at least `E₀`. -/
theorem le_inner (h : IsGappedVacua H v E₀ δ Δ) (hΔ : 0 ≤ Δ) (y : EuclideanSpace ℂ n) :
    E₀ * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin H y⟫_ℂ).re := by
  obtain ⟨w, hw, u, hu, rfl⟩ := (𝐖).exists_add_mem_mem_orthogonal y
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) w u
    ((Submodule.mem_orthogonal _ _).1 hu w hw)
  rw [h.inner_add hw hu, Complex.add_re, sq, h1]
  have h2 := h.le_energy w hw
  have h3 := h.gap u hu
  nlinarith [sq_nonneg ‖u‖, mul_nonneg hΔ (sq_nonneg ‖u‖)]

/-- **An eigenvector lies in `W` or is orthogonal to it.** -/
theorem eigenvector_cases (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) (i : n) :
    (h.isHermitian.eigenvectorBasis i ∈ 𝐖 ∧ E₀ ≤ h.isHermitian.eigenvalues i ∧
      h.isHermitian.eigenvalues i ≤ E₀ + δ) ∨
    (h.isHermitian.eigenvectorBasis i ∈ (𝐖)ᗮ ∧ E₀ + Δ ≤ h.isHermitian.eigenvalues i) := by
  set b := h.isHermitian.eigenvectorBasis i with hb
  set l := h.isHermitian.eigenvalues i with hl
  have hbe : toEuclideanLin H b = (l : ℂ) • b := by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex h.isHermitian i
  obtain ⟨w, hw, u, hu, hwu⟩ := (𝐖).exists_add_mem_mem_orthogonal b
  -- both parts are eigenvectors
  have h1 : (toEuclideanLin H w - (l : ℂ) • w) + (toEuclideanLin H u - (l : ℂ) • u) = 0 := by
    have : toEuclideanLin H (w + u) = (l : ℂ) • (w + u) := by rw [← hwu]; exact hbe
    rw [map_add, smul_add] at this
    rw [sub_add_sub_comm, this, sub_self]
  have h2 : toEuclideanLin H w - (l : ℂ) • w ∈ 𝐖 :=
    (𝐖).sub_mem (h.mem_of_mem hw) ((𝐖).smul_mem _ hw)
  have h3 : toEuclideanLin H u - (l : ℂ) • u ∈ (𝐖)ᗮ :=
    (𝐖)ᗮ.sub_mem (h.mem_orthogonal hu) ((𝐖)ᗮ.smul_mem _ hu)
  have h4 : toEuclideanLin H w - (l : ℂ) • w = 0 := by
    have h5 : toEuclideanLin H w - (l : ℂ) • w ∈ (𝐖)ᗮ := by
      rw [eq_neg_of_add_eq_zero_left h1]
      exact (𝐖)ᗮ.neg_mem h3
    exact (Submodule.mem_bot ℂ).1 ((𝐖).inf_orthogonal_eq_bot ▸ ⟨h2, h5⟩)
  have h5 : toEuclideanLin H u - (l : ℂ) • u = 0 := by rwa [h4, zero_add] at h1
  have hform : ∀ y : EuclideanSpace ℂ n, toEuclideanLin H y - (l : ℂ) • y = 0 →
      (⟪y, toEuclideanLin H y⟫_ℂ).re = l * ‖y‖ ^ 2 := fun y hy ↦ by
    rw [sub_eq_zero.1 hy, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have h6 := h.energy_le w hw
  have h7 := h.gap u hu
  have h8 := h.le_energy w hw
  rw [hform w h4] at h6 h8
  rw [hform u h5] at h7
  have hb1 : b ≠ 0 := by
    intro h0
    have h9 : ‖b‖ = 1 := h.isHermitian.eigenvectorBasis.orthonormal.1 i
    rw [h0, norm_zero] at h9
    exact zero_ne_one h9
  by_cases hu0 : u = 0
  · left
    rw [hu0, add_zero] at hwu
    have h9 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 (hwu ▸ hb1)) 2
    exact ⟨hwu ▸ hw, le_of_mul_le_mul_right h8 h9, le_of_mul_le_mul_right h6 h9⟩
  · right
    have h9 : E₀ + Δ ≤ l := le_of_mul_le_mul_right h7 (pow_pos (norm_pos_iff.2 hu0) 2)
    have h10 : w = 0 := by
      by_contra hw0
      have := le_of_mul_le_mul_right h6 (pow_pos (norm_pos_iff.2 hw0) 2)
      linarith
    rw [h10, zero_add] at hwu
    exact ⟨hwu ▸ hu, h9⟩

/-- A vector of `W` has components along the eigenvectors in `W` only. -/
theorem inner_eigenvector_eq_zero (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) {i : n}
    (hi : h.isHermitian.eigenvectorBasis i ∉ 𝐖) {y : EuclideanSpace ℂ n} (hy : y ∈ 𝐖) :
    ⟪h.isHermitian.eigenvectorBasis i, y⟫_ℂ = 0 :=
  ((h.eigenvector_cases hδ i).resolve_left fun h1 ↦ hi h1.1).elim fun h1 _ ↦
    (Submodule.mem_orthogonal' _ _).1 h1 y hy

/-- A vector without components along the eigenvectors outside of `W` lies in `W`. -/
theorem mem_of_inner_eq_zero (h : IsGappedVacua H v E₀ δ Δ) {y : EuclideanSpace ℂ n}
    (hy : ∀ i, h.isHermitian.eigenvectorBasis i ∉ 𝐖 →
      ⟪h.isHermitian.eigenvectorBasis i, y⟫_ℂ = 0) : y ∈ 𝐖 := by
  rw [← h.isHermitian.eigenvectorBasis.sum_repr y]
  refine (𝐖).sum_mem fun i _ ↦ ?_
  rw [h.isHermitian.eigenvectorBasis.repr_apply_apply]
  by_cases hi : h.isHermitian.eigenvectorBasis i ∈ 𝐖
  · exact (𝐖).smul_mem _ hi
  · rw [hy i hi, zero_smul]
    exact (𝐖).zero_mem

/-- **At most `q` eigenvectors of a basis lie in the span of `q` vectors.** -/
theorem card_eigenvector_mem_le [Fintype J] (h : IsGappedVacua H v E₀ δ Δ)
    [DecidablePred fun i ↦ h.isHermitian.eigenvectorBasis i ∈ 𝐖] :
    (Finset.univ.filter fun i ↦ h.isHermitian.eigenvectorBasis i ∈ 𝐖).card ≤ Fintype.card J := by
  set s := Finset.univ.filter fun i ↦ h.isHermitian.eigenvectorBasis i ∈ 𝐖
  have h1 : LinearIndependent ℂ fun i : s ↦ (⟨h.isHermitian.eigenvectorBasis i,
      (Finset.mem_filter.1 i.property).2⟩ : 𝐖) := by
    refine LinearIndependent.of_comp (𝐖).subtype ?_
    exact h.isHermitian.eigenvectorBasis.orthonormal.linearIndependent.comp _
      Subtype.val_injective
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_coe] at h2
  exact h2.trans (finrank_range_le_card v)

/-! ### Filtered operators -/

open Classical in
/-- The matrix elements between vectors of `W` in the eigenbasis of `H`. -/
theorem inner_eq_sum (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) (M : Matrix n n ℂ)
    {x y : EuclideanSpace ℂ n} (hx : x ∈ 𝐖) (hy : y ∈ 𝐖) :
    let b := h.isHermitian.eigenvectorBasis
    ⟪x, toEuclideanLin M y⟫_ℂ = ∑ i with b i ∈ 𝐖, ∑ l with b l ∈ 𝐖,
      ⟪x, b i⟫_ℂ * ⟪b l, y⟫_ℂ * ⟪b i, toEuclideanLin M (b l)⟫_ℂ := by
  intro b
  have h1 : ∀ z ∈ 𝐖, z = ∑ l with b l ∈ 𝐖, ⟪b l, z⟫_ℂ • b l := fun z hz ↦ by
    conv_lhs => rw [← b.sum_repr z]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [b.repr_apply_apply]
    split_ifs with hl
    · rfl
    · rw [h.inner_eigenvector_eq_zero hδ hl hz, zero_smul]
  conv_lhs => rw [h1 x hx, h1 y hy]
  simp only [map_sum, sum_inner, inner_sum, map_smul, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The matrix elements of a filtered operator between eigenvectors. -/
theorem inner_filterIntegral (hH : H.IsHermitian) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    (A : Matrix n n ℂ) (i l : n) :
    ⟪hH.eigenvectorBasis i, toEuclideanLin (filterIntegral p s H A) (hH.eigenvectorBasis l)⟫_ℂ =
      (spectralCutoff p s (hH.eigenvalues i - hH.eigenvalues l) : ℂ) *
        ⟪hH.eigenvectorBasis i, toEuclideanLin A (hH.eigenvectorBasis l)⟫_ℂ := by
  have h1 := dotProduct_filterIntegral_mulVec hp hs hH A (mulVec_eigenvectorBasis_complex hH i)
    (mulVec_eigenvectorBasis_complex hH l)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm _ (star _)]
  exact h1

/-- **A filtered operator maps `W` to `W`**, if the filter vanishes at the frequencies between the
energies in `W` and those above the gap. -/
theorem filterIntegral_mem (h : IsGappedVacua H v E₀ δ Δ) {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs : 0 < s) (hsΔ : s ≤ Δ - δ) (A : Matrix n n ℂ) {y : EuclideanSpace ℂ n} (hy : y ∈ 𝐖) :
    toEuclideanLin (filterIntegral p s H A) y ∈ 𝐖 := by
  have hδ : δ < Δ := by linarith
  refine h.mem_of_inner_eq_zero fun i hi ↦ ?_
  set b := h.isHermitian.eigenvectorBasis with hb
  rw [← b.sum_repr y, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [b.repr_apply_apply, map_smul, inner_smul_right]
  by_cases hl : b l ∈ 𝐖
  · have h1 := (h.eigenvector_cases hδ i).resolve_left fun h1 ↦ hi h1.1
    have h2 := (h.eigenvector_cases hδ l).resolve_right fun h2 ↦ by
      have h3 : b l = 0 := (Submodule.mem_bot ℂ).1 ((𝐖).inf_orthogonal_eq_bot ▸ ⟨hl, h2.1⟩)
      have h4 : ‖b l‖ = 1 := b.orthonormal.1 l
      rw [h3, norm_zero] at h4
      exact zero_ne_one h4
    rw [hb, inner_filterIntegral h.isHermitian hp hs, spectralCutoff_eq_zero_of_le_abs,
      Complex.ofReal_zero, zero_mul, mul_zero]
    refine le_trans ?_ (le_abs_self _)
    linarith [h1.2, h2.2.2]
  · rw [h.inner_eigenvector_eq_zero hδ hl hy, zero_mul]

theorem filterIntegral_mem_orthogonal (h : IsGappedVacua H v E₀ δ Δ) {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs : 0 < s) (hsΔ : s ≤ Δ - δ) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {y : EuclideanSpace ℂ n} (hy : y ∈ (𝐖)ᗮ) :
    toEuclideanLin (filterIntegral p s H A) y ∈ (𝐖)ᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  rw [inner_toEuclideanLin_comm (isHermitian_filterIntegral p s h.isHermitian hA)]
  exact hy _ (h.filterIntegral_mem hp hs hsΔ A hx)

/-- **The filtered operator is near the compression to `W`**, if the filter is near one at the
frequencies in `W`. -/
theorem norm_inner_filterIntegral_sub_le [Fintype J] (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ)
    {p : ℕ} (hp : 1 ≤ p) {s κ : ℝ} (hs : 0 < s)
    (hκ : ∀ ω, |ω| ≤ δ → |spectralCutoff p s ω - 1| ≤ κ) (hκ0 : 0 ≤ κ) (A : Matrix n n ℂ)
    {x y : EuclideanSpace ℂ n} (hx : x ∈ 𝐖) (hy : y ∈ 𝐖) :
    ‖⟪x, toEuclideanLin (filterIntegral p s H A - A) y⟫_ℂ‖ ≤
      κ * Fintype.card J ^ 2 * ‖A‖ * ‖x‖ * ‖y‖ := by
  classical
  rw [h.inner_eq_sum hδ _ hx hy]
  set b := h.isHermitian.eigenvectorBasis with hb
  have hb1 : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ b i ∈ 𝐖), ∀ l ∈ Finset.univ.filter
      (fun l ↦ b l ∈ 𝐖), ‖⟪x, b i⟫_ℂ * ⟪b l, y⟫_ℂ *
        ⟪b i, toEuclideanLin (filterIntegral p s H A - A) (b l)⟫_ℂ‖ ≤ κ * ‖A‖ * ‖x‖ * ‖y‖ := by
    intro i hi l hl
    have hcase : ∀ i, b i ∈ 𝐖 → E₀ ≤ h.isHermitian.eigenvalues i ∧
        h.isHermitian.eigenvalues i ≤ E₀ + δ := fun i hi ↦
      ((h.eigenvector_cases hδ i).resolve_right fun h2 ↦ by
        have h3 : b i = 0 := (Submodule.mem_bot ℂ).1 ((𝐖).inf_orthogonal_eq_bot ▸ ⟨hi, h2.1⟩)
        have h4 := hb1 i
        rw [h3, norm_zero] at h4
        exact zero_ne_one h4).2
    have h1 := hcase i (Finset.mem_filter.1 hi).2
    have h2 := hcase l (Finset.mem_filter.1 hl).2
    have h3 : ⟪b i, toEuclideanLin (filterIntegral p s H A - A) (b l)⟫_ℂ =
        ((spectralCutoff p s (h.isHermitian.eigenvalues i - h.isHermitian.eigenvalues l) - 1 : ℝ) :
          ℂ) * ⟪b i, toEuclideanLin A (b l)⟫_ℂ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hb,
        inner_filterIntegral h.isHermitian hp hs]
      push_cast
      ring
    have h4 : ‖⟪b i, toEuclideanLin A (b l)⟫_ℂ‖ ≤ ‖A‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := norm_toEuclideanLin_le A (b l)
      rw [hb1, mul_one] at this
      rwa [hb1, one_mul]
    have h5 : ‖⟪x, b i⟫_ℂ‖ ≤ ‖x‖ := by
      simpa [hb1] using norm_inner_le_norm (𝕜 := ℂ) x (b i)
    have h6 : ‖⟪b l, y⟫_ℂ‖ ≤ ‖y‖ := by
      simpa [hb1] using norm_inner_le_norm (𝕜 := ℂ) (b l) y
    have h7 := hκ (h.isHermitian.eigenvalues i - h.isHermitian.eigenvalues l)
      (abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    rw [h3, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖x‖ * ‖y‖ * (κ * ‖A‖) := by gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l hl ↦ hterm i hi l hl)).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h8 : ((Finset.univ.filter fun i ↦ b i ∈ 𝐖).card : ℝ) ≤ Fintype.card J := by
    exact_mod_cast h.card_eigenvector_mem_le
  calc _ ≤ (Fintype.card J : ℝ) * (Fintype.card J * (κ * ‖A‖ * ‖x‖ * ‖y‖)) := by gcongr
    _ = _ := by ring

end IsGappedVacua

/-! ### A ground state from a trial vector -/

/-- **A gap from a trial vector.** If the energy of the unit vector `v` is at most `e` and that of
the vectors orthogonal to `v` is at least `e + g`, `g > 0`, then `M` has a unique ground state `χ`
with a gap `g`, the least energy `E'` is at most `e`, and
`g (1 - |⟨χ, v⟩|²) ≤ ⟨v, M v⟩ - E'`. -/
theorem exists_groundState_of_trial {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {e g : ℝ} (hg : 0 < g)
    (h1 : (⟪v, toEuclideanLin M v⟫_ℂ).re ≤ e)
    (h2 : ∀ y, ⟪v, y⟫_ℂ = 0 → (e + g) * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin M y⟫_ℂ).re) :
    ∃ (χ : EuclideanSpace ℂ n) (E' : ℝ), ‖χ‖ = 1 ∧ toEuclideanLin M χ = (E' : ℂ) • χ ∧ E' ≤ e ∧
      IsGapped M E' g ∧ groundSpace M E' = Submodule.span ℂ {χ} ∧
      g * (1 - ‖⟪χ, v⟫_ℂ‖ ^ 2) ≤ (⟪v, toEuclideanLin M v⟫_ℂ).re - E' := by
  set b := hM.eigenvectorBasis with hb
  set l := hM.eigenvalues with hl
  have hbe : ∀ i, toEuclideanLin M (b i) = (l i : ℂ) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex hM i
  have hform : ∀ x, (⟪x, toEuclideanLin M x⟫_ℂ).re = ∑ i, l i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun x ↦ by
    have h3 : ⟪x, toEuclideanLin M x⟫_ℂ = ∑ i, ⟪x, b i⟫_ℂ * ⟪b i, toEuclideanLin M x⟫_ℂ :=
      (b.sum_inner_mul_inner _ _).symm
    rw [h3, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_toEuclideanLin_comm hM, hbe, inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm x (b i), mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
    norm_cast
  have hnorm : ∀ x : EuclideanSpace ℂ n, ‖x‖ ^ 2 = ∑ i, ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun x ↦
    (b.sum_sq_norm_inner_right x).symm
  have hne : Nonempty n := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min l
  have hmin : l i₀ ≤ e := by
    refine le_trans ?_ h1
    have h3 := hnorm v
    rw [hv, one_pow] at h3
    rw [hform, ← mul_one (l i₀), h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
  -- the other eigenvalues
  have hother : ∀ i ≠ i₀, e + g ≤ l i := fun i hi ↦ by
    by_contra! hlt
    have horth : ⟪b i, b i₀⟫_ℂ = 0 := b.orthonormal.2 hi
    have horth' : ⟪b i₀, b i⟫_ℂ = 0 := b.orthonormal.2 hi.symm
    have hone : ∀ i, ⟪b i, b i⟫_ℂ = 1 := fun i ↦ by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    have key : ∀ α β : ℂ, ⟪v, α • b i + β • b i₀⟫_ℂ = 0 → α = 0 ∧ β = 0 := fun α β h0 ↦ by
      have h3 := h2 _ h0
      have h4 : ⟪b i, α • b i + β • b i₀⟫_ℂ = α := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, hone, horth]
        ring
      have h5 : ⟪b i₀, α • b i + β • b i₀⟫_ℂ = β := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, hone, horth']
        ring
      have h6 : ∀ k, k ≠ i ∧ k ≠ i₀ → ⟪b k, α • b i + β • b i₀⟫_ℂ = 0 := fun k hk ↦ by
        have h7 : ⟪b k, b i⟫_ℂ = 0 := b.orthonormal.2 hk.1
        have h8 : ⟪b k, b i₀⟫_ℂ = 0 := b.orthonormal.2 hk.2
        rw [inner_add_right, inner_smul_right, inner_smul_right, h7, h8]
        ring
      rw [hform, hnorm, Fintype.sum_eq_add i i₀ hi fun k hk ↦ by rw [h6 k hk]; simp,
        Fintype.sum_eq_add i i₀ hi fun k hk ↦ by rw [h6 k hk]; simp, h4, h5] at h3
      have h9 := hi₀ i
      have h10 : (e + g - l i) * ‖α‖ ^ 2 + (e + g - l i₀) * ‖β‖ ^ 2 ≤ 0 := by linarith
      have h11 : 0 ≤ (e + g - l i) * ‖α‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h12 : 0 ≤ (e + g - l i₀) * ‖β‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h13 : ‖α‖ ^ 2 = 0 := (mul_eq_zero.1 (by linarith :
        (e + g - l i) * ‖α‖ ^ 2 = 0)).resolve_left (by linarith)
      have h14 : ‖β‖ ^ 2 = 0 := (mul_eq_zero.1 (by linarith :
        (e + g - l i₀) * ‖β‖ ^ 2 = 0)).resolve_left (by linarith)
      exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h13),
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h14)⟩
    have h3 := key ⟪v, b i₀⟫_ℂ (-⟪v, b i⟫_ℂ) (by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      ring)
    have h4 := key 1 0 (by
      rw [one_smul, zero_smul, add_zero]
      exact neg_eq_zero.1 h3.2)
    exact one_ne_zero h4.1
  have hgs : groundSpace M (l i₀) = Submodule.span ℂ {b i₀} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [mem_groundSpace_iff] at hx
      have h3 : ∀ i ≠ i₀, ⟪b i, x⟫_ℂ = 0 := fun i hi ↦ by
        have h4 : ⟪b i, toEuclideanLin M x⟫_ℂ = (l i : ℂ) * ⟪b i, x⟫_ℂ := by
          rw [inner_toEuclideanLin_comm hM, hbe, inner_smul_left, Complex.conj_ofReal]
        rw [hx, inner_smul_right] at h4
        have h5 : ((l i₀ : ℂ) - l i) * ⟪b i, x⟫_ℂ = 0 := by linear_combination h4
        refine (mul_eq_zero.1 h5).resolve_left fun h6 ↦ ?_
        have h7 : l i₀ = l i := by exact_mod_cast sub_eq_zero.1 h6
        linarith [hother i hi]
      rw [← b.sum_repr x, Fintype.sum_eq_single i₀ fun i hi ↦ by
        rw [b.repr_apply_apply, h3 i hi, zero_smul]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, mem_groundSpace_iff]
      exact hbe i₀
  have hgap : IsGapped M (l i₀) g := by
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · rw [hgs, Ne, Submodule.span_singleton_eq_bot]
      exact b.orthonormal.ne_zero i₀
    · obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hx
      obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫_ℂ ≠ 0 := by
        by_contra! h0
        refine hx0 ?_
        rw [← b.sum_repr x]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [b.repr_apply_apply, h0 i, zero_smul]
      have h4 : ⟪b i, toEuclideanLin M x⟫_ℂ = (l i : ℂ) * ⟪b i, x⟫_ℂ := by
        rw [inner_toEuclideanLin_comm hM, hbe, inner_smul_left, Complex.conj_ofReal]
      rw [hx, inner_smul_right] at h4
      have h5 : μ = l i := mul_right_cancel₀ hi h4
      rw [h5]
      by_cases hii : i = i₀
      · left
        rw [hii]
      · right
        exact Complex.real_le_real.2 (by linarith [hother i hii])
  refine ⟨b i₀, l i₀, b.orthonormal.1 i₀, hbe i₀, hmin, hgap, hgs, ?_⟩
  have h3 := hnorm v
  rw [hv, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h3
  rw [hform, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h4 : (l i₀ + g) * ∑ i ∈ Finset.univ.erase i₀, ‖⟪b i, v⟫_ℂ‖ ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, l i * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [hother i (Finset.ne_of_mem_erase hi)]
  have h5 : ∑ i ∈ Finset.univ.erase i₀, ‖⟪b i, v⟫_ℂ‖ ^ 2 = 1 - ‖⟪b i₀, v⟫_ℂ‖ ^ 2 := by linarith
  rw [h5] at h4
  linarith

end LGT

end
