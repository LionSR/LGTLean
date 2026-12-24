/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.SquareSummable

/-!
# Ground vectors of operators on a space with a basis, and their approximation

Let `M` be a complex vector space with a basis `b`, embedded in the Hilbert space `ℓ²` of the
coefficients by `J = toL2 b`, and let `H` be an operator on `M`. A unit vector `Ω` of the Hilbert
space is a ground vector of `H` with energy `E₀` (`ManyBody.IsGroundVector`) if
`Re ⟨x, H x⟩ ≥ E₀ ‖x‖²` on `M` and `(Ω, E₀ Ω)` is a limit of pairs `(J x, J H x)`, that is, `Ω` is
an eigenvector of the closure of `H` with the lowest eigenvalue.

Let `χ_i` be unit vectors, for example the ground vectors of truncations of `H`, let `E_i ≥ E₀` and
`δ > 0`, and let for every `x` in `M`

  `Re ⟨x, H x⟩ ≥ E_i ‖x‖² + δ (‖x‖² - |⟨χ_i, x⟩|²)`   for almost all `i`.

Then `|⟨χ_i, Ω⟩| → 1` and `⟨χ_i, O χ_i⟩ → ⟨Ω, O Ω⟩` for every bounded operator `O`
(`ManyBody.IsGroundVector.tendsto_norm_inner`, `ManyBody.IsGroundVector.tendsto_inner_apply`).
A gap `δ` of the truncated operators that does not depend on the truncation is enough; a gap of `H`
is not assumed. In particular the ground vector is unique up to a phase in this situation. For the
ground vectors of the matrices of `H` on finite sets of basis vectors that exhaust the basis this is
`ManyBody.IsGroundVector.tendsto_dotProduct_compressMatrix`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace Matrix lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **A ground vector** `Ω` of the operator `H` with energy `E₀`: a unit vector such that
`(Ω, E₀ Ω)` lies in the closure of the graph of `H`, where `E₀` is a lower bound of the quadratic
form of `H`. -/
structure IsGroundVector (b : Module.Basis κ ℂ M) (H : Module.End ℂ M) (E₀ : ℝ) (Ω : ℓ²(κ, ℂ)) :
    Prop where
  /-- `Ω` is a unit vector. -/
  norm_eq_one : ‖Ω‖ = 1
  /-- `Ω` is an eigenvector of the closure of `H`. -/
  mem_closure : (Ω, (E₀ : ℂ) • Ω) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x)))
  /-- The energy is a lower bound of the quadratic form. -/
  le : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re

/-- The distance of a unit vector from its projection onto a unit vector. -/
theorem norm_sub_inner_smul_sq {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω χ : 𝓗} (hΩ : ‖Ω‖ = 1) (hχ : ‖χ‖ = 1) :
    ‖χ - ⟪Ω, χ⟫_ℂ • Ω‖ ^ 2 = 1 - ‖⟪Ω, χ⟫_ℂ‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, hχ, mul_one, ← inner_conj_symm χ Ω,
    Complex.mul_conj', ← Complex.ofReal_pow]
  change 1 ^ 2 - 2 * (((‖⟪Ω, χ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re + _ = _
  rw [Complex.ofReal_re]
  ring

/-- Expectation values converge if the overlap with a vector converges to one. -/
theorem tendsto_inner_apply_of_tendsto_norm_inner {𝓗 ι : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {l : Filter ι} {Ω : 𝓗} {χ : ι → 𝓗} (hΩ : ‖Ω‖ = 1)
    (hχ : ∀ i, ‖χ i‖ = 1) (h : Tendsto (fun i ↦ ‖⟪Ω, χ i⟫_ℂ‖ ^ 2) l (𝓝 1)) (O : 𝓗 →L[ℂ] 𝓗) :
    Tendsto (fun i ↦ ⟪χ i, O (χ i)⟫_ℂ) l (𝓝 ⟪Ω, O Ω⟫_ℂ) := by
  have h1 : Tendsto (fun i ↦ ‖χ i - ⟪Ω, χ i⟫_ℂ • Ω‖) l (𝓝 0) := by
    have h2 : Tendsto (fun i ↦ √(1 - ‖⟪Ω, χ i⟫_ℂ‖ ^ 2)) l (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp (h.const_sub 1)
    refine h2.congr fun i ↦ ?_
    rw [← norm_sub_inner_smul_sq hΩ (hχ i), Real.sqrt_sq (norm_nonneg _)]
  have h3 : Tendsto (fun i ↦ ((‖⟪Ω, χ i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪Ω, O Ω⟫_ℂ) l (𝓝 ⟪Ω, O Ω⟫_ℂ) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp h).mul_const ⟪Ω, O Ω⟫_ℂ
  refine h3.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
    (by simpa using h1.const_mul (2 * ‖O‖)))
  set a := ⟪Ω, χ i⟫_ℂ with ha
  set r := χ i - a • Ω with hr
  have hle : ‖a • Ω‖ ≤ 1 := by
    rw [norm_smul, hΩ, mul_one]
    simpa [hΩ, hχ i] using norm_inner_le_norm (𝕜 := ℂ) Ω (χ i)
  have h4 : ⟪χ i, O (χ i)⟫_ℂ - ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪Ω, O Ω⟫_ℂ =
      ⟪r, O (χ i)⟫_ℂ + ⟪a • Ω, O r⟫_ℂ := by
    have h5 : ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪Ω, O Ω⟫_ℂ = ⟪a • Ω, O (a • Ω)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [h5, hr, inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [dist_comm, dist_eq_norm, h4]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖⟪r, O (χ i)⟫_ℂ‖ ≤ ‖r‖ * (‖O‖ * 1) :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact (hχ i) ▸ O.le_opNorm _)
  have h7 : ‖⟪a • Ω, O r⟫_ℂ‖ ≤ 1 * (‖O‖ * ‖r‖) :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact O.le_opNorm _)
  linarith

namespace IsGroundVector

variable {b : Module.Basis κ ℂ M} {H : Module.End ℂ M} {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)}
  (h : IsGroundVector b H E₀ Ω) {ι : Type*} {l : Filter ι} {χ : ι → ℓ²(κ, ℂ)}
  (hχ : ∀ i, ‖χ i‖ = 1) {E : ι → ℝ} (hE : ∀ i, E₀ ≤ E i) {δ : ℝ} (hδ : 0 < δ)
  (hgap : ∀ x : M, ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
    δ * (‖toL2 b x‖ ^ 2 - ‖⟪χ i, toL2 b x⟫_ℂ‖ ^ 2) ≤ (basisInner b x (H x)).re)

include h hχ hE hδ hgap

/-- **The overlap of the approximate ground vectors with the ground vector converges to one.** -/
theorem tendsto_norm_inner : Tendsto (fun i ↦ ‖⟪Ω, χ i⟫_ℂ‖ ^ 2) l (𝓝 1) := by
  have hle : ∀ i, ‖⟪Ω, χ i⟫_ℂ‖ ^ 2 ≤ 1 := fun i ↦ by
    have := norm_inner_le_norm (𝕜 := ℂ) Ω (χ i)
    rw [h.norm_eq_one, hχ i, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the function that is small near `(Ω, E₀ Ω)`
  let g : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) → ℝ := fun q ↦
    ((⟪q.1, q.2⟫_ℂ).re - E₀ * ‖q.1‖ ^ 2) / δ + 2 * ‖Ω - q.1‖ + (1 - ‖q.1‖ ^ 2)
  have hg : Continuous g := by fun_prop
  have hg0 : g (Ω, (E₀ : ℂ) • Ω) = 0 := by
    change ((⟪Ω, (E₀ : ℂ) • Ω⟫_ℂ).re - E₀ * ‖Ω‖ ^ 2) / δ + 2 * ‖Ω - Ω‖ + (1 - ‖Ω‖ ^ 2) = 0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
    simp
  let g' : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) → ℝ := fun q ↦ ‖Ω - q.1‖ * (1 + ‖q.1‖) + g q
  have hg' : Continuous g' := by fun_prop
  have hg'0 : g' (Ω, (E₀ : ℂ) • Ω) = 0 := by
    change ‖Ω - Ω‖ * _ + g _ = 0
    rw [hg0, sub_self, norm_zero, zero_mul, add_zero]
  have hU : g' ⁻¹' Set.Iio ε ∈ 𝓝 (Ω, (E₀ : ℂ) • Ω) :=
    hg'.continuousAt.preimage_mem_nhds (by rw [hg'0]; exact Iio_mem_nhds hε)
  obtain ⟨_, hqU, ⟨x, rfl⟩⟩ := mem_closure_iff_nhds.1 h.mem_closure _ hU
  filter_upwards [hgap x] with i hi
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle i))]
  refine lt_of_le_of_lt ?_ (Set.mem_Iio.1 hqU)
  change _ ≤ ‖Ω - toL2 b x‖ * (1 + ‖toL2 b x‖) + (((⟪toL2 b x, toL2 b (H x)⟫_ℂ).re -
    E₀ * ‖toL2 b x‖ ^ 2) / δ + 2 * ‖Ω - toL2 b x‖ + (1 - ‖toL2 b x‖ ^ 2))
  rw [inner_toL2]
  set y := toL2 b x with hy
  have h1 : ‖y‖ ^ 2 - ‖⟪χ i, y⟫_ℂ‖ ^ 2 ≤ ((basisInner b x (H x)).re - E₀ * ‖y‖ ^ 2) / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_right (hE i) (sq_nonneg ‖y‖)
    linarith
  -- comparison of the overlaps with `y` and `Ω`
  have h2 : ‖⟪χ i, y⟫_ℂ‖ ≤ ‖⟪Ω, χ i⟫_ℂ‖ + ‖Ω - y‖ := by
    have h3 : ⟪χ i, y⟫_ℂ = ⟪χ i, Ω⟫_ℂ - ⟪χ i, Ω - y⟫_ℂ := by rw [inner_sub_right]; ring
    rw [h3, norm_inner_symm Ω]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    simpa [hχ i] using norm_inner_le_norm (𝕜 := ℂ) (χ i) (Ω - y)
  have h4 : ‖⟪χ i, y⟫_ℂ‖ ≤ ‖y‖ := by
    simpa [hχ i] using norm_inner_le_norm (𝕜 := ℂ) (χ i) y
  have h5 : ‖⟪Ω, χ i⟫_ℂ‖ ≤ 1 := by
    simpa [hχ i, h.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) Ω (χ i)
  have h6 : ‖⟪χ i, y⟫_ℂ‖ ^ 2 - ‖⟪Ω, χ i⟫_ℂ‖ ^ 2 ≤ ‖Ω - y‖ * (1 + ‖y‖) := by
    have h7 : ‖⟪χ i, y⟫_ℂ‖ ^ 2 - ‖⟪Ω, χ i⟫_ℂ‖ ^ 2 =
        (‖⟪χ i, y⟫_ℂ‖ - ‖⟪Ω, χ i⟫_ℂ‖) * (‖⟪χ i, y⟫_ℂ‖ + ‖⟪Ω, χ i⟫_ℂ‖) := by ring
    rw [h7]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (norm_nonneg _)
  have h8 := norm_nonneg (Ω - y)
  linarith

/-- **The expectation values of the approximate ground vectors converge**, for every bounded
operator. -/
theorem tendsto_inner_apply (O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :
    Tendsto (fun i ↦ ⟪χ i, O (χ i)⟫_ℂ) l (𝓝 ⟪Ω, O Ω⟫_ℂ) :=
  tendsto_inner_apply_of_tendsto_norm_inner h.norm_eq_one hχ
    (h.tendsto_norm_inner hχ hE hδ hgap) O

end IsGroundVector

/-! ### Truncations to finitely many basis vectors -/

section Truncation

variable {b : Module.Basis κ ℂ M} {A : Type*} [Fintype A]

/-- A vector on finitely many basis vectors. -/
theorem toL2_eq_finiteL2 (j : A ↪ κ) {x : M} (hx : ∀ k, b.repr x k ≠ 0 → k ∈ Set.range j) :
    toL2 b x = finiteL2 j fun a ↦ b.repr x (j a) := by
  ext k
  rw [toL2_apply]
  by_cases hk : k ∈ Set.range j
  · obtain ⟨a, rfl⟩ := hk
    rw [finiteL2_apply]
  · rw [finiteL2_apply_of_notMem j _ (by simpa using hk)]
    by_contra h
    exact hk (hx k h)

/-- The quadratic form of an operator on finitely many basis vectors is that of its matrix. -/
theorem basisInner_apply_eq_dotProduct (j : A ↪ κ) (H : Module.End ℂ M) {x : M}
    (hx : ∀ k, b.repr x k ≠ 0 → k ∈ Set.range j) :
    basisInner b x (H x) = star (fun a ↦ b.repr x (j a)) ⬝ᵥ
      ((Matrix.of fun a a' ↦ b.repr (H (b (j a'))) (j a)) *ᵥ fun a ↦ b.repr x (j a)) := by
  classical
  have h1 : x = ∑ a, b.repr x (j a) • b (j a) := by
    refine b.ext_elem fun k ↦ ?_
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hk : k ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hk
      simp [j.injective.eq_iff]
    · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hk ⟨a, h⟩]
      by_contra h
      exact hk (hx k h)
  rw [← inner_toL2, toL2_eq_finiteL2 j hx, inner_finiteL2_left]
  congr 1
  funext a
  rw [toL2_apply]
  conv_lhs => rw [h1]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The energy of a unit eigenvector of a truncation is at least the ground-state energy. -/
theorem IsGroundVector.le_truncated_energy {H : Module.End ℂ M} {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)}
    (h : IsGroundVector b H E₀ Ω) (j : A ↪ κ) {χ : A → ℂ} {E : ℝ} (hχ : ‖WithLp.toLp 2 χ‖ = 1)
    (hE : (Matrix.of fun a a' ↦ b.repr (H (b (j a'))) (j a)) *ᵥ χ = (E : ℂ) • χ) : E₀ ≤ E := by
  classical
  set x : M := ∑ a, χ a • b (j a) with hx
  have h1 : ∀ k, b.repr x k = ∑ a, χ a * if j a = k then 1 else 0 := fun k ↦ by
    simp only [hx, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  have h2 : ∀ k, b.repr x k ≠ 0 → k ∈ Set.range j := fun k hk ↦ by
    rw [h1] at hk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    by_contra hk'
    exact ha (by rw [ite_eq_right fun h ↦ hk' ⟨a, h⟩, mul_zero])
  have h3 : (fun a ↦ b.repr x (j a)) = χ := funext fun a ↦ by
    rw [h1]
    simp [j.injective.eq_iff]
  have h4 := h.le x
  have h5 : star χ ⬝ᵥ χ = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 χ)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hχ] at this
    simpa using this
  rw [basisInner_apply_eq_dotProduct j H h2, toL2_eq_finiteL2 j h2, h3, norm_finiteL2,
    hχ, hE, dotProduct_smul, h5] at h4
  simpa using h4

/-- The gap inequality of the truncations on the finite combinations of the basis. -/
theorem eventually_gap_of_truncation {H : Module.End ℂ M} {ι : Type*} {l : Filter ι}
    {A : ι → Type*} [∀ i, Fintype (A i)] (j : ∀ i, A i ↪ κ)
    (hj : ∀ k, ∀ᶠ i in l, k ∈ Set.range (j i)) {χ : ∀ i, A i → ℂ} {E : ι → ℝ} {δ : ℝ}
    (hgap : ∀ i (φ : A i → ℂ), E i * ‖WithLp.toLp 2 φ‖ ^ 2 +
        δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (χ i) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ ((Matrix.of fun a a' ↦ b.repr (H (b (j i a'))) (j i a)) *ᵥ φ)).re) (x : M) :
    ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
      δ * (‖toL2 b x‖ ^ 2 - ‖⟪finiteL2 (j i) (χ i), toL2 b x⟫_ℂ‖ ^ 2) ≤
        (basisInner b x (H x)).re := by
  filter_upwards [(eventually_all_finset (b.repr x).support).2 fun k _ ↦ hj k] with i hi
  have h2 : ∀ k, b.repr x k ≠ 0 → k ∈ Set.range (j i) := fun k hk ↦
    hi k (Finsupp.mem_support_iff.2 hk)
  rw [basisInner_apply_eq_dotProduct (j i) H h2, toL2_eq_finiteL2 (j i) h2, norm_finiteL2,
    inner_finiteL2_left]
  simp only [finiteL2_apply]
  exact hgap i _

/-- **Removing a truncation.** Let the finite sets `A_i` of basis vectors exhaust the basis, let
`H_i` be the matrix of `H` on `A_i` and `χ_i` a unit eigenvector of `H_i` with
`H_i ≥ E_i + δ (1 - |χ_i⟩⟨χ_i|)`, with a constant `δ > 0`. Then the expectation values of every
bounded operator in `χ_i` converge to the one in the ground vector of `H`. -/
theorem IsGroundVector.tendsto_dotProduct_compressMatrix {H : Module.End ℂ M} {E₀ : ℝ}
    {Ω : ℓ²(κ, ℂ)} (h : IsGroundVector b H E₀ Ω) {ι : Type*} {l : Filter ι} {A : ι → Type*}
    [∀ i, Fintype (A i)] (j : ∀ i, A i ↪ κ) (hj : ∀ k, ∀ᶠ i in l, k ∈ Set.range (j i))
    {χ : ∀ i, A i → ℂ} {E : ι → ℝ} (hχ : ∀ i, ‖WithLp.toLp 2 (χ i)‖ = 1)
    (hE : ∀ i, (Matrix.of fun a a' ↦ b.repr (H (b (j i a'))) (j i a)) *ᵥ χ i =
      (E i : ℂ) • χ i) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i (φ : A i → ℂ), E i * ‖WithLp.toLp 2 φ‖ ^ 2 +
        δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (χ i) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ ((Matrix.of fun a a' ↦ b.repr (H (b (j i a'))) (j i a)) *ᵥ φ)).re)
    (O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :
    Tendsto (fun i ↦ star (χ i) ⬝ᵥ (compressMatrix (j i) O *ᵥ χ i)) l (𝓝 ⟪Ω, O Ω⟫_ℂ) := by
  simp only [← inner_finiteL2_apply]
  exact h.tendsto_inner_apply (fun i ↦ (norm_finiteL2 _ _).trans (hχ i))
    (fun i ↦ h.le_truncated_energy (j i) (hχ i) (hE i)) hδ
    (eventually_gap_of_truncation j hj hgap) O

end Truncation

end ManyBody

end
