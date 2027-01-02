/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilterTail
import LGTLean.Net.VacuumPenalty
import QICLean.Spectral.Filter.FilterLocality

/-!
# From the ground state of a changed Hamiltonian to a space of low states

For two Hermitian matrices `H`, `H'` let

`K = ∫ f(t) e^{itH} e^{-itH'} dt`

with the filter `f` of QICLean, whose Fourier transform `g` has compact support
(`LGT.filteredIntertwiner`). If `H' χ = E' χ`, then **`K χ = g(H - E') χ`**, so that `K χ` lies in
the space `W` of low states of `H` if `E'` is near the energies in `W`
(`LGT.IsGappedVacua.filteredIntertwiner_mem`), and `K χ` is near the projection of `χ` to `W`
(`LGT.IsGappedVacua.norm_filteredIntertwiner_sub_le`). The operator `K` does not depend on the
states, and it is local near the support of `H' - H` if the evolution is
(`LGT.norm_filteredIntertwiner_sub_map_le`).

`LGT.IsGappedVacua.exists_eq_sum_smul`: vectors of `W` that are near the basis `v_j` span `W`, with
bounded coefficients.

The estimate of the integral repeats that of `SpectralFilter.norm_filterIntegral_sub_map_le` of
QICLean, which is stated for `e^{itH} A e^{-itH}`. The file mentions no gauge theory and belongs in
QICLean.
-/

open Matrix SpectralFilter ManyBody MeasureTheory
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n J : Type*} [Fintype n] [DecidableEq n]

/-- The evolution in the interaction picture, `e^{itH} e^{-itH'}`. -/
def relativePropagator (H H' : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  hermitianUnitaryPath H t * hermitianUnitaryPath H' (-t)

theorem continuous_relativePropagator (H H' : Matrix n n ℂ) :
    Continuous (relativePropagator H H') :=
  (continuous_hermitianUnitaryPath H).mul ((continuous_hermitianUnitaryPath H').comp continuous_neg)

theorem norm_relativePropagator_le {H H' : Matrix n n ℂ} (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) (t : ℝ) : ‖relativePropagator H H' t‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary
    (mul_mem (hermitianUnitaryPath_mem_unitary hH t) (hermitianUnitaryPath_mem_unitary hH' (-t)))

/-- **The filtered intertwiner** `∫ f(t) e^{itH} e^{-itH'} dt`. -/
def filteredIntertwiner (p : ℕ) (s : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, (spectralKernel p s t : ℂ) • relativePropagator H H' t

/-- Integrability in the interaction picture requires only an integrable time weight. -/
theorem integrable_weightedPropagator {f : ℝ → ℝ} (hf : Integrable f)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    Integrable fun t : ℝ ↦ (f t : ℂ) • relativePropagator H H' t := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).smul
      (continuous_relativePropagator H H').aestronglyMeasurable
  · rw [norm_smul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_relativePropagator_le hH hH' t)

theorem integrable_filteredIntertwiner {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    Integrable fun t : ℝ ↦ (spectralKernel p s t : ℂ) • relativePropagator H H' t :=
  integrable_weightedPropagator (integrable_spectralKernel hp hs) hH hH'

theorem norm_filteredIntertwiner_le {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    ‖filteredIntertwiner p s H H'‖ ≤ filterL1 p s := by
  refine norm_integral_le_of_norm_le (integrable_spectralKernel hp hs).abs
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_relativePropagator_le hH hH' t)

/-- An arbitrary integrable time weight acts on a matrix element by its Fourier
transform at the energy difference. -/
theorem inner_weightedPropagator {f : ℝ → ℝ} (hf : Integrable f)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) {x y : EuclideanSpace ℂ n}
    {E E' : ℝ} (hx : toEuclideanLin H x = (E : ℂ) • x)
    (hy : toEuclideanLin H' y = (E' : ℂ) • y) :
    ⟪x, toEuclideanLin (∫ t : ℝ, (f t : ℂ) • relativePropagator H H' t) y⟫_ℂ =
      (∫ t : ℝ, (f t : ℂ) * Complex.exp (t * ((E - E' : ℝ) : ℂ) * Complex.I)) * ⟪x, y⟫_ℂ := by
  have hx' : H *ᵥ WithLp.ofLp x = (E : ℂ) • WithLp.ofLp x := congrArg WithLp.ofLp hx
  have hy' : H' *ᵥ WithLp.ofLp y = (E' : ℂ) • WithLp.ofLp y := congrArg WithLp.ofLp hy
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm _ (star _)]
  change star (WithLp.ofLp x) ⬝ᵥ
    ((∫ t : ℝ, (f t : ℂ) • relativePropagator H H' t) *ᵥ WithLp.ofLp y) = _
  let Lin : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp y)
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  let L : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap Lin
  have hL : ∀ M, L M = star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp y) := fun M ↦ rfl
  rw [← hL,
    ← L.integral_comp_comm (integrable_weightedPropagator hf hH hH')]
  have hstar (t : ℝ) : star (WithLp.ofLp x) ᵥ* hermitianUnitaryPath H t =
      Complex.exp (t * E * Complex.I) • star (WithLp.ofLp x) := by
    rw [← Matrix.conjTranspose_conjTranspose (hermitianUnitaryPath H t), ← Matrix.star_mulVec,
      hermitianUnitaryPath_conjTranspose hH, hermitianUnitaryPath_mulVec hx', star_smul,
      Complex.star_def, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  have hscalar (t : ℝ) : L ((f t : ℂ) • relativePropagator H H' t) =
      ((f t : ℂ) * Complex.exp (t * ((E - E' : ℝ) : ℂ) * Complex.I)) *
        (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp y) := by
    rw [map_smul, hL, relativePropagator, ← Matrix.mulVec_mulVec,
      hermitianUnitaryPath_mulVec hy', Matrix.mulVec_smul, dotProduct_smul, dotProduct_mulVec,
      hstar, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 : Complex.exp (t * ((E - E' : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-t : ℝ) : ℂ) * E' * Complex.I) * Complex.exp (t * E * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    ring
  simp_rw [hscalar]
  rw [integral_mul_const]

/-- **The filtered intertwiner between eigenvectors**: `⟨x, K y⟩ = g(E - E') ⟨x, y⟩` for
`H x = E x` and `H' y = E' y`. -/
theorem inner_filteredIntertwiner {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) {x y : EuclideanSpace ℂ n}
    {E E' : ℝ} (hx : toEuclideanLin H x = (E : ℂ) • x)
    (hy : toEuclideanLin H' y = (E' : ℂ) • y) :
    ⟪x, toEuclideanLin (filteredIntertwiner p s H H') y⟫_ℂ =
      (spectralCutoff p s (E - E') : ℂ) * ⟪x, y⟫_ℂ := by
  rw [filteredIntertwiner, inner_weightedPropagator (integrable_spectralKernel hp hs) hH hH' hx hy,
    integral_spectralKernel_mul_exp hp hs]

/-- **Localization of the filtered intertwiner**: if `e^{itH} e^{-itH'}` is within
`min {2, C e^{v|t| - c l}}` of its image under the linear map `L`, for all `t`, then `K` is within
`C' e^{-c' l^α}` of its image, with the constants of QICLean for the filter. -/
theorem norm_filteredIntertwiner_sub_map_le {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {C v c l : ℝ} (hC : 0 ≤ C) (hv : 0 < v) (hc : 0 < c)
    (hl : 0 ≤ l)
    (hτ : ∀ t : ℝ, ‖relativePropagator H H' t - L (relativePropagator H H' t)‖ ≤
      min 2 (C * Real.exp (v * |t| - c * l))) :
    ‖filteredIntertwiner p s H H' - L (filteredIntertwiner p s H H')‖ ≤
      filterLocalityConst p s C c *
        Real.exp (-(filterLocalityRate p s v c * l ^ kernelExponent p)) := by
  set τ := relativePropagator H H'
  set Lc := LinearMap.toContinuousLinearMap L
  have hLc : ∀ X, Lc X = L X := fun X ↦ rfl
  have hint := integrable_filteredIntertwiner hp hs hH hH'
  have hrepr : filteredIntertwiner p s H H' - L (filteredIntertwiner p s H H') =
      ∫ t, (spectralKernel p s t : ℂ) • (τ t - L (τ t)) := by
    rw [filteredIntertwiner, ← hLc, ← Lc.integral_comp_comm hint,
      ← integral_sub hint (Lc.integrable_comp hint)]
    congr 1
    funext t
    rw [hLc, map_smul, smul_sub]
  rw [hrepr]
  refine (norm_integral_le_of_norm_le (integrable_abs_spectralKernel_mul_min hp hs hC v c l)
    (.of_forall fun t ↦ ?_)).trans (integral_abs_spectralKernel_mul_le hp hs hC hv hc hl)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hτ t) (abs_nonneg _)

/-! ### The image in the space of low states -/

namespace IsGappedVacua

variable {H H' : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E₀ δ Δ : ℝ}

local notation "𝐖" => Submodule.span ℂ (Set.range v)

/-- Every time weight of bandwidth `s` maps low eigenvectors into the separated space. -/
theorem weightedPropagator_mem (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ)
    {s : ℝ} {f : ℝ → ℝ} (hf : Integrable f)
    (hs : ∀ x : ℝ, s ≤ |x| → (∫ t : ℝ, (f t : ℂ) * Complex.exp (t * x * Complex.I)) = 0)
    (hH' : H'.IsHermitian) {χ : EuclideanSpace ℂ n} {E' : ℝ}
    (hχ : toEuclideanLin H' χ = (E' : ℂ) • χ) (hE' : E' ≤ E₀ + Δ - s) :
    toEuclideanLin (∫ t : ℝ, (f t : ℂ) • relativePropagator H H' t) χ ∈ 𝐖 := by
  refine h.mem_of_inner_eq_zero fun i hi ↦ ?_
  have hb : toEuclideanLin H (h.isHermitian.eigenvectorBasis i) =
      (h.isHermitian.eigenvalues i : ℂ) • h.isHermitian.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex h.isHermitian i
  have h1 := (h.eigenvector_cases hδ i).resolve_left fun h1 ↦ hi h1.1
  rw [inner_weightedPropagator hf h.isHermitian hH' hb hχ, hs _ (le_trans
    (by linarith [h1.2]) (le_abs_self _)), zero_mul]

/-- **`K χ` lies in `W`**, for an eigenvector `χ` of `H'` with an energy `E' ≤ E₀ + Δ - s`. -/
theorem filteredIntertwiner_mem (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) {p : ℕ} (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 < s) (hH' : H'.IsHermitian) {χ : EuclideanSpace ℂ n} {E' : ℝ}
    (hχ : toEuclideanLin H' χ = (E' : ℂ) • χ) (hE' : E' ≤ E₀ + Δ - s) :
    toEuclideanLin (filteredIntertwiner p s H H') χ ∈ 𝐖 := by
  refine h.weightedPropagator_mem hδ (integrable_spectralKernel hp hs) ?_ hH' hχ hE'
  intro x hx
  rw [integral_spectralKernel_mul_exp hp hs, spectralCutoff_eq_zero_of_le_abs _ hx,
    Complex.ofReal_zero]

/-- **`K χ` is near `v`** for a vector `v` of `W` near `χ`, if the filter is within `κ` of one at
the differences of `E'` and the energies in `W`. -/
theorem norm_filteredIntertwiner_sub_le (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) {p : ℕ}
    (hp : 1 ≤ p) {s κ : ℝ} (hs : 0 < s) (hH' : H'.IsHermitian) {χ : EuclideanSpace ℂ n} {E' : ℝ}
    (hχ : toEuclideanLin H' χ = (E' : ℂ) • χ) (hE' : E' ≤ E₀ + Δ - s)
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ ω, E₀ - E' ≤ ω → ω ≤ E₀ + δ - E' → |spectralCutoff p s ω - 1| ≤ κ)
    {w : EuclideanSpace ℂ n} (hw : w ∈ 𝐖) :
    ‖toEuclideanLin (filteredIntertwiner p s H H') χ - w‖ ≤ κ * ‖χ‖ + ‖χ - w‖ := by
  set b := h.isHermitian.eigenvectorBasis with hbdef
  have hb : ∀ i, toEuclideanLin H (b i) = (h.isHermitian.eigenvalues i : ℂ) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex h.isHermitian i
  have hK := h.filteredIntertwiner_mem hδ hp hs hH' hχ hE'
  set y := toEuclideanLin (filteredIntertwiner p s H H') χ with hy
  -- the projection of `χ` to `W`
  obtain ⟨x, hx, u, hu, hxu⟩ := (𝐖).exists_add_mem_mem_orthogonal χ
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (x - w) u
    ((Submodule.mem_orthogonal _ _).1 hu _ ((𝐖).sub_mem hx hw))
  have h1 : ‖x - w‖ ≤ ‖χ - w‖ := by
    have h2 : χ - w = (x - w) + u := by rw [hxu]; abel
    rw [h2]
    nlinarith [norm_nonneg (x - w), norm_nonneg ((x - w) + u), mul_self_nonneg ‖u‖]
  have hκ1 : ∀ i, b i ∈ 𝐖 → |spectralCutoff p s (h.isHermitian.eigenvalues i - E') - 1| ≤ κ :=
    fun i hi ↦ by
      have h3 := (h.eigenvector_cases hδ i).resolve_right fun h2 ↦ by
        have h3 : b i = 0 := (Submodule.mem_bot ℂ).1 ((𝐖).inf_orthogonal_eq_bot ▸ ⟨hi, h2.1⟩)
        have h4 : ‖b i‖ = 1 := b.orthonormal.1 i
        rw [h3, norm_zero] at h4
        exact zero_ne_one h4
      exact hκ _ (by linarith [h3.2.1]) (by linarith [h3.2.2])
  have h2 : ‖y - x‖ ≤ κ * ‖χ‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← b.sum_sq_norm_inner_right (y - x), ← b.sum_sq_norm_inner_right χ,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : b i ∈ 𝐖
    · have h3 : ⟪b i, x⟫_ℂ = ⟪b i, χ⟫_ℂ := by
        rw [hxu, inner_add_right, (Submodule.mem_orthogonal _ _).1 hu _ hi, add_zero]
      have h4 : ⟪b i, y - x⟫_ℂ =
          ((spectralCutoff p s (h.isHermitian.eigenvalues i - E') - 1 : ℝ) : ℂ) *
            ⟪b i, χ⟫_ℂ := by
        rw [inner_sub_right, h3, hy, inner_filteredIntertwiner hp hs h.isHermitian hH' (hb i) hχ]
        push_cast
        ring
      rw [h4, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
      exact hκ1 i hi
    · rw [h.inner_eigenvector_eq_zero hδ hi ((𝐖).sub_mem hK hx), norm_zero, zero_pow two_ne_zero]
      positivity
  have h3 := norm_add_le (y - x) (x - w)
  rw [sub_add_sub_cancel] at h3
  linarith

end IsGappedVacua

/-! ### Vectors near a basis -/

/-- **Vectors near an orthonormal basis of `W` span it**, with bounded coefficients: if
`‖u_j - v_j‖ ≤ σ` with `q σ² ≤ 1/4`, every unit vector of `W` is `∑_j z_j u_j` with
`∑_j |z_j|² ≤ 4`. -/
theorem exists_eq_sum_smul {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype J]
    [DecidableEq J] {v u : J → F}
    (hv : Orthonormal ℂ v) (hu : ∀ j, u j ∈ Submodule.span ℂ (Set.range v)) {σ : ℝ}
    (hσ : ∀ j, ‖u j - v j‖ ≤ σ) (hq : Fintype.card J * σ ^ 2 ≤ 1 / 4)
    {φ : F} (hφ : φ ∈ Submodule.span ℂ (Set.range v)) (hφ1 : ‖φ‖ = 1) :
    ∃ z : J → ℂ, ∑ j, ‖z j‖ ^ 2 ≤ 4 ∧ φ = ∑ j, z j • u j := by
  -- a combination of the `u_j` is not much shorter than that of the `v_j`
  have hlow : ∀ z : J → ℂ, √(∑ j, ‖z j‖ ^ 2) ≤ 2 * ‖∑ j, z j • u j‖ := fun z ↦ by
    have h1 : ‖∑ j, z j • v j‖ = √(∑ j, ‖z j‖ ^ 2) := by
      rw [← IsGappedVacua.norm_sq_sum_smul hv, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖∑ j, z j • (u j - v j)‖ ≤ 1 / 2 * √(∑ j, ‖z j‖ ^ 2) := by
      calc ‖∑ j, z j • (u j - v j)‖ ≤ ∑ j, ‖z j‖ * σ := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (hσ j) (norm_nonneg _))
        _ ≤ √(∑ j, ‖z j‖ ^ 2) * √(∑ _j : J, σ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ √(∑ j, ‖z j‖ ^ 2) * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact (Real.sqrt_le_sqrt hq).trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
        _ = _ := mul_comm _ _
    have h3 : ∑ j, z j • v j = ∑ j, z j • u j - ∑ j, z j • (u j - v j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, sub_sub_cancel]
    have h4 := norm_sub_le (∑ j, z j • u j) (∑ j, z j • (u j - v j))
    rw [← h3, h1] at h4
    linarith
  let T : (J → ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range v) :=
    { toFun := fun z ↦ ⟨∑ j, z j • u j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hu j)⟩
      map_add' := fun z z' ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c z ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 := hlow z
    have h2 : ∑ j, z j • u j = 0 := congrArg Subtype.val hz
    rw [h2, norm_zero, mul_zero] at h1
    have h3 : ∑ j, ‖z j‖ ^ 2 = 0 := le_antisymm (Real.sqrt_eq_zero'.1
      (le_antisymm h1 (Real.sqrt_nonneg _))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    funext j
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h3 j (Finset.mem_univ j)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hsurj : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_span_eq_card hv.linearIndependent, Module.finrank_pi])).1 hinj
  obtain ⟨z, hz⟩ := hsurj ⟨φ, hφ⟩
  have hz' : ∑ j, z j • u j = φ := congrArg Subtype.val hz
  refine ⟨z, ?_, hz'.symm⟩
  have h1 := hlow z
  rw [hz', hφ1, mul_one] at h1
  have h2 := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).1 h1
  linarith

end LGT

end
