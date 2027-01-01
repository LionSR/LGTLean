/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffDecay

/-!
# Convergence of the spectral projections of truncated operators

Let `H` on `L` be as in `LGTLean/Net/CutoffSpectrum.lean`, with eigenvalues `μ_0 ≤ μ_1 ≤ …` and an
orthonormal basis `v_0, v_1, …` of eigenvectors in the Hilbert space of `L`, and let the first
`n + 1` eigenvalues be separated from the others by `δ > 0`, `μ_n + δ ≤ μ_{n+1}`. Let
`x_0, …, x_n` be orthonormal vectors of `L`, with energies `a_j = Re ⟨x_j, H x_j⟩`. Then the
projection `P` onto the span of `v_0, …, v_n` and the projection `P'` onto the span of the `x_j`
satisfy

  `‖P - P'‖² ≤ 2 ∑_j (a_j - μ_j) / δ`

(`ManyBody.IsDiagonalAddTerms.norm_spanProjection_sub_sq_le`). The spectrum below `μ_n` may be
degenerate. For the eigenvectors of the truncated operator `P_p H P_p` the energies are its
eigenvalues `μ_j(p)`, which converge to `μ_j`, so the spectral projections converge in norm
(`ManyBody.IsDiagonalAddTerms.tendsto_spanProjection_cutoff`), with the rate of the eigenvalues.
Such eigenvectors exist for every finite cutoff
(`ManyBody.IsDiagonalAddTerms.exists_orthonormal_eigenvectors_cutoff`).

For `n = 0` this is the convergence of the ground vector:
`1 - |⟨v_0, x_0⟩|² ≤ (a_0 - μ_0) / δ` (`ManyBody.IsDiagonalAddTerms.one_sub_norm_inner_sq_le`).

*Proof.* Let `c_ij = ⟨v_i, x_j⟩` and `t_i = ∑_{j ≤ n} |c_ij|² ≤ 1`. The expansion of the energies in
the eigenbasis gives `∑_j a_j ≥ ∑_i μ_i t_i + (μ_n + δ) (n + 1 - ∑_i t_i)`, sums over `i ≤ n`, hence
`δ (n + 1 - ∑_i t_i) ≤ ∑_j (a_j - μ_j)`, and `‖P - P'‖² ≤ 2 (n + 1 - ∑_i t_i)`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-! ### Projections onto the spans of orthonormal families -/

section Projections

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {ι ι' : Type*} [Fintype ι]
  [Fintype ι'] {v : ι → 𝓗} {u : ι' → 𝓗}

omit [Fintype ι] in
theorem hasOrthogonalProjection_span [Finite ι] (v : ι → 𝓗) :
    (Submodule.span ℂ (Set.range v)).HasOrthogonalProjection := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  infer_instance

/-- The projection onto the span of a finite family. -/
def spanProjection (v : ι → 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  haveI := hasOrthogonalProjection_span v
  (Submodule.span ℂ (Set.range v)).starProjection

theorem spanProjection_apply (hv : Orthonormal ℂ v) (y : 𝓗) :
    spanProjection v y = ∑ i, ⟪v i, y⟫_ℂ • v i := by
  classical
  have := hasOrthogonalProjection_span v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [inner_smul_left, orthonormal_iff_ite.1 hv, ite_eq_right hij, mul_zero]) (by simp),
      inner_smul_left, orthonormal_iff_ite.1 hv, ite_eq_left rfl, mul_one, inner_conj_symm,
      sub_self]
  | zero => rw [inner_zero_right]
  | add w w' _ _ hw hw' => rw [inner_add_right, hw, hw', add_zero]
  | smul a w _ hw => rw [inner_smul_right, hw, mul_zero]

theorem norm_spanProjection_sq (hv : Orthonormal ℂ v) (y : 𝓗) :
    ‖spanProjection v y‖ ^ 2 = ∑ i, ‖⟪v i, y⟫_ℂ‖ ^ 2 := by
  have h1 := hv.inner_sum (fun i ↦ ⟪v i, y⟫_ℂ) (fun i ↦ ⟪v i, y⟫_ℂ) Finset.univ
  rw [← spanProjection_apply hv, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖spanProjection v y‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖⟪v i, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _)
  exact_mod_cast h2

theorem norm_sub_spanProjection_sq (hv : Orthonormal ℂ v) (y : 𝓗) :
    ‖y - spanProjection v y‖ ^ 2 = ‖y‖ ^ 2 - ∑ i, ‖⟪v i, y⟫_ℂ‖ ^ 2 := by
  have := hasOrthogonalProjection_span v
  rw [← norm_spanProjection_sq hv]
  have := (Submodule.span ℂ (Set.range v)).norm_sq_eq_add_norm_sq_starProjection y
  rw [Submodule.starProjection_orthogonal_val] at this
  exact eq_sub_of_add_eq' this.symm

/-- **The distance of the projections onto the spans of two orthonormal families** of `N` vectors
is controlled by the squares of their inner products. -/
theorem norm_spanProjection_sub_sq_le (hv : Orthonormal ℂ v) (hu : Orthonormal ℂ u)
    (hcard : Fintype.card ι = Fintype.card ι') :
    ‖spanProjection v - spanProjection u‖ ^ 2 ≤
      2 * ∑ j, (1 - ∑ i, ‖⟪v i, u j⟫_ℂ‖ ^ 2) := by
  set d := ∑ j, (1 - ∑ i, ‖⟪v i, u j⟫_ℂ‖ ^ 2) with hd
  have hterm : ∀ j, ‖u j - spanProjection v (u j)‖ ^ 2 = 1 - ∑ i, ‖⟪v i, u j⟫_ℂ‖ ^ 2 := fun j ↦ by
    rw [norm_sub_spanProjection_sq hv, hu.norm_eq_one, one_pow]
  have hterm' : ∀ i, ‖v i - spanProjection u (v i)‖ ^ 2 = 1 - ∑ j, ‖⟪v i, u j⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [norm_sub_spanProjection_sq hu, hv.norm_eq_one, one_pow]
    simp only [norm_inner_symm]
  have hd' : d = ∑ i, (1 - ∑ j, ‖⟪v i, u j⟫_ℂ‖ ^ 2) := by
    rw [hd, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    simp [hcard]
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun j _ ↦ by rw [← hterm]; positivity
  have key : ∀ y, ‖spanProjection v y - spanProjection u y‖ ^ 2 ≤ 2 * d * ‖y‖ ^ 2 := fun y ↦ by
    have := hasOrthogonalProjection_span v
    have := hasOrthogonalProjection_span u
    set α := spanProjection v (y - spanProjection u y) with hα
    set β := spanProjection u y - spanProjection v (spanProjection u y) with hβ
    have h1 : spanProjection v y - spanProjection u y = α - β := by
      rw [hα, hβ, map_sub]; abel
    have h2 : ⟪α, β⟫_ℂ = 0 := (Submodule.span ℂ (Set.range v)).sub_starProjection_mem_orthogonal _ _
      ((Submodule.span ℂ (Set.range v)).starProjection_apply_mem _)
    have h3 : ‖α - β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      have := norm_sub_sq (𝕜 := ℂ) α β
      rw [h2, map_zero, mul_zero, sub_zero] at this
      exact this
    have h4 : ‖α‖ ^ 2 ≤ d * ‖y‖ ^ 2 := by
      rw [hα, norm_spanProjection_sq hv, hd', Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h5 : ⟪v i, y - spanProjection u y⟫_ℂ = ⟪v i - spanProjection u (v i), y⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]
        congr 1
        exact ((Submodule.span ℂ (Set.range u)).inner_starProjection_left_eq_right _ _).symm
      rw [h5, ← hterm', ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    have h5 : ‖β‖ ^ 2 ≤ d * ‖y‖ ^ 2 := by
      have h6 : β = ∑ j, ⟪u j, y⟫_ℂ • (u j - spanProjection v (u j)) := by
        rw [hβ, spanProjection_apply hu y, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_sub]
      have h7 : ‖β‖ ≤ ∑ j, ‖⟪u j, y⟫_ℂ‖ * ‖u j - spanProjection v (u j)‖ := by
        rw [h6]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le)
      calc ‖β‖ ^ 2 ≤ (∑ j, ‖⟪u j, y⟫_ℂ‖ * ‖u j - spanProjection v (u j)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h7 2
        _ ≤ (∑ j, ‖⟪u j, y⟫_ℂ‖ ^ 2) * ∑ j, ‖u j - spanProjection v (u j)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ ‖y‖ ^ 2 * d := by
            simp only [hterm, ← hd]
            exact mul_le_mul_of_nonneg_right (hu.sum_inner_products_le y) hd0
        _ = d * ‖y‖ ^ 2 := mul_comm _ _
    rw [h1, h3]
    linarith
  have h1 : ‖spanProjection v - spanProjection u‖ ≤ √(2 * d) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact key y
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Real.sq_sqrt (by positivity)).le

end Projections

/-! ### Energies and eigenvectors -/

section Energy

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {M : Type*} [AddCommGroup M]
  [Module ℂ M] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
  {η : Type*} {E : η → ℝ}

/-- **The energy of a vector bounds its part on the low eigenvectors**: if the eigenvalues outside a
finite set `F` are at least `E'`, then
`Re ⟨x, T x⟩ ≥ ∑_{i ∈ F} E_i |⟨v_i, x⟩|² + E' (‖x‖² - ∑_{i ∈ F} |⟨v_i, x⟩|²)`. -/
theorem IsCompactResolvent.sum_add_mul_le (h : IsCompactResolvent J T s R) (v : HilbertBasis η ℂ 𝓗)
    (hv : ∀ i, (v i, (E i : ℂ) • v i) ∈ (operatorOn J T).closure.graph) {F : Finset η} {E' : ℝ}
    (hE : ∀ i ∉ F, E' ≤ E i) (x : M) :
    ∑ i ∈ F, E i * ‖⟪v i, J x⟫_ℂ‖ ^ 2 +
        E' * (‖J x‖ ^ 2 - ∑ i ∈ F, ‖⟪v i, J x⟫_ℂ‖ ^ 2) ≤ (⟪J x, J (T x)⟫_ℂ).re := by
  classical
  have hcoef : ∀ i, ⟪v i, J (T x)⟫_ℂ = (E i : ℂ) * ⟪v i, J x⟫_ℂ := fun i ↦ by
    rw [← h.inner_symm_of_mem_graph (hv i) (h.embedding_mem_graph x), inner_smul_left,
      Complex.conj_ofReal]
  have h1 : HasSum (fun i ↦ E i * ‖⟪v i, J x⟫_ℂ‖ ^ 2) (⟪J x, J (T x)⟫_ℂ).re := by
    refine (Complex.hasSum_re (v.hasSum_inner_mul_inner (J x) (J (T x)))).congr_fun fun i ↦ ?_
    rw [hcoef, ← inner_conj_symm (J x), mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : HasSum (fun i ↦ ‖⟪v i, J x⟫_ℂ‖ ^ 2) (‖J x‖ ^ 2) := by
    have h3 := Complex.hasSum_re (v.hasSum_inner_mul_inner (J x) (J x))
    rw [show (⟪J x, J x⟫_ℂ).re = ‖J x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h3
    refine h3.congr_fun fun i ↦ ?_
    rw [← inner_conj_symm (J x), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 := h1.sub (h2.mul_left E')
  have h4 := sum_le_hasSum F (fun i hi ↦ by
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (hE i hi)) (sq_nonneg _)) h3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  linarith

/-- **Trial vectors with energies close to the lowest eigenvalues are close to the eigenvectors**:
let the eigenvalues in the finite set `F` lie at least `δ` below the others, and let `x_j` be as
many orthonormal vectors as `F` has members. The total weight of the `x_j` outside the span of the
eigenvectors of `F` is at most `(∑_j ⟨x_j, T x_j⟩ - ∑_{i ∈ F} E_i) / δ`. -/
theorem IsCompactResolvent.mul_sum_one_sub_le (h : IsCompactResolvent J T s R)
    (v : HilbertBasis η ℂ 𝓗)
    (hv : ∀ i, (v i, (E i : ℂ) • v i) ∈ (operatorOn J T).closure.graph) {F : Finset η} {δ E₁ : ℝ}
    (hE₁ : ∀ i ∈ F, E i ≤ E₁) (hE : ∀ i ∉ F, E₁ + δ ≤ E i) {ι : Type*} [Fintype ι] {x : ι → M}
    (hx : Orthonormal ℂ fun j ↦ J (x j)) (hcard : Fintype.card ι = F.card) :
    δ * ∑ j, (1 - ∑ i ∈ F, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) ≤
      ∑ j, (⟪J (x j), J (T (x j))⟫_ℂ).re - ∑ i ∈ F, E i := by
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h.sum_add_mul_le v hv hE (x j)
  have h2 : ∀ i, ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2 ≤ 1 := fun i ↦ by
    have := hx.sum_inner_products_le (v i) (s := Finset.univ)
    simpa only [norm_inner_symm, v.orthonormal.norm_eq_one, one_pow] using this
  simp only [hx.norm_eq_one, one_pow] at h1
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum] at h1
  simp only [← Finset.mul_sum] at h1
  have h3 : ∑ j, (1 - ∑ i ∈ F, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) =
      ∑ i ∈ F, (1 - ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    simp [hcard]
  rw [h3] at h1 ⊢
  have h4 : ∑ i ∈ F, E i * (1 - ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) ≤
      ∑ i ∈ F, E₁ * (1 - ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) := Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_right (hE₁ i hi) (sub_nonneg.2 (h2 i))
  rw [← Finset.mul_sum] at h4
  have h5 : ∑ i ∈ F, E i * (1 - ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2) =
      ∑ i ∈ F, E i - ∑ i ∈ F, E i * ∑ j, ‖⟪v i, J (x j)⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [add_mul] at h1
  linarith

end Energy

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {L : Submodule ℂ M}

/-- A Rayleigh bound at a level is one at every lower level. -/
theorem minMaxBoundsOn_anti_level {k l : ℕ} (hkl : k ≤ l) :
    minMaxBoundsOn b H L l ⊆ minMaxBoundsOn b H L k := by
  rintro e ⟨W, hWL, hW, hWe⟩
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := W) (n := k + 1) (by omega)
  have hu' := hu.map' W.subtype W.ker_subtype
  have hle : Submodule.span ℂ (Set.range (W.subtype ∘ u)) ≤ W := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact (u i).property)
  exact ⟨_, hle.trans hWL, by rw [finrank_span_eq_card hu', Fintype.card_fin],
    fun x hx ↦ hWe x (hle hx)⟩

theorem minMaxValueOn_mono_level {k l : ℕ} (hkl : k ≤ l) (hb : BddBelow (minMaxBoundsOn b H L k))
    (hne : (minMaxBoundsOn b H L l).Nonempty) :
    minMaxValueOn b H L k ≤ minMaxValueOn b H L l :=
  csInf_le_csInf hb hne (minMaxBoundsOn_anti_level hkl)

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  (h : IsDiagonalAddTerms b H ω T c) (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
  (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L)

include h hfin hT

section Convergence

variable (v : HilbertBasis {k | (minMaxBoundsOn b H L k).Nonempty} ℂ (L2Closure b L))
  (hv : ∀ k, (v k, (minMaxValueOn b H L k : ℂ) • v k) ∈
    (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph)
  {n : ℕ} (hlev : ∀ i : Fin (n + 1), (minMaxBoundsOn b H L i).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
  (hδ : (minMaxBoundsOn b H L (n + 1)).Nonempty →
    minMaxValueOn b H L n + δ ≤ minMaxValueOn b H L (n + 1))

include hv hlev hδ0 hδ

/-- **The weight of trial vectors outside the span of the lowest eigenvectors.** Let `v_k` be an
orthonormal basis of eigenvectors of the self-adjoint closure of `H` on `L`, let the first `n + 1`
eigenvalues lie at least `δ` below the others, and let `x_0, …, x_n ∈ L` be orthonormal. The total
weight of the `x_j` outside the span of `v_0, …, v_n` is at most
`(∑_j ⟨x_j, H x_j⟩ - ∑_j μ_j) / δ`. -/
theorem sum_one_sub_norm_inner_sq_le {x : Fin (n + 1) → L}
    (hx : Orthonormal ℂ fun j ↦ toL2Closure b L (x j)) :
    ∑ j, (1 - ∑ i : Fin (n + 1), ‖⟪v ⟨i, hlev i⟩, toL2Closure b L (x j)⟫_ℂ‖ ^ 2) ≤
      (∑ j : Fin (n + 1), ((basisInner b (x j : M) (H (x j))).re - minMaxValueOn b H L j)) / δ := by
  classical
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  let ι : Fin (n + 1) ↪ {k | (minMaxBoundsOn b H L k).Nonempty} :=
    ⟨fun i ↦ ⟨i, hlev i⟩, fun i j hij ↦ Fin.ext (congrArg Subtype.val hij)⟩
  have hb := h.bddBelow_of_finite hfin L
  have key := hR.mul_sum_one_sub_le v hv (F := Finset.univ.map ι) (δ := δ)
    (E₁ := minMaxValueOn b H L n) (fun i hi ↦ ?_) (fun i hi ↦ ?_) hx (by simp)
  · simp only [Finset.sum_map, inner_toL2Closure] at key
    exact (le_div_iff₀ hδ0).2 ((mul_comm _ _).trans_le
      (key.trans (le_of_eq (Finset.sum_sub_distrib _ _).symm)))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact minMaxValueOn_mono_level (Nat.lt_succ_iff.1 j.isLt) (hb _) (hlev (Fin.last n))
  · have h1 : n + 1 ≤ (i : ℕ) := by
      by_contra! h2
      exact hi (Finset.mem_map.2 ⟨⟨i, h2⟩, Finset.mem_univ _, rfl⟩)
    exact (hδ (i.property.mono (minMaxBoundsOn_anti_level h1))).trans
      (minMaxValueOn_mono_level h1 (hb _) i.property)

/-- **The distance of the spectral projections**: with the notation of
`ManyBody.IsDiagonalAddTerms.sum_one_sub_norm_inner_sq_le`, the projections onto the spans of
`v_0, …, v_n` and of `x_0, …, x_n` satisfy `‖P - P'‖² ≤ 2 ∑_j (⟨x_j, H x_j⟩ - μ_j) / δ`. -/
theorem norm_spanProjection_sub_sq_le {x : Fin (n + 1) → L}
    (hx : Orthonormal ℂ fun j ↦ toL2Closure b L (x j)) :
    ‖spanProjection (fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩) -
        spanProjection fun j ↦ toL2Closure b L (x j)‖ ^ 2 ≤
      2 * ((∑ j : Fin (n + 1), ((basisInner b (x j : M) (H (x j))).re - minMaxValueOn b H L j)) /
        δ) :=
  (ManyBody.norm_spanProjection_sub_sq_le (v.orthonormal.comp
    (fun i : Fin (n + 1) ↦ (⟨i, hlev i⟩ : {k | (minMaxBoundsOn b H L k).Nonempty}))
    fun _ _ hij ↦ Fin.ext (congrArg Subtype.val hij)) hx rfl).trans
      (mul_le_mul_of_nonneg_left
        (h.sum_one_sub_norm_inner_sq_le hfin hH hT v hv hlev hδ0 hδ hx) zero_le_two)

/-- **The spectral projections of the truncated operators converge in norm** to the spectral
projection of `H`, for a group of lowest eigenvalues that is separated from the others: along a
family of cutoffs that eventually contains every basis vector, and for orthonormal vectors `x_j` in
`L` whose energies are the eigenvalues of the truncated operator. -/
theorem tendsto_spanProjection_cutoff {ι : Type*} {l : Filter ι} {p : ι → κ → Prop}
    (hp : ∀ k, ∀ᶠ i in l, p i k) {x : ι → Fin (n + 1) → L}
    (hx : ∀ᶠ i in l, Orthonormal ℂ fun j ↦ toL2Closure b L (x i j))
    (hE : ∀ᶠ i in l, ∀ j : Fin (n + 1), (basisInner b (x i j : M) (H (x i j))).re =
      minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) j) :
    Tendsto (fun i ↦ spanProjection fun j ↦ toL2Closure b L (x i j)) l
      (𝓝 (spanProjection fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩)) := by
  have h1 : Tendsto (fun i ↦ 2 * ((∑ j : Fin (n + 1),
      (minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) j - minMaxValueOn b H L j)) / δ)) l (𝓝 0) := by
    have h2 : ∀ j : Fin (n + 1), Tendsto (fun i ↦ minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) j -
        minMaxValueOn b H L j) l (𝓝 0) := fun j ↦ by
      simpa using (tendsto_minMaxValueOn_cutoff (h.bddBelow_of_finite hfin L j) hp).sub_const
        (minMaxValueOn b H L j)
    simpa using ((tendsto_finsetSum Finset.univ fun j _ ↦ h2 j).div_const δ).const_mul 2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h3
  filter_upwards [hx, hE] with i hxi hEi
  have h4 := h.norm_spanProjection_sub_sq_le hfin hH hT v hv hlev hδ0 hδ hxi
  simp only [hEi] at h4
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le h4

end Convergence

/-- **The ground vector**: if the lowest eigenvalue `μ_0` of the self-adjoint closure of `H` on `L`
lies `δ` below the next one, with a unit eigenvector `Ω`, then a unit vector `x ∈ L` satisfies
`1 - |⟨Ω, x⟩|² ≤ (⟨x, H x⟩ - μ_0) / δ`. -/
theorem one_sub_norm_inner_sq_le
    (v : HilbertBasis {k | (minMaxBoundsOn b H L k).Nonempty} ℂ (L2Closure b L))
    (hv : ∀ k, (v k, (minMaxValueOn b H L k : ℂ) • v k) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph)
    (h0 : (minMaxBoundsOn b H L 0).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : (minMaxBoundsOn b H L 1).Nonempty → minMaxValueOn b H L 0 + δ ≤ minMaxValueOn b H L 1)
    {x : L} (hx : ‖toL2 b (x : M)‖ = 1) :
    1 - ‖⟪v ⟨0, h0⟩, toL2Closure b L x⟫_ℂ‖ ^ 2 ≤
      ((basisInner b (x : M) (H x)).re - minMaxValueOn b H L 0) / δ := by
  have h1 := h.sum_one_sub_norm_inner_sq_le hfin hH hT v hv (n := 0)
    (fun i ↦ by rwa [Fin.val_eq_zero i]) hδ0 hδ (x := fun _ ↦ x)
    ⟨fun _ ↦ hx, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
  simpa using h1

include hH in
/-- **The eigenvectors of the truncated operator** for a finite cutoff compatible with `L`: an
orthonormal family of vectors of `L` in the cutoff with `P H x_j = μ_j(p) x_j`. Their energies
`⟨x_j, H x_j⟩` are the numbers `μ_j(p)`. -/
theorem exists_orthonormal_eigenvectors_cutoff {p : κ → Prop} [DecidablePred p]
    (hp : {k | p k}.Finite) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) {n : ℕ}
    (hne : (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) n).Nonempty) :
    ∃ x : Fin (n + 1) → L, Orthonormal ℂ (fun j ↦ toL2Closure b L (x j)) ∧
      ∀ j, (x j : M) ∈ cutoffSpan b p ∧ cutoffEnd b p (H (x j)) =
          (minMaxValueOn b H (L ⊓ cutoffSpan b p) j : ℂ) • (x j : M) ∧
        (basisInner b (x j : M) (H (x j))).re = minMaxValueOn b H (L ⊓ cutoffSpan b p) j := by
  obtain ⟨w, hw, -⟩ := h.exists_hilbertBasis_cutoffOperator hfin hH hT hPL
  have hlev : ∀ i : Fin (n + 1), (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) i).Nonempty := fun i ↦
    hne.mono (minMaxBoundsOn_anti_level (Nat.lt_succ_iff.1 i.isLt))
  have := finiteDimensional_cutoffSpan (b := b) hp
  have : FiniteDimensional ℂ (L ⊓ cutoffSpan b p : Submodule ℂ M) :=
    Submodule.finiteDimensional_of_le inf_le_right
  let K := (L ⊓ cutoffSpan b p).map ((toL2 b).prod (toL2 b ∘ₗ (cutoffEnd b p * H)))
  have hK : IsClosed (K : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ))) := K.isClosed_of_finiteDimensional
  have hex : ∀ j : Fin (n + 1), ∃ x ∈ L ⊓ cutoffSpan b p, toL2 b x = (w ⟨j, hlev j⟩ : ℓ²(κ, ℂ)) ∧
      cutoffEnd b p (H x) = (minMaxValueOn b H (L ⊓ cutoffSpan b p) j : ℂ) • x := fun j ↦ by
    obtain ⟨x, hx, hxw⟩ := mem_of_mem_closure_graph (H := cutoffEnd b p * H)
      (hH := cutoffEnd_mul_mem hH hPL) hK (fun x hx ↦ ⟨x, hx, rfl⟩) (hw ⟨j, hlev j⟩)
    have h1 : toL2 b x = (w ⟨j, hlev j⟩ : ℓ²(κ, ℂ)) := congrArg Prod.fst hxw
    have h2 := congrArg Prod.snd hxw
    refine ⟨x, hx, h1, toL2_injective b ?_⟩
    rw [map_smul]
    refine h2.trans ?_
    rw [h1]
    rfl
  choose x hx hxw hxe using hex
  have hcomp := w.orthonormal.comp
    (fun i : Fin (n + 1) ↦
      (⟨i, hlev i⟩ : {k | (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty}))
    fun i j hij ↦ Fin.ext (congrArg Subtype.val hij)
  have horth : Orthonormal ℂ fun j ↦ toL2 b (x j) := by
    simp only [hxw]
    exact ⟨fun i ↦ hcomp.1 i, fun i j hij ↦ hcomp.2 hij⟩
  refine ⟨fun j ↦ ⟨x j, (hx j).1⟩, ⟨fun i ↦ horth.1 i, fun i j hij ↦ horth.2 hij⟩,
    fun j ↦ ⟨(hx j).2, hxe j, ?_⟩⟩
  have h1 : basisInner b (x j) (H (x j)) = basisInner b (x j) (cutoffEnd b p (H (x j))) := by
    rw [← isAdjoint_cutoffEnd, cutoffEnd_eq_self (hx j).2]
  change (basisInner b (x j) (H (x j))).re = _
  rw [h1, hxe, map_smul, smul_eq_mul, Complex.re_ofReal_mul, re_basisInner_self, horth.1 j, one_pow,
    mul_one]

end IsDiagonalAddTerms

end ManyBody

end
