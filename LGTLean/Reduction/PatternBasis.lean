/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OrthonormalNear
import LGTLean.Reduction.PatternTransport

/-!
# A basis of the low states near the patterns

Let `H = ∑_b h_b + ∑_X V_X` be as in `LGT.PatternGap.exists_isGappedGroundSpaceOn`, with the
patterns `p_i`, `i ∈ ι`, the size `a` of the interaction, the error `η` and the gap `Δ₀` of
`∑_b h_b`.

* `LGT.PatternGap.exists_orthonormal_near_patterns`: **the span of the low eigenvectors has an
  orthonormal basis `φ_i` with `‖φ_i - U* 1_{p_i}‖ ≤ 4 η / ((1 - C a) Δ₀)`**, where `U` is unitary
  and nearly local with the size `C a`.
* `LGT.PatternGap.exists_basis_near_patterns`: **for every bounded `A` near a set `X₀` the matrix
  elements `⟨φ_i, A φ_j⟩` and `⟨1_{p_i}, A 1_{p_j}⟩` differ by at most
  `(C a |X₀| + 8 η / ((1 - C a) Δ₀)) ‖A‖`.** It is the same basis for all `A` and all `X₀`: each
  `φ_i` is a vacuum that looks like the pattern `p_i` everywhere.

The `φ_i` are combinations of eigenvectors whose energies differ by at most `2 η`. They need not be
eigenvectors. The vectors `φ_i` and `1_{p_i}` themselves are not close in a large volume.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X ι : Type*} [Fintype ι] {K : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {E₀ δ Δ : ℝ} {B : ℕ → Set X}

/-- **The distance of an approximate eigenvector from the low eigenvectors.** If
`‖H w - (E₀ + η) w‖ ≤ η ‖w‖` and `2 η < Δ`, then the distance of `w` from its projection `w'` on the
span of the `Ψ_i` is at most `2 η / Δ ‖w‖`. -/
theorem IsGappedGroundSpaceOn.norm_sub_starProjection_le
    [(Submodule.span ℂ (Set.range Ψ)).HasOrthogonalProjection]
    (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {η : ℝ} (hη : 0 ≤ η) (hηΔ : 2 * η < Δ)
    {w φ : ℓ²(X, ℂ)} (hw : w ∈ K) (hφ : ‖φ‖ ≤ η * ‖w‖)
    (hwφ : ∀ x, d x * w x + T w x = (E₀ + η : ℝ) * w x + φ x) :
    ‖(Submodule.span ℂ (Set.range Ψ)).starProjection w - w‖ ≤ 2 * η / Δ * ‖w‖ := by
  set S := Submodule.span ℂ (Set.range Ψ) with hS
  have hSK : S ≤ K := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h.mem i
  set v := S.starProjection w with hv
  have hvS : v ∈ S := S.starProjection_apply_mem w
  set r := w - v with hr
  have hrS : ∀ u ∈ S, ⟪u, r⟫_ℂ = 0 := fun u hu ↦
    (Submodule.mem_orthogonal _ _).1 (S.sub_starProjection_mem_orthogonal w) u hu
  have hrS' : ∀ u ∈ S, ⟪r, u⟫_ℂ = 0 := fun u hu ↦ by
    rw [← inner_conj_symm, hrS u hu, map_zero]
  obtain ⟨z, hzS, hz, -⟩ := h.exists_energy_of_mem_span hvS
  -- the energy of the difference
  have hreq : ∀ x, (((E₀ + η : ℝ) : ℂ) • w + φ - z) x = d x * r x + T r x := fun x ↦ by
    have h1 := hwφ x
    have h2 := hz x
    rw [hr, map_sub]
    change ((E₀ + η : ℝ) : ℂ) * w x + φ x - z x = d x * (w x - v x) + (T w x - T v x)
    rw [← h1, h2]
    ring
  have h1 := h.gap_of_forall_eq hB hmono hex hBK hreq (K.sub_mem hw (hSK hvS)) fun j ↦
    hrS _ (Submodule.subset_span ⟨j, rfl⟩)
  have h2 : ⟪r, w⟫_ℂ = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : w = r + v := (sub_add_cancel w v).symm
    nth_rw 1 [h3]
    rw [inner_add_right, hrS' v hvS, add_zero, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [inner_sub_right, inner_add_right, inner_smul_right, hrS' z hzS, sub_zero, h2, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  have h3 : (⟪r, φ⟫_ℂ).re ≤ ‖r‖ * (η * ‖w‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hφ (norm_nonneg _)))
  have hΔ : 0 < Δ := by linarith
  rw [norm_sub_rev]
  change ‖r‖ ≤ _
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h4 : (Δ - η) * ‖r‖ ≤ η * ‖w‖ := by
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith
  have h5 : Δ / 2 * ‖r‖ ≤ η * ‖w‖ :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h4
  calc ‖r‖ = 2 / Δ * (Δ / 2 * ‖r‖) := by field_simp
    _ ≤ 2 / Δ * (η * ‖w‖) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **An orthonormal basis of the low states near given approximate eigenvectors.** -/
theorem IsGappedGroundSpaceOn.exists_orthonormal_near
    (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {η : ℝ} (hη : 0 ≤ η) (hηΔ : 2 * η < Δ)
    {e : ι → ℓ²(X, ℂ)} (he : Orthonormal ℂ e) (heK : ∀ i, e i ∈ K)
    (hlow : ∀ w ∈ Submodule.span ℂ (Set.range e), ∃ φ : ℓ²(X, ℂ), ‖φ‖ ≤ η * ‖w‖ ∧
      ∀ x, d x * w x + T w x = (E₀ + η : ℝ) * w x + φ x) :
    ∃ φ : ι → ℓ²(X, ℂ), Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
      ∀ i, ‖φ i - e i‖ ≤ 4 * η / Δ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  have hΔ : 0 < Δ := by linarith
  set P := (Submodule.span ℂ (Set.range Ψ)).starProjection with hP
  obtain ⟨φ, h1, h2, h3⟩ := LGT.exists_orthonormal_near (y := fun i ↦ P (e i)) he
    (ε := 2 * η / Δ) (by positivity) (by rwa [div_lt_one hΔ]) fun c ↦ by
      set w := ∑ i, c i • e i with hw
      have hwe : w ∈ Submodule.span ℂ (Set.range e) :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hwK : w ∈ K := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heK i)
      obtain ⟨φ, hφ, hwφ⟩ := hlow w hwe
      have h4 := h.norm_sub_starProjection_le hB hmono hex hBK hη hηΔ hwK hφ hwφ
      have h5 : ∑ i, c i • (P (e i) - e i) = P w - w := by
        simp only [hw, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]
      rw [h5, ← norm_sq_sum_smul_of_orthonormal he c, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  refine ⟨φ, h1, fun i ↦ ?_, fun i ↦ (h3 i).trans (le_of_eq (by ring))⟩
  refine Submodule.span_le.2 ?_ (h2 i)
  rintro _ ⟨j, rfl⟩
  exact Submodule.starProjection_apply_mem _ _

end FluxTail

namespace PatternGap

/-- **A local observable in states near `U* x` and `U* y`**, for a nearly local unitary `U` and
normalized `x`, `y`, `φ`, `φ'`. -/
theorem IsNearlyLocal.norm_inner_sub_le {𝔼 κ : Type*} [DecidableEq 𝔼]
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {s : ℝ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hN : IsNearlyLocal 𝒞 s U)
    (hU : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) {X₀ : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ 𝒞 X, Commute T A) {x y φ φ' : ConfigL2 𝔼 κ} {ε : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hφ : ‖φ‖ = 1) (hφx : ‖φ - star U x‖ ≤ ε)
    (hφy : ‖φ' - star U y‖ ≤ ε) :
    ‖⟪φ, A φ'⟫_ℂ - ⟪x, A y⟫_ℂ‖ ≤ (s * X₀.card + 2 * ε) * ‖A‖ := by
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  have hUs : ‖star U‖ ≤ 1 := by rw [norm_star]; exact norm_le_one_of_mem_unitary hU
  have hUy : ‖star U y‖ ≤ 1 := ((star U).le_opNorm y).trans (by rw [hy, mul_one]; exact hUs)
  have h1 : ⟪star U x, A (star U y)⟫_ℂ - ⟪x, A y⟫_ℂ = ⟪x, (U * A - A * U) (star U y)⟫_ℂ := by
    have h2 : ⟪star U x, A (star U y)⟫_ℂ = ⟪x, U (A (star U y))⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left U _ x
    rw [h2, ← inner_sub_right]
    congr 1
    change _ = U (A (star U y)) - A (U (star U y))
    rw [hU1]
  have h2 : ‖⟪star U x, A (star U y)⟫_ℂ - ⟪x, A y⟫_ℂ‖ ≤ s * X₀.card * ‖A‖ := by
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx, one_mul]
    refine ((U * A - A * U).le_opNorm _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hUy).trans (hN X₀ A hA)
  have h3 : ⟪φ, A φ'⟫_ℂ - ⟪x, A y⟫_ℂ = ⟪φ, A (φ' - star U y)⟫_ℂ + ⟪φ - star U x, A (star U y)⟫_ℂ +
      (⟪star U x, A (star U y)⟫_ℂ - ⟪x, A y⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_left]; ring
  have h4 : ‖⟪φ, A (φ' - star U y)⟫_ℂ‖ ≤ ‖A‖ * ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hφ, one_mul]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hφy (norm_nonneg _))
  have h5 : ‖⟪φ - star U x, A (star U y)⟫_ℂ‖ ≤ ε * ‖A‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hφx ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hφx))
    exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hUy)
  rw [h3]
  refine (norm_add₃_le).trans ?_
  linarith

/-- The functions `U* 1_{p_i}` for different configurations `p_i` are orthonormal. -/
theorem orthonormal_star_ketL2 {X ι : Type*} [DecidableEq ι] {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) {p : ι → X} (hp : Function.Injective p) :
    Orthonormal ℂ fun i ↦ star U (ketL2 (p i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h1 : ⟪star U (ketL2 (p i)), star U (ketL2 (p j))⟫_ℂ =
      ⟪ketL2 (p i), U (star U (ketL2 (p j)))⟫_ℂ := ContinuousLinearMap.adjoint_inner_left U _ _
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  rw [h1, hU1, inner_ketL2, ketL2_apply]
  simp only [hp.eq_iff]

/-- **A basis of the low states near the patterns.** The setting is that of
`LGT.PatternGap.exists_isGappedGroundSpaceOn`; in addition `F` is invariant under the restrictions
to the finite sets `D_M`. Then there are orthonormal eigenvectors `Ψ_i` as there, a unitary operator
`U`, nearly local with the size `C a` (`LGT.PatternGap.IsNearlyLocal`), and an orthonormal basis
`φ_i` of the span of the `Ψ_i` with `‖φ_i - U* 1_{p_i}‖ ≤ 4 η / ((1 - C a) Δ₀)`. The energies `h_b`
near a set `X₀` are small in all low states, as in
`LGT.PatternGap.exists_isGappedGroundSpaceOn`. -/
theorem exists_orthonormal_near_patterns {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] [Fintype ι] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      Function.Injective p → (∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) →
      (∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ) (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
        (φ : ι → ConfigL2 𝔼 κ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧ IsNearlyLocal 𝒞 (C * a) U ∧
        Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
        (∀ i, ‖φ i - star U (ketL2 (p i))‖ ≤ 4 * η / ((1 - C * a) * Δ₀)) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2) := by
  classical
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_isGappedGroundSpaceOn_unitary hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B ι _ _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha p F d' S D Δ₀ η hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ
  obtain ⟨Ψ, E, E₀, U, hΨ, hloc, hU, hN, heF, hlow⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  obtain ⟨φ, h1, h2, h3⟩ := hΨ.exists_orthonormal_near hD hDmono hDex hDF
    (by rw [hη]; positivity) hηΔ (orthonormal_star_ketL2 hU hp) heF hlow
  exact ⟨Ψ, E, E₀, U, φ, hΨ, hU, hN, h1, h2, h3, hloc⟩

/-- **Each vacuum looks like its pattern.** The setting is that of
`LGT.PatternGap.exists_orthonormal_near_patterns`. The span of the low eigenvectors `Ψ_i` has an
orthonormal basis `φ_i` such that for every set `X₀` and every bounded operator `A` that commutes
with the operators in `𝒞_X`, `X ∩ X₀ = ∅`,
`|⟨φ_i, A φ_j⟩ - ⟨1_{p_i}, A 1_{p_j}⟩| ≤ (C a |X₀| + 8 η / ((1 - C a) Δ₀)) ‖A‖`. The energies `h_b`
near a set are small in all low states. -/
theorem exists_basis_near_patterns {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] [Fintype ι] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      Function.Injective p → (∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) →
      (∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ) (φ : ι → ConfigL2 𝔼 κ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
        (∀ (X₀ : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
          (∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ 𝒞 X, Commute T A) → ∀ i j,
            ‖⟪φ i, A (φ j)⟫_ℂ - ⟪ketL2 (p i), A (ketL2 (p j))⟫_ℂ‖ ≤
              (C * a * X₀.card + 8 * η / ((1 - C * a) * Δ₀)) * ‖A‖) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2) := by
  classical
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_orthonormal_near_patterns hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B ι _ _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha p F d' S D Δ₀ η hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ
  obtain ⟨Ψ, E, E₀, U, φ, hΨ, hU, hN, h1, h2, h3, hloc⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha hp
    hpat hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ
  have hk : ∀ i, ‖(ketL2 (p i) : ConfigL2 𝔼 κ)‖ = 1 := fun i ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, inner_ketL2, ketL2_apply]
    simp
  refine ⟨Ψ, E, E₀, φ, hΨ, h1, h2, fun X₀ A hA i j ↦ ?_, hloc⟩
  refine (hN.norm_inner_sub_le hU hA (hk i) (hk j) (h1.1 i) (h3 i) (h3 j)).trans (le_of_eq ?_)
  ring

end PatternGap

end LGT

end
