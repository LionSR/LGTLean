/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FeshbachDiagonal
import LGTLean.Reduction.FeshbachFourthConverse
import LGTLean.Reduction.FeshbachFourthDiagonal

/-!
# Fourth order with a term commuting with the unperturbed part: the converse

`LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add` shows that every eigenvalue of
`H₀ + D + V` in the window `2 |e| ≤ Δ` is close to an eigenvalue of `H_eff + D` on `K = ker H₀`,
when `D` is symmetric, bounded and commutes with `H₀`, and `H_eff` is the fourth-order
effective Hamiltonian. This file proves the converse, with multiplicities: with both spectra
sorted decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is within

  `512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²`

of the `j`-th eigenvalue of `H_eff + D`, `‖V‖ ≤ v`, `‖D‖ ≤ d`, `‖[D, V]‖ ≤ c`,
`4 (v + d) ≤ Δ`, when the orders one and three and the two words of fifth order vanish on `K`
(`abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le`); and exactly the lowest `dim K`
eigenvalues of `H₀ + D + V` lie in the window (`two_mul_abs_eigenvalues_add_le_iff`).

The proof is the variational argument of
`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le` (Courant–Fischer with the
trial vectors `(1 - R V + R V R V)(1 - ½ A) ψ` and `(1 - ½ A) ψ ⊕ Kᗮ`), with `D` shifted by
the comparison level `λ`: `G = D - λ` commutes with `H₀` and with the reduced resolvent `R`,
preserves `K`, and its commutator with `V` is that of `D`. The quadratic form of `H₀ + V + G`
at the trial vector differs from `⟨ψ, (H_eff + G) ψ⟩` by terms bounded by `‖G‖ (v / Δ)⁴` and
`c v / Δ²` (`abs_re_bracket_add_sub_le`). For the lower bound the coupling of the free vector
in `Kᗮ` to `G R V φ` is not absorbed by the gap; it is bounded relative to the energy of `ψ`
above `λ`, since on the span of the eigenvectors below `λ_j` the residual satisfies
`‖T ψ - λ ψ‖² ≤ M (⟨ψ, T ψ⟩ - λ ‖ψ‖²)` (`norm_sub_smul_sq_le_of_mem_span_Iic`).

The declarations here mention no gauge theory, and belong in QICLean with the rest of the
Schrieffer–Wolff comparison of `LGT.Feshbach`; they are stated here while that interface is
unsettled, and move with `LGTLean/Reduction/Feshbach*.lean`.

Sources: Zohar, Cirac and Reznik, arXiv:1303.5040v3, lines 1031–1139 (the loop method with the
electric term, `H₁ = H_E + H_int`, line 1075); arXiv:1503.02312, lines 2367–2379 (the plaquette
at fourth order, the odd orders vanishing); Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011)
2793, arXiv:1105.0675 (the Schrieffer–Wolff series to fourth order).

## Main results

* `LGT.Feshbach.norm_sub_smul_sq_le_of_mem_span_Iic`: the residual on a spectral span is
  controlled by the energy above a level.
* `LGT.Feshbach.re_inner_trial_add_le`, `LGT.Feshbach.le_re_inner_trial_add`: the upper and
  lower variational estimates with a block-diagonal term.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le`: the comparison of sorted
  eigenvalues, with multiplicities.
* `LGT.Feshbach.two_mul_abs_eigenvalues_add_le_iff`: the window holds exactly `dim K`
  eigenvalues.
* `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add`: every eigenvalue of
  `H_eff + D` is close to one of `H₀ + D + V` in the window.
* `LGT.Feshbach.eigenvalues_eq_add_eigenvalues`: the sorted eigenvalues of `c + S`.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

section Relative

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {T : F →ₗ[ℂ] F} {n : ℕ}

/-- **The residual is controlled by the energy above a level, on a spectral span**: on the span
of the eigenvectors `b_k`, `k ≤ j` (eigenvalues sorted decreasingly), if `λ ≤ μ_j` and every
eigenvalue is at most `λ + M`, then `‖T x - λ x‖² ≤ M (⟨x, T x⟩ - λ ‖x‖²)`. -/
theorem norm_sub_smul_sq_le_of_mem_span_Iic (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (j : Fin n) {x : F} (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Iic j)) {l M : ℝ}
    (hl : l ≤ hT.eigenvalues hn j) (hM : ∀ k, hT.eigenvalues hn k ≤ l + M) :
    ‖T x - (l : ℂ) • x‖ ^ 2 ≤ M * (RCLike.re ⟪x, T x⟫_ℂ - l * ‖x‖ ^ 2) := by
  set b := hT.eigenvectorBasis hn
  set μ := hT.eigenvalues hn
  have hb : ∀ k, T (b k) = ((μ k : ℝ) : ℂ) • b k := hT.apply_eigenvectorBasis hn
  have hz : ∀ k, j < k → b.repr x k = 0 := by
    intro k hk
    rw [b.repr_apply_apply]
    refine span_induction (p := fun y _ ↦ ⟪b k, y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      refine b.orthonormal.2 fun h ↦ ?_
      rw [h] at hk
      exact absurd (Set.mem_Iic.mp hi) (not_le.mpr hk)
    · exact inner_zero_right _
    · intro y z _ _ hy hz
      rw [inner_add_right, hy, hz, add_zero]
    · intro a y _ hy
      rw [inner_smul_right, hy, mul_zero]
  rw [show T x - (l : ℂ) • x = _ from b.sub_smul_eq_repr_symm_of_eigen μ hb l x,
    b.norm_sq_repr_symm]
  have hq := b.re_inner_apply_eq_sum_of_eigen μ T hb x
  have hn2 : ‖x‖ ^ 2 = ∑ k, ‖b.repr x k‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [RCLike.re_to_complex, hq, hn2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  by_cases hk : k ≤ j
  · have h0 : 0 ≤ μ k - l := by linarith [hT.eigenvalues_antitone hn hk]
    have h1 : μ k - l ≤ M := by linarith [hM k]
    have h2 : (μ k - l) ^ 2 ≤ M * (μ k - l) := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖b.repr x k‖)
    linarith
  · rw [hz k (not_le.mp hk)]
    simp

end Relative


private theorem norm_inner_le_of' {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⟪x, y⟫_ℂ‖ ≤ a * b :=
  (norm_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

omit [InnerProductSpace ℂ E] in
private theorem norm_le_chain' {f : E → E} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 0 ≤ c)
    {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) : ‖f x‖ ≤ c * b :=
  (hf x).trans (mul_le_mul_of_nonneg_left hx hc)

/-- The real part of a matrix element of a symmetric operator is symmetric. -/
private theorem re_inner_apply_comm {S : E →ₗ[ℂ] E} (hS : S.IsSymmetric) (a b : E) :
    RCLike.re ⟪a, S b⟫_ℂ = RCLike.re ⟪b, S a⟫_ℂ := by
  rw [← hS, ← inner_conj_symm, RCLike.conj_re]

variable [K.HasOrthogonalProjection] {H₀ V R G : E →ₗ[ℂ] E}

/-- **The completed square at fourth order with a block-diagonal term.** For `φ ∈ K`,
`θ ∈ Kᗮ`, `ξ = R V φ`, `ζ = R V ξ`, `y = ξ - ζ` and a symmetric `G` mapping `K` into `K`, the
quadratic form of `H₀ + V + G` at `x = φ - ξ + ζ + θ` is
`⟨φ, (B + C) φ⟩ + ⟨ζ, V ζ⟩ + ⟨φ, G φ⟩ + ⟨y, G y⟩ + ⟨θ, (H₀ + V + G) θ⟩ + 2 ⟨θ, V ζ⟩
- 2 ⟨θ, G y⟩` (real parts). Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem re_inner_add_apply_eq_fourth (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hG : G.IsSymmetric) (hGK : ∀ x ∈ K, G x ∈ K) (hK : ∀ x ∈ K, H₀ x = 0)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {φ θ : E} (hφ : φ ∈ K)
    (hθ : θ ∈ Kᗮ) :
    RCLike.re ⟪φ - R (V φ) + R (V (R (V φ))) + θ,
        (H₀ + V + G) (φ - R (V φ) + R (V (R (V φ))) + θ)⟫_ℂ =
      RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ +
        RCLike.re ⟪R (V (R (V φ))), V (R (V (R (V φ))))⟫_ℂ + RCLike.re ⟪φ, G φ⟫_ℂ +
        RCLike.re ⟪R (V φ) - R (V (R (V φ))), G (R (V φ) - R (V (R (V φ))))⟫_ℂ +
        RCLike.re ⟪θ, (H₀ + V + G) θ⟫_ℂ +
        2 * RCLike.re ⟪θ, V (R (V (R (V φ))))⟫_ℂ -
        2 * RCLike.re ⟪θ, G (R (V φ) - R (V (R (V φ))))⟫_ℂ := by
  have hid := inner_add_apply_eq_fourth hH₀ hV hK hR h1 h3 hφ hθ
  have hy : R (V φ) - R (V (R (V φ))) ∈ Kᗮ := sub_mem (hR _).1 (hR _).1
  have hu : θ - (R (V φ) - R (V (R (V φ)))) ∈ Kᗮ := sub_mem hθ hy
  have hx : φ - R (V φ) + R (V (R (V φ))) + θ = φ + (θ - (R (V φ) - R (V (R (V φ))))) := by
    abel
  obtain ⟨e1, e2⟩ := inner_apply_eq_zero_of_mem_orthogonal hG hGK hφ hθ
  obtain ⟨e3, e4⟩ := inner_apply_eq_zero_of_mem_orthogonal hG hGK hφ hy
  have hsplit : ∀ x, (H₀ + V + G) x = (H₀ + V) x + G x := fun x ↦ rfl
  rw [hsplit, inner_add_right, map_add, hid, hx]
  generalize R (V (R (V φ))) = ζ at hy hu e3 e4 ⊢
  generalize R (V φ) - ζ = y at hy hu e3 e4 ⊢
  have s1 := re_inner_apply_comm hV ζ θ
  have s2 := re_inner_apply_comm hG y θ
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    e1, e2, e3, e4, hsplit, LinearMap.add_apply]
  linarith

/-- **The block-diagonal term under the dressing.** For `ψ ∈ K`, its dressing
`φ = ψ - ½ A ψ`, `ξ = R V φ`, `ζ = R V ξ` and a symmetric `G` mapping `K` into `K` and commuting
with `R`, with `‖G‖ ≤ g`, `‖G V - V G‖ ≤ c`, `‖V‖ ≤ v`, `‖R‖ ≤ r`, `w = v r`, `4 w ≤ 1` and
`P V R² V R V P = 0`, the quadratic form of `G` at `φ - ξ + ζ` is that at `ψ` up to
`(3 g w⁴ + 3 c v r²) ‖ψ‖²`: the normalization of the dressing absorbs the first order of `G`
in `A`, up to commutators `[G, V]`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_re_inner_dressing_add_sub_le (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0) (hG : G.IsSymmetric)
    (hGK : ∀ x ∈ K, G x ∈ K) (hGR : ∀ x, G (R x) = R (G x)) {v r w g c : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) (hg0 : 0 ≤ g) (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖) {ψ φ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) :
    |RCLike.re ⟪φ, G φ⟫_ℂ +
        RCLike.re ⟪R (V φ) - R (V (R (V φ))), G (R (V φ) - R (V (R (V φ))))⟫_ℂ -
        RCLike.re ⟪ψ, G ψ⟫_ℂ| ≤ (3 * g * w ^ 4 + 3 * (c * v * r ^ 2)) * ‖ψ‖ ^ 2 := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hA := isSymmetric_admixture hH₀ hV hR
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hGφK := hGK φ hφK
  have hP : ∀ x ∈ K, ∀ y, ⟪x, K.starProjection y⟫_ℂ = ⟪x, y⟫_ℂ := fun x hx y ↦ by
    rw [← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hx]
  have hd1 := norm_sq_dressing_le hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ
  -- the matrix elements through `R V`
  have hRV : ∀ x y, ⟪R (V x), R y⟫_ℂ = ⟪x, V (R (R y))⟫_ℂ := fun x y ↦ by rw [hRs, hV]
  have i1 : ⟪R (V φ), G (R (V φ))⟫_ℂ = ⟪φ, admixture K V R (G φ)⟫_ℂ +
      ⟪φ, V (R (R (G (V φ) - V (G φ))))⟫_ℂ := by
    rw [hGR, hRV, admixture_apply, starProjection_eq_self_iff.mpr hGφK, hP φ hφK,
      ← inner_add_right]
    congr 1
    simp only [map_sub]
    abel
  have i2 : ⟪R (V φ), G (R (V (R (V φ))))⟫_ℂ =
      ⟪φ, V (R (R (G (V (R (V φ))) - V (G (R (V φ))))))⟫_ℂ +
        ⟪φ, V (R (R (V (R (G (V φ) - V (G φ))))))⟫_ℂ := by
    have h0 : ⟪φ, V (R (R (V (R (V (G φ))))))⟫_ℂ = 0 := by
      rw [← hP φ hφK, h3R _ hGφK, inner_zero_right]
    have e : V (R (R (G (V (R (V φ)))))) = V (R (R (V (R (V (G φ)))))) +
        (V (R (R (G (V (R (V φ))) - V (G (R (V φ)))))) +
          V (R (R (V (R (G (V φ) - V (G φ))))))) := by
      simp only [map_sub, hGR]
      abel
    rw [hGR, hRV, e, inner_add_right, h0, zero_add, inner_add_right]
  -- norm bounds
  set p := ‖φ‖ with hp
  set q := ‖ψ‖ with hq
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hRV1 : ∀ x : E, ‖R (V x)‖ ≤ w * ‖x‖ := fun x ↦
    (norm_le_chain' hRb hr (hv x)).trans_eq (by rw [hw]; ring)
  have hξ : ‖R (V φ)‖ ≤ w * p := hRV1 φ
  have hζ : ‖R (V (R (V φ)))‖ ≤ w ^ 2 * p :=
    (norm_le_chain' hRV1 hw0 hξ).trans_eq (by ring)
  have b1 : ‖⟪φ, V (R (R (G (V φ) - V (G φ))))⟫_ℂ‖ ≤ p * (c * v * r ^ 2 * p) :=
    norm_inner_le_of' le_rfl ((norm_le_chain' hv hv0 (norm_le_chain' hRb hr
      (norm_le_chain' hRb hr (hc φ)))).trans_eq (by ring))
  have b2 : ‖⟪φ, V (R (R (G (V (R (V φ))) - V (G (R (V φ))))))⟫_ℂ‖ ≤
      p * (c * v * r ^ 2 * w * p) :=
    norm_inner_le_of' le_rfl ((norm_le_chain' hv hv0 (norm_le_chain' hRb hr
      (norm_le_chain' hRb hr ((hc _).trans (mul_le_mul_of_nonneg_left hξ hc0))))).trans_eq
      (by ring))
  have b3 : ‖⟪φ, V (R (R (V (R (G (V φ) - V (G φ))))))⟫_ℂ‖ ≤
      p * (c * v * r ^ 2 * w * p) :=
    norm_inner_le_of' le_rfl ((norm_le_chain' hv hv0 (norm_le_chain' hRb hr
      (norm_le_chain' hRV1 hw0 (norm_le_chain' hRb hr (hc φ))))).trans_eq (by ring))
  have b4 : ‖⟪R (V (R (V φ))), G (R (V (R (V φ))))⟫_ℂ‖ ≤ (w ^ 2 * p) * (g * (w ^ 2 * p)) :=
    norm_inner_le_of' hζ (norm_le_chain' hGb hg0 hζ)
  -- the dressing identity
  set a := admixture K V R ψ with ha_def
  have hc2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  have f1 : ⟪ψ, admixture K V R (G ψ)⟫_ℂ = ⟪a, G ψ⟫_ℂ := (hA _ _).symm
  have f2 : ⟪ψ, admixture K V R (G a)⟫_ℂ = ⟪a, G a⟫_ℂ := (hA _ _).symm
  have f3 : ⟪a, admixture K V R (G ψ)⟫_ℂ = ⟪admixture K V R a, G ψ⟫_ℂ := (hA _ _).symm
  have key : ⟪φ, G φ⟫_ℂ + ⟪φ, admixture K V R (G φ)⟫_ℂ - ⟪ψ, G ψ⟫_ℂ =
      (2⁻¹ : ℂ) * (⟪a, G ψ⟫_ℂ - ⟪ψ, G a⟫_ℂ) + (-(4⁻¹ : ℂ) * ⟪a, G a⟫_ℂ -
        2⁻¹ * ⟪admixture K V R a, G ψ⟫_ℂ + 4⁻¹ * ⟪a, admixture K V R (G a)⟫_ℂ) := by
    rw [hφ]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hc2]
    linear_combination f1 - (2⁻¹ : ℂ) * f2 - (2⁻¹ : ℂ) * f3
  have hanti : RCLike.re ((2⁻¹ : ℂ) * (⟪a, G ψ⟫_ℂ - ⟪ψ, G a⟫_ℂ)) = 0 := by
    have h := re_inner_apply_comm hG a ψ
    simp only [RCLike.re_to_complex] at h ⊢
    simp [Complex.mul_re, h]
  have ha : ‖a‖ ≤ w ^ 2 * q :=
    (norm_admixture_apply_le hv0 hv hr hRb ψ).trans_eq (by rw [hw])
  have hAb : ∀ x, ‖admixture K V R x‖ ≤ w ^ 2 * ‖x‖ := fun x ↦
    (norm_admixture_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have t1 : ‖⟪a, G a⟫_ℂ‖ ≤ (w ^ 2 * q) * (g * (w ^ 2 * q)) :=
    norm_inner_le_of' ha (norm_le_chain' hGb hg0 ha)
  have t2 : ‖⟪admixture K V R a, G ψ⟫_ℂ‖ ≤ (w ^ 2 * (w ^ 2 * q)) * (g * q) :=
    norm_inner_le_of' (norm_le_chain' hAb hw2 ha) (hGb ψ)
  have t3 : ‖⟪a, admixture K V R (G a)⟫_ℂ‖ ≤ (w ^ 2 * q) * (w ^ 2 * (g * (w ^ 2 * q))) :=
    norm_inner_le_of' ha (norm_le_chain' hAb hw2 (norm_le_chain' hGb hg0 ha))
  have hZ : |RCLike.re (-(4⁻¹ : ℂ) * ⟪a, G a⟫_ℂ - 2⁻¹ * ⟪admixture K V R a, G ψ⟫_ℂ +
      4⁻¹ * ⟪a, admixture K V R (G a)⟫_ℂ)| ≤ g * w ^ 4 * q ^ 2 := by
    refine (RCLike.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    simp only [norm_mul, norm_neg, show ‖(4⁻¹ : ℂ)‖ = 1 / 4 by norm_num,
      show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
    have hw16 : w ^ 2 ≤ 1 / 16 := by nlinarith
    have e : 0 ≤ g * w ^ 4 * q ^ 2 := by positivity
    have e2 : g * w ^ 4 * q ^ 2 * w ^ 2 ≤ g * w ^ 4 * q ^ 2 * (1 / 16) :=
      mul_le_mul_of_nonneg_left hw16 e
    nlinarith
  -- assembling
  have hsplit : RCLike.re ⟪R (V φ) - R (V (R (V φ))), G (R (V φ) - R (V (R (V φ))))⟫_ℂ =
      RCLike.re ⟪R (V φ), G (R (V φ))⟫_ℂ - 2 * RCLike.re ⟪R (V φ), G (R (V (R (V φ))))⟫_ℂ +
        RCLike.re ⟪R (V (R (V φ))), G (R (V (R (V φ))))⟫_ℂ := by
    have s := re_inner_apply_comm hG (R (V (R (V φ)))) (R (V φ))
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith
  have hre : RCLike.re ⟪φ, G φ⟫_ℂ +
      RCLike.re ⟪R (V φ) - R (V (R (V φ))), G (R (V φ) - R (V (R (V φ))))⟫_ℂ -
        RCLike.re ⟪ψ, G ψ⟫_ℂ =
      RCLike.re (-(4⁻¹ : ℂ) * ⟪a, G a⟫_ℂ - 2⁻¹ * ⟪admixture K V R a, G ψ⟫_ℂ +
        4⁻¹ * ⟪a, admixture K V R (G a)⟫_ℂ) +
      RCLike.re ⟪φ, V (R (R (G (V φ) - V (G φ))))⟫_ℂ -
      2 * (RCLike.re ⟪φ, V (R (R (G (V (R (V φ))) - V (G (R (V φ))))))⟫_ℂ +
        RCLike.re ⟪φ, V (R (R (V (R (G (V φ) - V (G φ))))))⟫_ℂ) +
      RCLike.re ⟪R (V (R (V φ))), G (R (V (R (V φ))))⟫_ℂ := by
    have hk := congrArg RCLike.re key
    rw [map_sub, map_add, map_add, hanti, zero_add] at hk
    rw [hsplit, i1, i2, map_add, map_add]
    linarith
  rw [hre]
  have r1 := (RCLike.abs_re_le_norm _).trans b1
  have r2 := (RCLike.abs_re_le_norm _).trans b2
  have r3 := (RCLike.abs_re_le_norm _).trans b3
  have r4 := (RCLike.abs_re_le_norm _).trans b4
  set κ := c * v * r ^ 2
  have hκ : 0 ≤ κ := by positivity
  have hp2 : p ^ 2 ≤ 9 / 8 * q ^ 2 := hd1
  have hb : |RCLike.re ⟪φ, V (R (R (G (V φ) - V (G φ))))⟫_ℂ -
      2 * (RCLike.re ⟪φ, V (R (R (G (V (R (V φ))) - V (G (R (V φ))))))⟫_ℂ +
        RCLike.re ⟪φ, V (R (R (V (R (G (V φ) - V (G φ))))))⟫_ℂ) +
      RCLike.re ⟪R (V (R (V φ))), G (R (V (R (V φ))))⟫_ℂ| ≤ (2 * κ + g * w ^ 4) * p ^ 2 := by
    have hwκ : κ * w * p ^ 2 ≤ κ * (1 / 4) * p ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hκ) (sq_nonneg p)
    rw [abs_le] at r1 r2 r3 r4 ⊢
    constructor <;> linarith
  have hb' : (2 * κ + g * w ^ 4) * p ^ 2 ≤ (2 * κ + g * w ^ 4) * (9 / 8 * q ^ 2) :=
    mul_le_mul_of_nonneg_left hp2 (by positivity)
  have hgw : 0 ≤ g * w ^ 4 * q ^ 2 := by positivity
  have hκq : 0 ≤ κ * q ^ 2 := by positivity
  rw [abs_le] at hZ hb ⊢
  constructor <;> linarith

/-- **The bracket of the variational comparison with a block-diagonal term.** Under the
hypotheses of `LGT.Feshbach.abs_re_inner_dressing_add_sub_le`, with moreover `P V P = 0`,
`P V R V R V P = 0` and the fifth order `P V R V R V R V R V P = 0`, the terms of the completed
square without `θ` are `⟨ψ, (H_eff + G) ψ⟩` up to `(2 v w⁵ + 3 g w⁴ + 3 c v r²) ‖ψ‖²`. -/
theorem abs_re_bracket_add_sub_le (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    (hG : G.IsSymmetric) (hGK : ∀ x ∈ K, G x ∈ K) (hGR : ∀ x, G (R x) = R (G x))
    {v r w g c : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (hw4 : 4 * w ≤ 1) (hg0 : 0 ≤ g)
    (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c) (hc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖)
    {ψ φ : E} (hψ : ψ ∈ K) (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) :
    |RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ +
        RCLike.re ⟪R (V (R (V φ))), V (R (V (R (V φ))))⟫_ℂ + RCLike.re ⟪φ, G φ⟫_ℂ +
        RCLike.re ⟪R (V φ) - R (V (R (V φ))), G (R (V φ) - R (V (R (V φ))))⟫_ℂ -
        RCLike.re ⟪ψ, fourthOrder K V R ψ + G ψ⟫_ℂ| ≤
      (2 * v * w ^ 5 + 3 * g * w ^ 4 + 3 * (c * v * r ^ 2)) * ‖ψ‖ ^ 2 := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have h5' : RCLike.re ⟪R (V (R (V φ))), V (R (V (R (V φ))))⟫_ℂ = 0 := by
    have hP : ∀ y, ⟪φ, K.starProjection y⟫_ℂ = ⟪φ, y⟫_ℂ := fun y ↦ by
      rw [← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hφK]
    rw [hRs, hV, hRs, hV, ← hP, h5 φ hφK, inner_zero_right, map_zero]
  have hd := abs_re_inner_dressing_sub_le hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ
  have hb := abs_re_inner_dressing_add_sub_le hH₀ hV hR h3R hG hGK hGR hv0 hv hr hRb hw hw4
    hg0 hGb hc0 hc hψ hφ
  rw [h5', inner_add_right (𝕜 := ℂ) ψ (fourthOrder K V R ψ) (G ψ), map_add]
  rw [abs_le] at hd hb ⊢
  constructor <;> linarith

/-- **The lower variational estimate with a block-diagonal term.** Under the hypotheses of
`LGT.Feshbach.abs_re_bracket_add_sub_le`, let `H₀ + V + G ≥ Δ' > 0` on `Kᗮ`. For `ψ ∈ K`, its
dressing `φ`, and every `θ ∈ Kᗮ`, the vector `x = φ - R V φ + R V R V φ + θ` has
`⟨x, (H₀ + V + G) x⟩ ≥ ⟨ψ, (H_eff + G) ψ⟩ - U ‖ψ‖² - (β ‖ψ‖ + γ ‖G ψ‖)² / Δ'`, with
`U = 2 v w⁵ + 3 g w⁴ + 3 c v r²`, `β = 2 v w² + g w³ + 2 c r` and `γ = 5 w / 4`. The last term is
the coupling of `θ` to `G R V φ`, which the gap does not absorb; it is small relative to the
energy `‖G ψ‖` of `G` on `ψ`. -/
theorem le_re_inner_trial_add (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hV : V.IsSymmetric) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    (hG : G.IsSymmetric) (hGK : ∀ x ∈ K, G x ∈ K) (hGR : ∀ x, G (R x) = R (G x))
    {v r w g c Δ' : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (hw4 : 4 * w ≤ 1) (hg0 : 0 ≤ g)
    (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c) (hc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖)
    (hΔ' : 0 < Δ') (hgapG : ∀ x ∈ Kᗮ, Δ' * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + V + G) x⟫_ℂ)
    {ψ φ θ : E} (hψ : ψ ∈ K) (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) (hθ : θ ∈ Kᗮ) :
    RCLike.re ⟪ψ, fourthOrder K V R ψ + G ψ⟫_ℂ -
        (2 * v * w ^ 5 + 3 * g * w ^ 4 + 3 * (c * v * r ^ 2)) * ‖ψ‖ ^ 2 -
        ((2 * v * w ^ 2 + g * w ^ 3 + 2 * c * r) * ‖ψ‖ + 5 / 4 * w * ‖G ψ‖) ^ 2 / Δ' ≤
      RCLike.re ⟪φ - R (V φ) + R (V (R (V φ))) + θ,
        (H₀ + V + G) (φ - R (V φ) + R (V (R (V φ))) + θ)⟫_ℂ := by
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hid := re_inner_add_apply_eq_fourth hH₀ hV hG hGK hK hR h1 h3 hφK hθ
  have hb := (abs_le.mp (abs_re_bracket_add_sub_le hH₀ hV hR h3R h5 hG hGK hGR hv0 hv hr hRb
    hw hw4 hg0 hGb hc0 hc hψ hφ)).1
  rw [hid]
  -- norms
  set p := ‖φ‖ with hp
  set q := ‖ψ‖ with hq
  set t := ‖θ‖ with ht
  set n' := ‖G ψ‖ with hn'
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hn0 : 0 ≤ n' := norm_nonneg _
  have hp2 : p ^ 2 ≤ 9 / 8 * q ^ 2 := norm_sq_dressing_le hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ
  have hpq : p ≤ 17 / 16 * q := by nlinarith
  have hRV1 : ∀ x : E, ‖R (V x)‖ ≤ w * ‖x‖ := fun x ↦
    (norm_le_chain' hRb hr (hv x)).trans_eq (by rw [hw]; ring)
  have hRc : ∀ x : E, ‖R (G (V x) - V (G x))‖ ≤ r * c * ‖x‖ := fun x ↦
    (norm_le_chain' hRb hr (hc x)).trans_eq (by ring)
  have hξ : ‖R (V φ)‖ ≤ w * p := hRV1 φ
  have hζ : ‖R (V (R (V φ)))‖ ≤ w ^ 2 * p :=
    (norm_le_chain' hRV1 hw0 hξ).trans_eq (by ring)
  -- `G φ`
  have ha : ‖admixture K V R ψ‖ ≤ w ^ 2 * q :=
    (norm_admixture_apply_le hv0 hv hr hRb ψ).trans_eq (by rw [hw])
  have hGφ : ‖G φ‖ ≤ n' + 1 / 2 * (g * (w ^ 2 * q)) := by
    rw [hφ, map_sub, map_smul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_le_chain' hGb hg0 ha) (by norm_num)
  -- `G y` through commutators
  have hGy : G (R (V φ) - R (V (R (V φ)))) =
      R (V (G φ)) - R (V (R (V (G φ)))) + R (G (V φ) - V (G φ)) -
        R (V (R (G (V φ) - V (G φ)))) - R (G (V (R (V φ))) - V (G (R (V φ)))) := by
    simp only [map_sub, hGR]
    abel
  have hGyb : ‖G (R (V φ) - R (V (R (V φ))))‖ ≤
      (w + w ^ 2) * ‖G φ‖ + (1 + 2 * w) * (r * c * p) := by
    rw [hGy]
    have e1 := hRV1 (G φ)
    have e2 := (norm_le_chain' hRV1 hw0 (hRV1 (G φ))).trans_eq (by ring : w * (w * ‖G φ‖) =
      w ^ 2 * ‖G φ‖)
    have e3 := hRc φ
    have e4 := norm_le_chain' hRV1 hw0 (hRc φ)
    have e5 := (hRc (R (V φ))).trans (mul_le_mul_of_nonneg_left hξ (by positivity))
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl) |>.trans ?_
    nlinarith
  have hVζ : ‖V (R (V (R (V φ))))‖ ≤ v * (w ^ 2 * p) := norm_le_chain' hv hv0 hζ
  have c1 : |RCLike.re ⟪θ, V (R (V (R (V φ))))⟫_ℂ| ≤ t * (v * (w ^ 2 * p)) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of' le_rfl hVζ)
  have c2 : |RCLike.re ⟪θ, G (R (V φ) - R (V (R (V φ))))⟫_ℂ| ≤
      t * ((w + w ^ 2) * ‖G φ‖ + (1 + 2 * w) * (r * c * p)) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of' le_rfl hGyb)
  -- the coefficient of `t`
  set m := (2 * v * w ^ 2 + g * w ^ 3 + 2 * c * r) * q + 5 / 4 * w * n' with hm
  have hw1 : w ≤ 1 / 4 := by linarith
  have hcoef : v * (w ^ 2 * p) + ((w + w ^ 2) * ‖G φ‖ + (1 + 2 * w) * (r * c * p)) ≤ m := by
    have hvw : 0 ≤ v * w ^ 2 := by positivity
    have k1 : v * (w ^ 2 * p) ≤ 2 * v * w ^ 2 * q := by
      have := mul_le_mul_of_nonneg_left hpq hvw
      have := mul_nonneg hvw hq0
      linarith
    have k2 : (w + w ^ 2) * ‖G φ‖ ≤ 5 / 4 * w * n' + g * w ^ 3 * q := by
      have hww : w + w ^ 2 ≤ 5 / 4 * w := by
        have := mul_le_mul_of_nonneg_right hw1 hw0
        linarith
      have := mul_le_mul hww hGφ (norm_nonneg _) (by positivity)
      have := mul_nonneg (mul_nonneg hg0 (pow_nonneg hw0 3)) hq0
      linarith
    have k3 : (1 + 2 * w) * (r * c * p) ≤ 2 * c * r * q := by
      have h1 : (1 + 2 * w) ≤ 3 / 2 := by linarith
      have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ r * c))
        (by positivity) (by norm_num)
      have := mul_nonneg (mul_nonneg hr hc0) hq0
      linarith
    rw [hm]
    linarith
  have hm0 : 0 ≤ m := by positivity
  have hsq : 0 ≤ (Δ' * t - m) ^ 2 / Δ' := by positivity
  have hsq' : (Δ' * t - m) ^ 2 / Δ' = Δ' * t ^ 2 - 2 * t * m + m ^ 2 / Δ' := by
    field_simp
    ring
  have hgθ := hgapG θ hθ
  rw [← ht] at hgθ
  have hc1 := (abs_le.mp c1).1
  have hc2 := (abs_le.mp c2).2
  have htm := mul_le_mul_of_nonneg_left hcoef ht0
  linarith

/-- **The upper variational estimate with a block-diagonal term**: under the hypotheses of
`LGT.Feshbach.abs_re_bracket_add_sub_le`, the trial vector `x = φ - R V φ + R V R V φ` built from
the dressing `φ` of `ψ ∈ K` has `⟨x, (H₀ + V + G) x⟩ ≤ ⟨ψ, (H_eff + G) ψ⟩ + U ‖ψ‖²`, with
`U = 2 v w⁵ + 3 g w⁴ + 3 c v r²`. -/
theorem re_inner_trial_add_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hV : V.IsSymmetric) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    (hG : G.IsSymmetric) (hGK : ∀ x ∈ K, G x ∈ K) (hGR : ∀ x, G (R x) = R (G x))
    {v r w g c : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (hw4 : 4 * w ≤ 1) (hg0 : 0 ≤ g)
    (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c) (hc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖)
    {ψ φ : E} (hψ : ψ ∈ K) (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) :
    RCLike.re ⟪φ - R (V φ) + R (V (R (V φ))), (H₀ + V + G) (φ - R (V φ) + R (V (R (V φ))))⟫_ℂ ≤
      RCLike.re ⟪ψ, fourthOrder K V R ψ + G ψ⟫_ℂ +
        (2 * v * w ^ 5 + 3 * g * w ^ 4 + 3 * (c * v * r ^ 2)) * ‖ψ‖ ^ 2 := by
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hid := re_inner_add_apply_eq_fourth hH₀ hV hG hGK hK hR h1 h3 hφK (zero_mem Kᗮ)
  simp only [add_zero, map_zero, inner_zero_left, inner_zero_right, mul_zero, sub_zero] at hid
  have hb := (abs_le.mp (abs_re_bracket_add_sub_le hH₀ hV hR h3R h5 hG hGK hGR hv0 hv hr hRb
    hw hw4 hg0 hGb hc0 hc hψ hφ)).2
  rw [hid]
  linarith

/-- The trial vector `φ - R V φ + R V R V φ + θ`, `θ ∈ Kᗮ`, has norm at least that of the dressing
`φ = ψ - ½ A ψ`, and `‖φ‖² ≥ 15/16 ‖ψ‖²` when `4 w ≤ 1`. -/
theorem norm_sq_le_norm_sq_trial (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    {v r w : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (hw4 : 4 * w ≤ 1) {ψ φ θ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) (hθ : θ ∈ Kᗮ) :
    15 / 16 * ‖ψ‖ ^ 2 ≤ ‖φ - R (V φ) + R (V (R (V φ))) + θ‖ ^ 2 := by
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hu : θ - (R (V φ) - R (V (R (V φ)))) ∈ Kᗮ := sub_mem hθ (sub_mem (hR _).1 (hR _).1)
  have hnorm : ‖φ - R (V φ) + R (V (R (V φ))) + θ‖ ^ 2 =
      ‖φ‖ ^ 2 + ‖θ - (R (V φ) - R (V (R (V φ))))‖ ^ 2 := by
    rw [show φ - R (V φ) + R (V (R (V φ))) + θ = φ + (θ - (R (V φ) - R (V (R (V φ))))) by abel,
      norm_add_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal hφK hu]
    simp
  have ha : ‖admixture K V R ψ‖ ≤ w ^ 2 * ‖ψ‖ :=
    (norm_admixture_apply_le hv0 hv hr hRb ψ).trans_eq (by rw [hw])
  have hφ' : 31 / 32 * ‖ψ‖ ≤ ‖φ‖ := by
    have h := norm_sub_norm_le ψ ((2⁻¹ : ℂ) • admixture K V R ψ)
    rw [← hφ, norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num] at h
    have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
    have := mul_le_mul_of_nonneg_right hw2 (norm_nonneg ψ)
    nlinarith
  rw [hnorm]
  nlinarith [sq_nonneg ‖θ - (R (V φ) - R (V (R (V φ))))‖, norm_nonneg ψ]

section Shift

variable {D : E →ₗ[ℂ] E}

omit [K.HasOrthogonalProjection] in
/-- The real part of `⟨x, y + (D - λ) x⟩` is that of `⟨x, y + D x⟩` minus `λ ‖x‖²`. -/
theorem re_inner_add_sub_smul_apply (l : ℝ) (x y : E) :
    RCLike.re ⟪x, y + (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x⟫_ℂ =
      RCLike.re ⟪x, y + D x⟫_ℂ - l * ‖x‖ ^ 2 := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
    inner_sub_right, inner_smul_right, map_add, map_sub]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

omit [K.HasOrthogonalProjection] in
/-- The quadratic form of `H₀ + V + (D - λ)` is that of `H₀ + D + V` minus `λ ‖x‖²`. -/
theorem re_inner_add_add_sub_smul_apply (l : ℝ) (x : E) :
    RCLike.re ⟪x, (H₀ + V + (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E)) x⟫_ℂ =
      RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ - l * ‖x‖ ^ 2 := by
  have e : (H₀ + D + V) x = (H₀ + V) x + D x := by simp only [LinearMap.add_apply]; abel
  rw [LinearMap.add_apply, re_inner_add_sub_smul_apply, e]

omit [K.HasOrthogonalProjection] in
/-- `D - λ` is symmetric when `D` is and `λ` is real. -/
theorem isSymmetric_sub_smul (hD : D.IsSymmetric) (l : ℝ) :
    (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, hD x y, Complex.conj_ofReal]

omit [K.HasOrthogonalProjection] in
/-- `‖(D - λ) x‖ ≤ (d + |λ|) ‖x‖`. -/
theorem norm_sub_smul_apply_le {d : ℝ} (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (l : ℝ) (x : E) :
    ‖(D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x‖ ≤ (d + |l|) * ‖x‖ := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  linarith [hd x]

omit [K.HasOrthogonalProjection] in
/-- Shifting `D` by a scalar does not change its commutator with `V`. -/
theorem sub_smul_commutator_apply (l : ℝ) (x : E) :
    (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) (V x) -
        V ((D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x) = D (V x) - V (D x) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
  abel

end Shift

/-- The dimensionless inequality behind the choice of the error: with `w = v / Δ`,
`δ = d / Δ`, `z = c / Δ²`, `e = ε / Δ` and `g` the norm of `D - λ` over `Δ`. -/
private theorem scalar_aux {w δ z e g : ℝ} (hw0 : 0 ≤ w) (hδ0 : 0 ≤ δ) (hz0 : 0 ≤ z)
    (hwδ : w + δ ≤ 1 / 4) (hz : z ≤ 2 * δ * w)
    (he : e = 512 * w ^ 6 + 32 * δ * w ^ 4 + 64 * z * w) (hg0 : 0 ≤ g)
    (hg : g ≤ 2 * δ + 9 / 8 * w ^ 2 + e) :
    4 * (5 / 4 * w) ^ 2 * (2 * δ + 9 / 4 * w ^ 2 + e) ≤ 1 / 2 ∧
    2 * w ^ 6 + 3 * g * w ^ 4 + 3 * z * w + 4 * (109 / 32 * w ^ 3 + g * w ^ 3 + 2 * z) ^ 2 ≤
      e * (1 - 4 * (5 / 4 * w) ^ 2 * (2 * δ + 9 / 4 * w ^ 2 + e)) := by
  have hw1 : w ≤ 1 / 4 := by linarith
  have hδ1 : δ ≤ 1 / 4 := by linarith
  have hwδ' : w * δ ≤ 1 / 64 := by nlinarith [sq_nonneg (w - δ)]
  have hw2 : w ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hw0 hw1 2).trans_eq (by norm_num)
  have hw4 : w ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ hw0 hw1 4).trans_eq (by norm_num)
  have hw6 : w ^ 6 ≤ 1 / 4096 := (pow_le_pow_left₀ hw0 hw1 6).trans_eq (by norm_num)
  have hw2δ : w ^ 2 * δ ≤ 1 / 256 := by
    nlinarith [mul_le_mul hw1 hwδ' (mul_nonneg hw0 hδ0) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hzw : z * w ≤ 1 / 128 := by nlinarith [mul_le_mul_of_nonneg_right hz hw0]
  have hδw4 : δ * w ^ 4 ≤ 1 / 1024 := by
    nlinarith [mul_le_mul hδ1 hw4 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 2 / 3 := by rw [he]; linarith
  have hg2 : g ≤ 2 := by linarith
  have hX : 4 * (5 / 4 * w) ^ 2 * (2 * δ + 9 / 4 * w ^ 2 + e) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw2 he0]
  refine ⟨hX, ?_⟩
  have hR : e / 2 ≤ e * (1 - 4 * (5 / 4 * w) ^ 2 * (2 * δ + 9 / 4 * w ^ 2 + e)) := by
    nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤
      1 / 2 - 4 * (5 / 4 * w) ^ 2 * (2 * δ + 9 / 4 * w ^ 2 + e))]
  have hsq : (109 / 32 * w ^ 3 + g * w ^ 3 + 2 * z) ^ 2 ≤
      3 * ((109 / 32 * w ^ 3) ^ 2 + (g * w ^ 3) ^ 2 + (2 * z) ^ 2) := by
    nlinarith [sq_nonneg (109 / 32 * w ^ 3 - g * w ^ 3), sq_nonneg (g * w ^ 3 - 2 * z),
      sq_nonneg (109 / 32 * w ^ 3 - 2 * z)]
  have hgw6 : (g * w ^ 3) ^ 2 ≤ 1 / 8 * (g * w ^ 4) := by
    have a : g * (g * w ^ 6) ≤ 2 * (g * w ^ 6) :=
      mul_le_mul_of_nonneg_right hg2 (by positivity)
    have b : g * w ^ 4 * w ^ 2 ≤ g * w ^ 4 * (1 / 16) :=
      mul_le_mul_of_nonneg_left hw2 (by positivity)
    have e1 : (g * w ^ 3) ^ 2 = g * (g * w ^ 6) := by ring
    have e2 : g * w ^ 4 * w ^ 2 = g * w ^ 6 := by ring
    linarith
  have hz2 : (2 * z) ^ 2 ≤ 2 * (z * w) := by
    have a : z * z ≤ z * (2 * δ * w) := mul_le_mul_of_nonneg_left hz hz0
    have b : z * w * δ ≤ z * w * (1 / 4) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
    nlinarith
  have hgw4 : g * w ^ 4 ≤ (2 * δ + 9 / 8 * w ^ 2 + e) * w ^ 4 :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have hew4 : e * w ^ 4 ≤ e * (1 / 256) := mul_le_mul_of_nonneg_left hw4 he0
  nlinarith

/-- The inequality behind the choice of the error `ε = 512 v w⁵ + 32 d w⁴ + 64 c v r²`,
`r = Δ⁻¹`, `w = v r`, for a shift `g` of `D` with `g ≤ 2 d + 9/8 v w + ε`. -/
private theorem scalar_key {v d c r g ε : ℝ} (hv0 : 0 ≤ v) (hd0 : 0 ≤ d) (hc0 : 0 ≤ c)
    (hr0 : 0 < r) (hvd : 4 * (v + d) * r ≤ 1) (hc2 : c ≤ 2 * d * v)
    (hε : ε = 512 * v * (v * r) ^ 5 + 32 * d * (v * r) ^ 4 + 64 * (c * v * r ^ 2))
    (hg0 : 0 ≤ g) (hg : g ≤ 2 * d + 9 / 8 * v * (v * r) + ε) :
    4 * r * (5 / 4 * (v * r)) ^ 2 * (2 * (d + 9 / 8 * v * (v * r)) + ε) ≤ 1 / 2 ∧
    2 * v * (v * r) ^ 5 + 3 * g * (v * r) ^ 4 + 3 * (c * v * r ^ 2) +
        4 * r * (2 * v * (v * r) ^ 2 + g * (v * r) ^ 3 + 2 * c * r +
          5 / 4 * (v * r) * (9 / 8 * v * (v * r))) ^ 2 ≤
      ε * (1 - 4 * r * (5 / 4 * (v * r)) ^ 2 * (2 * (d + 9 / 8 * v * (v * r)) + ε)) := by
  have hr := hr0.le
  obtain ⟨h1, h2⟩ := scalar_aux (w := v * r) (δ := d * r) (z := c * r ^ 2) (e := ε * r)
    (g := g * r) (mul_nonneg hv0 hr) (mul_nonneg hd0 hr) (by positivity) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg r)]) (by rw [hε]; ring)
    (mul_nonneg hg0 hr) (by linarith [mul_le_mul_of_nonneg_right hg hr])
  have eX : 4 * r * (5 / 4 * (v * r)) ^ 2 * (2 * (d + 9 / 8 * v * (v * r)) + ε) =
      4 * (5 / 4 * (v * r)) ^ 2 * (2 * (d * r) + 9 / 4 * (v * r) ^ 2 + ε * r) := by ring
  rw [eX]
  refine ⟨h1, le_of_mul_le_mul_right ?_ hr0⟩
  have eL : (2 * v * (v * r) ^ 5 + 3 * g * (v * r) ^ 4 + 3 * (c * v * r ^ 2) +
        4 * r * (2 * v * (v * r) ^ 2 + g * (v * r) ^ 3 + 2 * c * r +
          5 / 4 * (v * r) * (9 / 8 * v * (v * r))) ^ 2) * r =
      2 * (v * r) ^ 6 + 3 * (g * r) * (v * r) ^ 4 + 3 * (c * r ^ 2) * (v * r) +
        4 * (109 / 32 * (v * r) ^ 3 + (g * r) * (v * r) ^ 3 + 2 * (c * r ^ 2)) ^ 2 := by ring
  have eR : ε * (1 - 4 * (5 / 4 * (v * r)) ^ 2 * (2 * (d * r) + 9 / 4 * (v * r) ^ 2 + ε * r)) *
      r = ε * r * (1 - 4 * (5 / 4 * (v * r)) ^ 2 *
        (2 * (d * r) + 9 / 4 * (v * r) ^ 2 + ε * r)) := by ring
  rw [eL, eR]
  exact h2

set_option linter.longDeclaration false in
/-- The comparison of sorted eigenvalues, with the commutator bound `c ≤ 2 d v` and the error
written through `r = Δ⁻¹`. -/
private theorem abs_eigenvalues_sub_le_add_aux [FiniteDimensional ℂ E] {D : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d c : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hD : D.IsSymmetric) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖) (hc2 : c ≤ 2 * d * v) (hvd : 4 * (v + d) ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + D φ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    |((hH₀.add hD).add hV).eigenvalues hn i - hT.eigenvalues hm j| ≤
      512 * v * (v * Δ⁻¹) ^ 5 + 32 * d * (v * Δ⁻¹) ^ 4 + 64 * (c * v * Δ⁻¹ ^ 2) := by
  obtain ⟨r, hrdef⟩ : ∃ r, r = Δ⁻¹ := ⟨_, rfl⟩
  rw [← hrdef]
  have hr0 : 0 < r := hrdef ▸ inv_pos.mpr hΔ
  have hr : 0 ≤ r := hr0.le
  have hrΔ : Δ * r = 1 := hrdef ▸ mul_inv_cancel₀ hΔ.ne'
  have hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖ := hrdef ▸ norm_resolvent_apply_le hΔ hgap hR
  have hvdr : 4 * (v + d) * r ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hvd hr]
  obtain ⟨w, hw⟩ : ∃ w, w = v * r := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hw4 : 4 * w ≤ 1 := by rw [hw]; linarith [mul_nonneg hd0 hr]
  have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have hDK : ∀ x ∈ K, D x ∈ K := fun x hx ↦ apply_mem_of_commute hK hΔ hgap hDH hx
  -- the bound on the eigenvalues of `T`
  have hfo : ∀ x, ‖fourthOrder K V R x‖ ≤ 9 / 8 * v * w * ‖x‖ := by
    intro x
    have h4 := norm_fourthOrder_apply_le (K := K) hv0 hv hr hRb x
    rw [← hw] at h4
    linarith [mul_le_mul_of_nonneg_left hw2 (mul_nonneg (mul_nonneg hv0 hw0) (norm_nonneg x))]
  have hμb : ∀ k, |hT.eigenvalues hm k| ≤ d + 9 / 8 * v * w := by
    intro k
    have hq := re_inner_eigenvectorBasis hT hm k
    have hf : ‖((hT.eigenvectorBasis hm k : K) : E)‖ = 1 := by
      rw [norm_coe]; exact (hT.eigenvectorBasis hm).norm_eq_one k
    rw [coe_inner, hTφ] at hq
    rw [← hq]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hf, one_mul]
    refine (norm_add_le _ _).trans ?_
    have h4 := hfo ((hT.eigenvectorBasis hm k : K) : E)
    have h5 := hd ((hT.eigenvectorBasis hm k : K) : E)
    rw [hf, mul_one] at h4 h5
    linarith
  set μ := hT.eigenvalues hm j with hμdef
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 512 * v * w ^ 5 + 32 * d * w ^ 4 + 64 * (c * v * r ^ 2) :=
    ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hkey : ∀ l : ℝ, |l| ≤ |μ| + ε →
      4 * r * (5 / 4 * w) ^ 2 * (2 * (d + 9 / 8 * v * w) + ε) ≤ 1 / 2 ∧
      2 * v * w ^ 5 + 3 * (d + |l|) * w ^ 4 + 3 * (c * v * r ^ 2) +
          4 * r * (2 * v * w ^ 2 + (d + |l|) * w ^ 3 + 2 * c * r +
            5 / 4 * w * (9 / 8 * v * w)) ^ 2 ≤
        ε * (1 - 4 * r * (5 / 4 * w) ^ 2 * (2 * (d + 9 / 8 * v * w) + ε)) := by
    intro l hl
    have hμj := hμb j
    subst hw
    exact scalar_key hv0 hd0 hc0 hr0 hvdr hc2 hε (by positivity) (by linarith)
  -- the shifted operators `D - λ`
  have hGK : ∀ l : ℝ, ∀ x ∈ K, (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x ∈ K :=
    fun l x hx ↦ K.sub_mem (hDK x hx) (K.smul_mem _ hx)
  have hGR : ∀ l : ℝ, ∀ x, (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) (R x) =
      R ((D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x) := fun l x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      resolvent_apply_of_commute hK hΔ hgap hD hDH hR]
  have hGc : ∀ l : ℝ, ∀ x, ‖(D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) (V x) -
      V ((D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) x)‖ ≤ c * ‖x‖ := fun l x ↦ by
    rw [sub_smul_commutator_apply]; exact hc x
  -- the dressing `ψ ↦ ψ - ½ A ψ`
  set Dr : K →ₗ[ℂ] E := K.subtype - (2⁻¹ : ℂ) • (admixture K V R ∘ₗ K.subtype) with hDr
  have hDapp : ∀ ψ : K, Dr ψ = (ψ : E) - (2⁻¹ : ℂ) • admixture K V R ψ := fun _ ↦ rfl
  have hDrK : ∀ ψ : K, Dr ψ ∈ K := fun ψ ↦
    K.sub_mem ψ.property (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hDinj : Function.Injective Dr := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ
    rw [hDapp, sub_eq_zero] at hψ
    have h := norm_admixture_apply_le (K := K) hv0 hv hr hRb ψ
    rw [← hw] at h
    have h' : ‖(ψ : E)‖ ≤ 1 / 2 * (w ^ 2 * ‖(ψ : E)‖) := by
      nth_rewrite 1 [hψ]
      rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have h0 : ‖(ψ : E)‖ = 0 := le_antisymm (by
      linarith only [h', mul_le_mul_of_nonneg_right hw2 (norm_nonneg (ψ : E)),
        norm_nonneg (ψ : E)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp h0)
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound: the trial space `(1 - R V + R V R V) Dr W`, `W` spanned by `f_j, …, f_{m-1}`
    obtain ⟨-, hU⟩ := hkey (μ + ε) ((abs_add_le μ ε).trans_eq (by rw [abs_of_nonneg hε0]))
    set W := span ℂ (hT.eigenvectorBasis hm '' Set.Ici j)
    set L : K →ₗ[ℂ] E := (LinearMap.id - R ∘ₗ V + R ∘ₗ V ∘ₗ R ∘ₗ V) ∘ₗ Dr
    have hLapp : ∀ ψ : K, L ψ = Dr ψ - R (V (Dr ψ)) + R (V (R (V (Dr ψ)))) := fun _ ↦ rfl
    have hLinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro ψ hψ
      have hP := congrArg K.starProjection hψ
      have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
        (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
      rw [hLapp, map_add, map_sub, hP0, hP0, sub_zero, add_zero, map_zero,
        starProjection_eq_self_iff.mpr (hDrK ψ)] at hP
      exact hDinj (hP.trans (map_zero Dr).symm)
    have hdim : Module.finrank ℂ (W.map L) = m - j := by
      rw [← (equivMapOfInjective L hLinj W).finrank_eq]
      exact finrank_span_eigenvectorBasis_Ici hT hm j
    refine sub_le_iff_le_add'.mpr (((hH₀.add hD).add hV).eigenvalue_le_of_trial_subspace hn
      (W.map L) (μ + ε) ?_ i (by rw [hdim]; omega))
    rintro _ ⟨ψ, hψW, rfl⟩
    have hup := re_inner_trial_add_le hH₀ hK hV hR h1 h3 h3R h5
      (isSymmetric_sub_smul hD (μ + ε)) (hGK (μ + ε)) (hGR (μ + ε)) hv0 hv hr hRb hw hw4
      (g := d + |μ + ε|) (by positivity) (norm_sub_smul_apply_le hd (μ + ε)) hc0 (hGc (μ + ε))
      ψ.property (hDapp ψ)
    rw [re_inner_add_add_sub_smul_apply, re_inner_add_sub_smul_apply] at hup
    have hWψ := re_inner_apply_le_of_mem_span_Ici hT hm j hψW
    rw [coe_inner, ← norm_coe, hTφ] at hWψ
    change RCLike.re ⟪L ψ, (H₀ + D + V) (L ψ)⟫_ℂ ≤ (μ + ε) * ‖L ψ‖ ^ 2
    rw [hLapp]
    have hX0 : 0 ≤ 4 * r * (5 / 4 * w) ^ 2 * (2 * (d + 9 / 8 * v * w) + ε) := by positivity
    have hUε : 2 * v * w ^ 5 + 3 * (d + |μ + ε|) * w ^ 4 + 3 * (c * v * r ^ 2) ≤ ε := by
      have : 0 ≤ 4 * r * (2 * v * w ^ 2 + (d + |μ + ε|) * w ^ 3 + 2 * c * r +
          5 / 4 * w * (9 / 8 * v * w)) ^ 2 := by positivity
      linarith only [hU, this, mul_nonneg hε0 hX0]
    have := mul_le_mul_of_nonneg_right hUε (sq_nonneg ‖(ψ : E)‖)
    linarith
  · -- lower bound: the trial space `Dr W ⊕ Kᗮ`, `W` spanned by `f_0, …, f_j`
    set l := μ - ε with hl
    obtain ⟨hX, hU⟩ := hkey l ((abs_sub μ ε).trans_eq (by rw [abs_of_nonneg hε0]))
    set W := (span ℂ (hT.eigenvectorBasis hm '' Set.Iic j)).map Dr
    have hdimW : Module.finrank ℂ W = j + 1 := by
      rw [← (equivMapOfInjective Dr hDinj _).finrank_eq]
      exact finrank_span_eigenvectorBasis_Iic hT hm j
    have hdisj : W ⊓ Kᗮ = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      obtain ⟨⟨ψ, -, rfl⟩, hy⟩ := hx
      exact (mem_bot ℂ).mpr (inner_self_eq_zero.mp (inner_right_of_mem_orthogonal (hDrK ψ) hy))
    have hdim : Module.finrank ℂ ↥(W ⊔ Kᗮ) = j + 1 + (n - m) := by
      have h1' := finrank_sup_add_finrank_inf_eq W Kᗮ
      have h2' := K.finrank_add_finrank_orthogonal
      rw [hdisj, finrank_bot, hdimW] at h1'
      omega
    have hlow := le_eigenvalues_of_trial_subspace ((hH₀.add hD).add hV) hn (W ⊔ Kᗮ) l ?_ i
      (by rw [hdim]; omega)
    · linarith
    intro x hx
    obtain ⟨y, ⟨ψ, hψW, rfl⟩, χ, hχ, rfl⟩ := mem_sup.mp hx
    have hθ : χ + R (V (Dr ψ)) - R (V (R (V (Dr ψ)))) ∈ Kᗮ :=
      sub_mem (add_mem hχ (hR _).1) (hR _).1
    -- the gap of `H₀ + V + D - λ` on `Kᗮ`
    have hgapG : ∀ y ∈ Kᗮ, Δ / 2 * ‖y‖ ^ 2 ≤
        RCLike.re ⟪y, (H₀ + V + (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E)) y⟫_ℂ := by
      intro y hy
      rw [re_inner_add_add_sub_smul_apply, LinearMap.add_apply, LinearMap.add_apply,
        inner_add_right, inner_add_right, map_add, map_add]
      have a := hgap y hy
      have b := abs_le.mp ((RCLike.abs_re_le_norm _).trans
        ((norm_inner_le_norm (𝕜 := ℂ) y (V y)).trans
          (mul_le_mul_of_nonneg_left (hv y) (norm_nonneg y))))
      have b' := abs_le.mp ((RCLike.abs_re_le_norm _).trans
        ((norm_inner_le_norm (𝕜 := ℂ) y (D y)).trans
          (mul_le_mul_of_nonneg_left (hd y) (norm_nonneg y))))
      have hlμ : l ≤ d + 9 / 8 * v * w := by linarith [le_abs_self μ, hμb j]
      have hvw : v * w ≤ v * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hv0
      have hc' : Δ / 2 ≤ Δ - v - d - (d + 9 / 8 * v * w) := by linarith
      have e1 := mul_le_mul_of_nonneg_right hlμ (sq_nonneg ‖y‖)
      have e2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖y‖)
      linarith only [a, b.1, b'.1, e1, e2]
    have hlo := le_re_inner_trial_add hH₀ hK hV hR h1 h3 h3R h5 (isSymmetric_sub_smul hD l)
      (hGK l) (hGR l) hv0 hv hr hRb hw hw4 (g := d + |l|) (by positivity)
      (norm_sub_smul_apply_le hd l) hc0 (hGc l) (half_pos hΔ) hgapG ψ.property (hDapp ψ) hθ
    rw [show Dr ψ - R (V (Dr ψ)) + R (V (R (V (Dr ψ)))) +
      (χ + R (V (Dr ψ)) - R (V (R (V (Dr ψ))))) = Dr ψ + χ by abel,
      re_inner_add_add_sub_smul_apply, re_inner_add_sub_smul_apply] at hlo
    change l * ‖Dr ψ + χ‖ ^ 2 ≤ RCLike.re ⟪Dr ψ + χ, (H₀ + D + V) (Dr ψ + χ)⟫_ℂ
    -- the energy of `ψ` above `λ` and the residual `‖T ψ - λ ψ‖`
    have hWψ := le_re_inner_apply_of_mem_span_Iic hT hm j hψW
    rw [coe_inner, ← norm_coe, hTφ] at hWψ
    have hrel := norm_sub_smul_sq_le_of_mem_span_Iic hT hm j hψW (l := l)
      (M := 2 * (d + 9 / 8 * v * w) + ε) (by linarith)
      (fun k ↦ by linarith [le_abs_self (hT.eigenvalues hm k), hμb k, neg_abs_le μ, hμb j])
    rw [coe_inner, ← norm_coe, hTφ, ← norm_coe] at hrel
    set s := ‖((T ψ - (l : ℂ) • ψ : K) : E)‖ with hs
    set N := ‖(ψ : E)‖ with hN
    set Q := RCLike.re ⟪(ψ : E), fourthOrder K V R ψ + D ψ⟫_ℂ - l * N ^ 2 with hQ
    have hQε : ε * N ^ 2 ≤ Q := by rw [hQ, hl]; linarith
    have hGψ : ‖(D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) ψ‖ ≤ s + 9 / 8 * v * w * N := by
      have e : (D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) ψ =
          ((T ψ - (l : ℂ) • ψ : K) : E) - fourthOrder K V R ψ := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Submodule.coe_sub, Submodule.coe_smul, hTφ]
        abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [hfo (ψ : E)])
    set n' := ‖(D - (l : ℂ) • LinearMap.id : E →ₗ[ℂ] E) ψ‖ with hn'
    set β := 2 * v * w ^ 2 + (d + |l|) * w ^ 3 + 2 * c * r with hβ
    set α := β + 5 / 4 * w * (9 / 8 * v * w) with hα
    set M := 2 * (d + 9 / 8 * v * w) + ε with hM
    set X := 4 * r * (5 / 4 * w) ^ 2 * M with hXdef
    set U := 2 * v * w ^ 5 + 3 * (d + |l|) * w ^ 4 + 3 * (c * v * r ^ 2) with hUdef
    have hβ0 : 0 ≤ β := by positivity
    have hs0 : 0 ≤ s := norm_nonneg _
    have hN0 : 0 ≤ N := norm_nonneg _
    have hn'0 : 0 ≤ n' := norm_nonneg _
    have hdiv : (β * N + 5 / 4 * w * n') ^ 2 / (Δ / 2) = 2 * r * (β * N + 5 / 4 * w * n') ^ 2 := by
      rw [hrdef]; field_simp
    rw [hdiv] at hlo
    have hlin : β * N + 5 / 4 * w * n' ≤ α * N + 5 / 4 * w * s := by
      have := mul_le_mul_of_nonneg_left hGψ (by positivity : (0 : ℝ) ≤ 5 / 4 * w)
      rw [hα]; linarith only [this]
    have hsq1 : (β * N + 5 / 4 * w * n') ^ 2 ≤ (α * N + 5 / 4 * w * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hsq2 : (α * N + 5 / 4 * w * s) ^ 2 ≤ 2 * (α * N) ^ 2 + 2 * (5 / 4 * w * s) ^ 2 := by
      linarith only [sq_nonneg (α * N - 5 / 4 * w * s)]
    have hsq3 : (5 / 4 * w * s) ^ 2 ≤ (5 / 4 * w) ^ 2 * (M * Q) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrel (sq_nonneg _)
    have hpen : 2 * r * (β * N + 5 / 4 * w * n') ^ 2 ≤
        4 * r * α ^ 2 * N ^ 2 + X * Q := by
      have := mul_le_mul_of_nonneg_left (hsq1.trans (hsq2.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsq3 (by norm_num : (0 : ℝ) ≤ 2))))) (by positivity :
          (0 : ℝ) ≤ 2 * r)
      rw [hXdef]; linarith only [this]
    have hf1 : (U + 4 * r * α ^ 2) * N ^ 2 ≤ ε * (1 - X) * N ^ 2 :=
      mul_le_mul_of_nonneg_right hU (sq_nonneg N)
    have hf2 : (1 - X) * (ε * N ^ 2) ≤ (1 - X) * Q :=
      mul_le_mul_of_nonneg_left hQε (by linarith only [hX])
    linarith only [hlo, hpen, hf1, hf2]

omit [InnerProductSpace ℂ E] [K.HasOrthogonalProjection] in
/-- A bound `‖f x‖ ≤ a ‖x‖` on a nonzero space forces `0 ≤ a`. -/
private theorem nonneg_of_norm_apply_le [Nontrivial E] {f : E → E} {a : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ a * ‖x‖) : 0 ≤ a := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (norm_nonneg _).trans (hf x₀))
    (norm_pos_iff.mpr hx₀)

/-- **The low eigenvalues of `H₀ + D + V` are those of `H_eff + D`, with multiplicities, at
fourth order.** On a finite-dimensional space of dimension `n`, let `H₀` be symmetric with kernel
`K` of dimension `m` and `H₀ ≥ Δ > 0` on `Kᗮ`; let `V` be symmetric with `‖V‖ ≤ v`, `D`
symmetric with `‖D‖ ≤ d`, commuting with `H₀` and with `‖[D, V]‖ ≤ c`, and `4 (v + d) ≤ Δ`;
let `R` be the reduced resolvent; let the orders one and three and the two words of fifth order
vanish on `K` (`P V P = 0`, `P V R V R V P = 0`, `P V R² V R V P = 0`,
`P V R V R V R V R V P = 0`, as they do under a parity, `LGT.ParityOrders`). Let `T` act on `K`
as `H_eff + D`, with `H_eff` the fourth-order effective Hamiltonian. With both spectra sorted
decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is within
`512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²` of the `j`-th eigenvalue of `T`.
Source: arXiv:1303.5040v3, lines 1075–1139 (the loop method with the electric term);
arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le [FiniteDimensional ℂ E]
    {D : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d c : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hD : D.IsSymmetric) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (v + d) ≤ Δ) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + D φ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    |((hH₀.add hD).add hV).eigenvalues hn i - hT.eigenvalues hm j| ≤
      512 * v ^ 6 / Δ ^ 5 + 32 * d * v ^ 4 / Δ ^ 4 + 64 * c * v / Δ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (hn ▸ i.pos)
  have hc0 : 0 ≤ c := nonneg_of_norm_apply_le hc
  have hc' : ∀ x, ‖D (V x) - V (D x)‖ ≤ min c (2 * d * v) * ‖x‖ := fun x ↦
    (le_min (hc x) (norm_commutator_apply_le hd0 hd hv0 hv x)).trans_eq
      (min_mul_of_nonneg _ _ (norm_nonneg x)).symm
  have h := abs_eigenvalues_sub_le_add_aux hH₀ hK hΔ hgap hV hv0 hv hD hDH hd0 hd
    (le_min hc0 (by positivity)) hc' (min_le_right _ _) hvd hR h1 h3 h3R h5 hT hTφ hn hm hij
  refine h.trans ?_
  have e1 : 512 * v * (v * Δ⁻¹) ^ 5 = 512 * v ^ 6 / Δ ^ 5 := by ring
  have e2 : 32 * d * (v * Δ⁻¹) ^ 4 = 32 * d * v ^ 4 / Δ ^ 4 := by ring
  have e3 : 64 * (c * v * Δ⁻¹ ^ 2) = 64 * c * v / Δ ^ 2 := by ring
  have e4 : 64 * (min c (2 * d * v) * v * Δ⁻¹ ^ 2) ≤ 64 * (c * v * Δ⁻¹ ^ 2) := by
    gcongr
    exact min_le_left _ _
  rw [e1, e2, ← e3]
  linarith

/-- **The window `2 |λ| ≤ Δ` holds exactly the lowest `dim K` eigenvalues of `H₀ + D + V`.**
Under the gap of `H₀` on `Kᗮ`, `P V P = 0` and `4 (v + d) ≤ Δ`, the `i`-th eigenvalue of
`H₀ + D + V` (sorted decreasingly) satisfies `2 |λ_i| ≤ Δ` exactly when `n - m ≤ i`: the lowest
`m` eigenvalues lie in `[-(v + d), d]`, and the others are at least `Δ - v - d`. Source:
arXiv:1503.02312, lines 1749–1760; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem two_mul_abs_eigenvalues_add_le_iff [FiniteDimensional ℂ E] {D : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hD : D.IsSymmetric) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
    (hvd : 4 * (v + d) ≤ Δ) (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) (i : Fin n) :
    2 * |((hH₀.add hD).add hV).eigenvalues hn i| ≤ Δ ↔ n - m ≤ i := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (hn ▸ i.pos)
  have hv0 : 0 ≤ v := nonneg_of_norm_apply_le hv
  have hd0 : 0 ≤ d := nonneg_of_norm_apply_le hd
  have hre : ∀ (A : E →ₗ[ℂ] E) (a : ℝ), (∀ x, ‖A x‖ ≤ a * ‖x‖) → ∀ x,
      |RCLike.re ⟪x, A x⟫_ℂ| ≤ a * ‖x‖ ^ 2 := fun A a hA x ↦
    ((RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) x (A x)).trans
      (mul_le_mul_of_nonneg_left (hA x) (norm_nonneg x)))).trans_eq (by ring)
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  have hexp : ∀ x, RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ =
      RCLike.re ⟪x, H₀ x⟫_ℂ + RCLike.re ⟪x, D x⟫_ℂ + RCLike.re ⟪x, V x⟫_ℂ := fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right, map_add,
      map_add]
  constructor
  · intro h
    by_contra hlt
    have hgapD : ∀ x ∈ Kᗮ, (Δ - d) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D) x⟫_ℂ := by
      intro x hx
      rw [LinearMap.add_apply, inner_add_right, map_add]
      linarith [hgap x hx, (abs_le.mp (hre D d hd x)).1]
    have h1' := sub_le_eigenvalues (hH₀.add hD) hgapD hV hv hn hm (not_le.mp hlt)
    have h2 := le_abs_self (((hH₀.add hD).add hV).eigenvalues hn i)
    linarith
  · intro h
    have hup : ((hH₀.add hD).add hV).eigenvalues hn i ≤ d := by
      refine ((hH₀.add hD).add hV).eigenvalue_le_of_trial_subspace hn K d (fun x hx ↦ ?_) i
        (by rw [hm]; omega)
      change RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ ≤ d * ‖x‖ ^ 2
      have hVx : ⟪x, V x⟫_ℂ = 0 := calc
        ⟪x, V x⟫_ℂ = ⟪K.starProjection x, V x⟫_ℂ := by rw [starProjection_eq_self_iff.mpr hx]
        _ = ⟪x, K.starProjection (V x)⟫_ℂ := K.inner_starProjection_left_eq_right _ _
        _ = 0 := by rw [h1 x hx, inner_zero_right]
      rw [hexp, hK x hx, hVx, inner_zero_right, map_zero]
      linarith [(abs_le.mp (hre D d hd x)).2]
    have hlo : -(v + d) ≤ ((hH₀.add hD).add hV).eigenvalues hn i := by
      refine le_eigenvalues_of_trial_subspace ((hH₀.add hD).add hV) hn ⊤ _ (fun x _ ↦ ?_) i
        (by rw [finrank_top, hn]; omega)
      have hH0 : 0 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ := by
        have hPx := hK _ (K.starProjection_apply_mem x)
        have hy := K.sub_starProjection_mem_orthogonal x
        have hHx : H₀ x = H₀ (x - K.starProjection x) := by rw [map_sub, hPx, sub_zero]
        have e : ⟪x, H₀ (x - K.starProjection x)⟫_ℂ =
            ⟪x - K.starProjection x, H₀ (x - K.starProjection x)⟫_ℂ := by
          rw [inner_sub_left, ← hH₀ (K.starProjection x), hPx, inner_zero_left, sub_zero]
        rw [hHx, e]
        linarith [hgap _ hy, mul_nonneg hΔ.le (sq_nonneg ‖x - K.starProjection x‖)]
      rw [hexp]
      linarith [(abs_le.mp (hre D d hd x)).1, (abs_le.mp (hre V v hv x)).1]
    have habs := abs_le.mpr ⟨hlo, by linarith⟩
    linarith

/-- **Every eigenvalue of `H_eff + D` is close to one of `H₀ + D + V` in the window**: the
converse of `LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add`. Under the hypotheses of
`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le`, every eigenvalue `μ` of `T`
lies within `512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²` of an eigenvalue `e` of `H₀ + D + V` with
`2 |e| ≤ Δ`. Source: arXiv:1303.5040v3, lines 1075–1139; arXiv:1503.02312, lines 2367–2379;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add [FiniteDimensional ℂ E]
    {D : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d c : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hD : D.IsSymmetric) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (v + d) ≤ Δ) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + D φ)
    {μ : ℝ} (hμ : HasEigenvalue T μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + D + V) e ∧ 2 * |e| ≤ Δ ∧
      |e - μ| ≤ 512 * v ^ 6 / Δ ^ 5 + 32 * d * v ^ 4 / Δ ^ 4 + 64 * c * v / Δ ^ 2 := by
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq rfl hμ
  have hmn : Module.finrank ℂ K ≤ Module.finrank ℂ E := K.finrank_le
  set i : Fin (Module.finrank ℂ E) :=
    ⟨Module.finrank ℂ E - Module.finrank ℂ K + j, by have := j.isLt; omega⟩
  refine ⟨((hH₀.add hD).add hV).eigenvalues rfl i,
    ((hH₀.add hD).add hV).hasEigenvalue_eigenvalues rfl i,
    (two_mul_abs_eigenvalues_add_le_iff hH₀ hK hΔ hgap hV hv hD hd hvd h1 rfl rfl i).mpr
      (Nat.le_add_right _ _), ?_⟩
  have h := abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le hH₀ hK hΔ hgap hV hv0 hv hD hDH
    hd0 hd hc hvd hR h1 h3 h3R h5 hT hTφ rfl rfl (i := i) (j := j) rfl
  have hj' : hT.eigenvalues rfl j = μ := RCLike.ofReal_injective hj
  rwa [hj'] at h

/-- **The sorted eigenvalues of `c + S`** are those of `S` shifted by `c`, for `S` symmetric and
`c` real. -/
theorem eigenvalues_eq_add_eigenvalues {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S T : F →ₗ[ℂ] F} (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) {c : ℝ} (hTS : T = (c : ℂ) • 1 + S) {m : ℕ}
    (hm : Module.finrank ℂ F = m) (k : Fin m) :
    hT.eigenvalues hm k = c + hS.eigenvalues hm k := by
  have hS' : ((-1 : ℂ) • S).IsSymmetric := hS.smul (by simp)
  have h₁ := eigenvalues_eq_sub_mul_eigenvalues_rev hT hS' (c := c) (b := 1) zero_le_one
    (by rw [hTS]; ext x; simp) hm k
  have h₂ := eigenvalues_eq_sub_mul_eigenvalues_rev hS' hS (c := 0) (b := 1) zero_le_one
    (by ext x; simp) hm k.rev
  rw [h₁, h₂, Fin.rev_rev]
  ring

end Feshbach

end LGT
