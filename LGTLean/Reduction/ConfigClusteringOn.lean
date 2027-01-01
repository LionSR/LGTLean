/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Reduction.ConfigClustering
import LGTLean.Reduction.GroundStateBoxOn
import LGTLean.Reduction.SiteNet

/-!
# Exponential clustering from a gap on a subspace, without a cutoff

Let `H = d + ∑_k T_k` on `ℓ²(𝔼 → κ)`, `d(x) = ∑_e u_e(x_e)`, with bounded self-adjoint operators
`T_k` on the sites in `S k`, and let `Ω` be a ground state with a gap `Δ` **on a closed subspace
`K` only** (`LGT.FluxTail.IsGappedGroundStateOn`), for example that of the gauge-invariant
functions. Let

* the `T_k` commute with the projection onto `K`;
* `K` be stable under the restriction to the configurations with `d(x) = c`, for every `c`;
* `K` be stable under the restriction to finite boxes, as large as one likes.

For `B` on sites with `d' = 0` **that commutes with the projection onto `K`** and any `X` on the
sites `Z` with `d' ≥ r ≥ 1`, `d'` a distance as in `LGTLean/Reduction/ConfigClustering.lean`,

`|⟨B X⟩ - ⟨B⟩ ⟨X⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ r}`,

with `C`, `κ > 0` that depend on `Δ` and on the bound `v` of the terms only
(`LGT.FluxTail.exists_clustering_on`). The operators need not act on tensor factors: the theorem
holds for every net whose operators leave the sites outside their region unchanged
(`LGT.FluxTail.exists_clustering_on_net`), such as the even operators of fermions. Nothing is
assumed about the energies of the vectors that are not in `K`, and the projection need not be a
product of local operators.

*Proof.* On a box that preserves `K`, the matrix `H_B` commutes with the projection `P`, and
`H_B + λ (1 - P)` has a gap on all vectors for large `λ`
(`LGT.FluxTail.exists_isGapped_add_penalty`). The evolution of `B` does not see `λ (1 - P)`, so the
propagation bound for `H_B` is enough (`ManyBody.exists_clustering_onsite_net`). The number
`λ` depends on the box, and enters no estimate.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxTail

/-! ### The penalty for the complement of a subspace -/

section Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {H P : Matrix I I ℂ}

/-- **A gap on the range of a projection that commutes with `H` is a gap of `H + λ (1 - P)`** on all
vectors, for some `λ`, with the same ground state. -/
theorem exists_isGapped_add_penalty (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hHP : Commute H P) {E δ : ℝ} (hδ : 0 < δ) {Φ : EuclideanSpace ℂ I} (hΦ : ‖Φ‖ = 1)
    (hPΦ : toEuclideanLin P Φ = Φ) (hΦe : toEuclideanLin H Φ = (E : ℂ) • Φ)
    (hgap : ∀ v : EuclideanSpace ℂ I, toEuclideanLin P v = v →
      δ * (‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2) ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re - E * ‖v‖ ^ 2) :
    ∃ l : ℝ, IsGapped (H + (l : ℂ) • (1 - P)) E δ ∧
      groundSpace (H + (l : ℂ) • (1 - P)) E = Submodule.span ℂ {Φ} := by
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, hP2, Matrix.one_mul, sub_self]
  set lam : ℝ := |E + δ| + ‖H‖ with hlam
  set A : Matrix I I ℂ := H + (lam : ℂ) • 1 with hA
  have hdec : H + (lam : ℂ) • (1 - P) = P * H * P + (1 - P) * A * (1 - P) := by
    have h1 := SpectralFilter.eq_add_of_commute hP2 (A := H + (lam : ℂ) • (1 - P))
      (hHP.add_left (((Commute.one_left P).sub_left (Commute.refl P)).smul_left _))
    have h2 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, hP2, Matrix.mul_one, sub_self]
    have h3 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.mul_sub, hQP, sub_zero, Matrix.mul_one]
    rw [h1, hA, Matrix.mul_add P, Matrix.mul_smul, h2, smul_zero, add_zero, Matrix.mul_add (1 - P),
      Matrix.mul_add (1 - P), Matrix.mul_smul, Matrix.mul_smul, h3, Matrix.mul_one]
  have hfix : toEuclideanLin (H + (lam : ℂ) • (1 - P)) Φ = (E : ℂ) • Φ := by
    have h1 : toEuclideanLin (1 - P) Φ = 0 := by
      rw [← hPΦ, ← toEuclideanLin_mul_apply, hQP, map_zero, LinearMap.zero_apply]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, smul_zero, add_zero, hΦe]
  have horth (v : EuclideanSpace ℂ I) (hv : ⟪Φ, v⟫_ℂ = 0) :
      (E + δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (H + (lam : ℂ) • (1 - P)) v⟫_ℂ).re := by
    set a := toEuclideanLin P v with ha
    set b := toEuclideanLin (1 - P) v with hb
    have h1 : (⟪v, toEuclideanLin (H + (lam : ℂ) • (1 - P)) v⟫_ℂ).re =
        (⟪a, toEuclideanLin H a⟫_ℂ).re +
          ((⟪b, toEuclideanLin H b⟫_ℂ).re + lam * ‖b‖ ^ 2) := by
      rw [hdec, map_add, LinearMap.add_apply, inner_add_right, inner_toEuclideanLin_conj hP,
        inner_toEuclideanLin_conj hQ, Complex.add_re, hA, map_add, LinearMap.add_apply,
        inner_add_right, Complex.add_re, map_smul, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
      norm_cast
    have h2 := hgap a (by rw [ha, ← toEuclideanLin_mul_apply, hP2])
    have h3 : ⟪Φ, a⟫_ℂ = 0 := by
      rw [ha, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hP.eq,
        hPΦ, hv]
    rw [h3, norm_zero] at h2
    have h4 : -(‖H‖ * ‖b‖ ^ 2) ≤ (⟪b, toEuclideanLin H b⟫_ℂ).re := by
      have h4 : ‖⟪b, toEuclideanLin H b⟫_ℂ‖ ≤ ‖b‖ * (‖H‖ * ‖b‖) :=
        (norm_inner_le_norm (𝕜 := ℂ) b (toEuclideanLin H b)).trans
          (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_apply_le H b) (norm_nonneg b))
      have h5 := (abs_le.1 (Complex.abs_re_le_norm ⟪b, toEuclideanLin H b⟫_ℂ)).1
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self (E + δ)) (sq_nonneg ‖b‖)
    rw [h1, norm_sq_eq_add_of_projection hP hP2 v, hlam]
    linarith
  obtain ⟨E', Φ', -, hΦ', hgap', hspan, hdist⟩ := exists_isGapped_of_trial_state (r := 0)
    (hH.add (hQ.smul (Complex.conj_ofReal lam))) hδ hΦ (by rw [hfix, sub_self, norm_zero]) horth
  have h1 : Φ = Φ' := by
    rw [mul_zero, zero_div] at hdist
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hdist)
  subst h1
  have h2 := mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Φ)
  have h3 : E = E' := by
    have h4 := smul_left_injective ℂ (norm_pos_iff.1 (by rw [hΦ]; exact one_pos))
      (hfix.symm.trans h2)
    exact_mod_cast h4
  subst h3
  exact ⟨lam, by rwa [sub_zero] at hgap', hspan⟩

end Matrix

/-! ### The projection on a box -/

section Projection

variable {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} [K.HasOrthogonalProjection]

/-- An operator whose adjoint and itself preserve `K` commutes with the projection onto `K`. -/
theorem commute_starProjection_of_mapsTo {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : ∀ ψ ∈ K, O ψ ∈ K)
    (h' : ∀ ψ ∈ K, star O ψ ∈ K) : Commute K.starProjection O := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change K.starProjection (O ψ) = O (K.starProjection ψ)
  have h1 : ψ - K.starProjection ψ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have h2 : O (ψ - K.starProjection ψ) ∈ Kᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun φ hφ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact (Submodule.mem_orthogonal _ _).1 h1 _ (h' φ hφ)
  have h3 : O ψ = O (K.starProjection ψ) + O (ψ - K.starProjection ψ) := by rw [← map_add]; simp
  rw [h3, map_add, K.starProjection_eq_self_iff.2 (h _ (K.starProjection_apply_mem ψ)),
    K.starProjection_apply_eq_zero_iff.2 h2, add_zero]

theorem star_cut (B : Set X) : star (cut B) = cut B :=
  (isSelfAdjoint_mulOp _ 1 _).star_eq

theorem commute_starProjection_cut {B : Set X} (h : ∀ ψ ∈ K, cut B ψ ∈ K) :
    Commute K.starProjection (cut B) :=
  commute_starProjection_of_mapsTo h (by rwa [star_cut])

/-- If `K` is stable under the restriction to the level sets of `d`, the projection onto `K` has
matrix elements only between configurations of the same `d`. -/
theorem eq_of_starProjection_ne_zero {d : X → ℝ} (hd : ∀ c, ∀ ψ ∈ K, cut {x | d x = c} ψ ∈ K)
    {x y : X} (h : K.starProjection (ketL2 y) x ≠ 0) : d x = d y := by
  classical
  by_contra hne
  have h1 := congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A (ketL2 y))
    (commute_starProjection_cut (hd (d y))).eq
  have h2 : cut {x | d x = d y} (ketL2 y) = ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    by_cases hz : z ∈ {x | d x = d y}
    · rw [cut_apply_of_mem hz]
    · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right]
      rintro rfl
      exact hz rfl
  change K.starProjection (cut {x | d x = d y} (ketL2 y)) =
    cut {x | d x = d y} (K.starProjection (ketL2 y)) at h1
  rw [h2] at h1
  exact h (by rw [h1, cut_apply_of_notMem hne])

end Projection

/-! ### Clustering -/

/-- **Exponential clustering from a gap on a subspace, without a cutoff.** For every `Δ > 0` and `v
> 0` there are `C` and `κ₀ > 0` such that: let `H = ∑_e u_e(x_e) + ∑_k T_k` on `ℓ²(𝔼 → κ)`, `𝔼`
finite, with bounded self-adjoint operators `T_k` in the region `S k` **of any net of operators that
leave the other sites unchanged** (`LGT.FluxTail.IsSiteNet`), such as the operators on the sites or
the even operators of fermions, and with `v` at least the
sum of `‖T_k‖` over the terms that meet a given one. Let `K` be a closed subspace whose projection
commutes with the `T_k`, stable under the restrictions to the levels of `∑_e u_e(x_e)` and to
finite boxes outside of which `Ω` is as small as one likes. Let `Ω` be a normalized ground state in
`K` with the gap `Δ` on `K`. Let `d` change by at most one within the support of a term. For `B` on
sites with `d = 0` that commutes with the projection onto `K`, and `X` on sites `Z` with `d ≥ r ≥
1`, `|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`. -/
theorem exists_clustering_on_net {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {𝔼 κ ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype ι]
      {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {S : ι → Finset 𝔼} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {u : 𝔼 → κ → ℝ}
      {K : Submodule ℂ (ConfigL2 𝔼 κ)} [K.HasOrthogonalProjection]
      {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, IsSiteNet 𝔄 →
      (∀ k, T k ∈ 𝔄.region (S k)) →
      (∀ k, IsSelfAdjoint (T k)) → (∀ j, ∑ k ∈ near S j, ‖T k‖ ≤ v) →
      (∀ k, Commute K.starProjection (T k)) →
      (∀ c, ∀ ψ ∈ K, cut {k | ∑ e, u e (k e) = c} ψ ∈ K) →
      (∀ η : ℝ, 0 < η → ∃ s : 𝔼 → Finset κ, ‖cut (Set.range (boxConfig s))ᶜ Ω‖ < η ∧
        ∀ ψ ∈ K, cut (Set.range (boxConfig s)) ψ ∈ K) →
      IsGappedGroundStateOn K (fun k ↦ ∑ e, u e (k e)) (∑ k, T k) Ω E₀ Δ →
      ∀ {d : 𝔼 → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) →
      ∀ {Y Z : Finset 𝔼}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, B ∈ 𝔄.region Y →
        Commute K.starProjection B → X ∈ 𝔄.region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := exists_clustering_onsite_net (half_pos hΔ) hv0
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro 𝔼 κ ι _ _ _ 𝔄 S T u K _ Ω E₀ h𝔄 hT hTs hv hTK huK hbox hΩ d hd Y Z hY r hr hZ B X hB hBK hX
  have hYZ : Disjoint Y Z := Finset.disjoint_left.2 fun x h1 h2 ↦ by
    have h3 := hZ x h2
    have h4 := hY x h1
    omega
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a box that preserves `K` and on which the ground state is close to `Ω`
  set τ : ℝ := ‖∑ k, T k‖
  have hτ : 0 ≤ τ := norm_nonneg _
  set a : ℝ := 6 * ‖B‖ * ‖X‖ * (2 + 4 * τ / Δ) with ha
  have ha0 : 0 ≤ a := by positivity
  set η : ℝ := min (1 / 2) (min (Δ / (4 * τ + 1)) (ε / (a + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : 4 * (τ * η) ≤ Δ := by
    have h1 : η ≤ Δ / (4 * τ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hη3 : a * η ≤ ε := by
    have h1 : η ≤ ε / (a + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨s, hs, hsK⟩ := hbox η hη0
  set e := boxConfig s with he
  -- the projection on the box
  set P := compressMatrix e K.starProjection with hP
  have hcut (ψ : ConfigL2 𝔼 κ) : cut (Set.range e) (K.starProjection ψ) =
      K.starProjection (cut (Set.range e) ψ) :=
    (congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A ψ)
      (commute_starProjection_cut hsK).eq).symm
  have hPi (w : EuclideanSpace ℂ (Config fun e ↦ s e)) :
      K.starProjection (boxIncl e w) = boxIncl e (toEuclideanLin P w) :=
    apply_boxIncl_of_cut hcut w
  have hPh : P.IsHermitian := by
    rw [IsHermitian, hP, conjTranspose_compressMatrix, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_starProjection K).star_eq]
  have hP2 : P * P = P := by
    refine toEuclideanLin.injective (LinearMap.ext fun w ↦ (boxIncl e).injective ?_)
    rw [toEuclideanLin_mul_apply, ← hPi, ← hPi,
      K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem _), hPi]
  have hcomp {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : Commute K.starProjection O) :
      Commute (compressMatrix e O) P := (commute_compressMatrix hcut hO).symm
  have hHP : Commute (boxMatrix e (fun k ↦ ∑ e, u e (k e)) (∑ k, T k)) P := by
    rw [boxMatrix_eq_add_compressMatrix]
    refine Commute.add_left ?_ (hcomp (Commute.sum_right _ _ _ fun k _ ↦ hTK k))
    ext x y
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases h : P x y = 0
    · rw [h, zero_mul, zero_mul]
    · have h1 := eq_of_starProjection_ne_zero huK (x := e x) (y := e y) h
      rw [h1]
  have hdist' : ‖cut (Set.range e) ((∑ k, T k) (cut (Set.range e)ᶜ Ω))‖ ≤ τ * η :=
    (norm_cut_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hs.le hτ))
  obtain ⟨E₁, Φ, hΦ1, hPΦ, hΦe, hgap, hdist⟩ := exists_boxGap_on_of_crossing (e := e)
    (isSelfAdjoint_sum _ fun k _ ↦ hTs k) hΔ hΩ hPh hP2 hHP
    (fun w hw ↦ by rw [← hw, ← hPi]; exact K.starProjection_apply_mem _)
    ((boxIncl e).injective (by
      rw [← hPi, boxIncl_boxRestr, ← hcut, K.starProjection_eq_self_iff.2 hΩ.mem]))
    hs.le hη1 hdist' hη2
  have hHh : (boxMatrix e (fun k ↦ ∑ e, u e (k e)) (∑ k, T k)).IsHermitian := by
    rw [boxMatrix_eq_add_compressMatrix]
    refine (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)).add ?_
    rw [IsHermitian, conjTranspose_compressMatrix, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_sum _ fun k _ ↦ hTs k : IsSelfAdjoint (∑ k, T k)).star_eq]
  obtain ⟨l, hgap', hline⟩ :=
    exists_isGapped_add_penalty hHh hPh hP2 hHP (half_pos hΔ) hΦ1 hPΦ hΦe hgap
  rw [he, boxMatrix_eq_sum, ← he] at hgap' hline hHP
  have h1 := H (𝔄 := h𝔄.boxNet s) (S := S)
    (D := fun e ↦ diagonal fun x : Config (fun e ↦ s e) ↦ (u e (x e) : ℂ))
    (h := fun k ↦ compressMatrix e (T k)) (Q := (l : ℂ) • (1 - P))
    (fun e ↦ h𝔄.diagonal_mem s e (u e))
    (fun e ↦ isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
    (fun k ↦ h𝔄.compressMatrix_mem (hT k) s)
    (fun k ↦ by
      rw [IsHermitian, conjTranspose_compressMatrix, ← ContinuousLinearMap.star_eq_adjoint,
        (hTs k).star_eq])
    (fun j ↦ (Finset.sum_le_sum fun k _ ↦ norm_compressMatrix_le _ _).trans (hv j))
    ((isHermitian_one.sub hPh).smul (Complex.conj_ofReal l))
    (((Commute.one_right _).sub_right hHP).smul_right _) hgap' hline hΦ1
    hd hY hr hZ (h𝔄.compressMatrix_mem hB s)
    (((Commute.one_right _).sub_right (hcomp hBK)).smul_right _) (h𝔄.compressMatrix_mem hX s)
  rw [← h𝔄.compressMatrix_mul hYZ hB hX, ← inner_boxIncl_apply, ← inner_boxIncl_apply,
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

/-- **Exponential clustering from a gap on a subspace, without a cutoff**, for the operators on the
sites: `LGT.FluxTail.exists_clustering_on_net` for the net of the operators on tensor factors. -/
theorem exists_clustering_on {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {𝔼 κ ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype ι]
      {S : ι → Finset 𝔼} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {u : 𝔼 → κ → ℝ}
      {K : Submodule ℂ (ConfigL2 𝔼 κ)} [K.HasOrthogonalProjection]
      {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, (∀ k, T k ∈ (configNet 𝔼 κ).region (S k)) →
      (∀ k, IsSelfAdjoint (T k)) → (∀ j, ∑ k ∈ near S j, ‖T k‖ ≤ v) →
      (∀ k, Commute K.starProjection (T k)) →
      (∀ c, ∀ ψ ∈ K, cut {k | ∑ e, u e (k e) = c} ψ ∈ K) →
      (∀ η : ℝ, 0 < η → ∃ s : 𝔼 → Finset κ, ‖cut (Set.range (boxConfig s))ᶜ Ω‖ < η ∧
        ∀ ψ ∈ K, cut (Set.range (boxConfig s)) ψ ∈ K) →
      IsGappedGroundStateOn K (fun k ↦ ∑ e, u e (k e)) (∑ k, T k) Ω E₀ Δ →
      ∀ {d : 𝔼 → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) →
      ∀ {Y Z : Finset 𝔼}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, B ∈ (configNet 𝔼 κ).region Y →
        Commute K.starProjection B → X ∈ (configNet 𝔼 κ).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := exists_clustering_on_net hΔ hv0
  exact ⟨C, κ₀, hC, hκ₀, H isSiteNet_configNet⟩

end FluxTail

end LGT
