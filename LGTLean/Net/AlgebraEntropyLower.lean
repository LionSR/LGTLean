/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropy

/-!
# The entropy on an algebra with minimal projections of rank one

Let `Ω` be a unit vector of `ℓ²(X × Y)` with the density operator `ρ` on `ℓ²(X)`.

* **The spectral measurement has the least entropy.** For an orthonormal family `x_i` with
  `∑_i ⟨x_i, ρ x_i⟩ = 1` the Shannon entropy of the numbers `⟨x_i, ρ x_i⟩` is at least that of the
  eigenvalues of `ρ` (`LGT.IsEigenfamily.tsum_negMulLog_le`).
* **The entropy of all operators on one factor.** Let the algebra `𝒜` consist of operators `T ⊗ 1`
  and contain the projections `|a⟩⟨a| ⊗ 1` onto the elements `a` of the basis of `ℓ²(X)`. Then the
  minimal projections of `𝒜` are the projections of rank one, times `1`, and the entropy of `Ω`
  between `X` and `Y` is at most `S(𝒜, Ω)`
  (`ManyBody.entanglementEntropy_le_algebraEntropy`). For the algebra of all operators `T ⊗ 1` the
  two are equal (`ManyBody.algebraEntropy_eq_entanglementEntropy`).

*Proof.* Let `u_j` be the eigenvectors of `ρ` with the eigenvalues `p_j > 0`, let
`w_ij = |⟨u_j, x_i⟩|²` and `q_i = ⟨x_i, ρ x_i⟩ = ∑_j w_ij p_j`. From `-t log t ≤ q - t - t log q`
and `∑_j w_ij ≤ 1` one has `∑_j w_ij η(p_j) ≤ η(q_i)`. The sum over `i` gives the claim, since
`∑_i w_ij = 1`: otherwise `∑_i q_i < ∑_j p_j`.

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp ENNReal

noncomputable section

/-- The tangent of `-t log t` at `q > 0` lies above the function. -/
theorem Real.negMulLog_le_sub_sub {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    Real.negMulLog t ≤ q - t - t * Real.log q := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq ht)
  rw [Real.log_div hq.ne' ht.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (q / t - 1) = q - t := by field_simp
  rw [h3] at h2
  rw [Real.negMulLog]
  linarith

namespace LGT

/-! ### The spectral measurement has the least entropy -/

section Spectral

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {Y : Type*}
  {ψ : Y → 𝓗} {ι : Type*} {u : ι → 𝓗} {p : ι → ℝ}

/-- The expectation value of the density operator in terms of its eigenvalues. -/
theorem IsEigenfamily.hasSum_mul_sq_norm_inner (h : IsEigenfamily ψ u p) (x : 𝓗) :
    HasSum (fun j ↦ ‖⟪u j, x⟫_ℂ‖ ^ 2 * p j) (⟪x, densityOperator ψ x⟫_ℂ).re := by
  obtain ⟨r, hr, h3⟩ := h.exists_hasSum_smul x
  have h6 : densityOperator ψ x = densityOperator ψ r := by
    rw [← sub_eq_zero, ← map_sub, h.apply_eq_zero _ h3]
  rw [h6]
  refine (Complex.hasSum_re ((hr.mapL (densityOperator ψ)).mapL (innerSL ℂ x))).congr_fun
    fun j ↦ ?_
  rw [map_smul, h.apply_eq, innerSL_apply_apply, inner_smul_right, inner_smul_right,
    ← inner_conj_symm x, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- **The spectral measurement has the least entropy.** Let the vectors `ψ_y` have the density
operator `ρ` with trace one and eigenvalues `p_j`, and let `x_i` be an orthonormal family with
`q_i = ⟨x_i, ρ x_i⟩` and `∑_i q_i = 1`. Then `∑_j η(p_j) ≤ ∑_i η(q_i)` in `[0, ∞]`. -/
theorem IsEigenfamily.tsum_negMulLog_le (h : IsEigenfamily ψ u p)
    (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) 1) {σ : Type*} {x : σ → 𝓗} (hx : Orthonormal ℂ x) {q : σ → ℝ}
    (hq : ∀ i, HasSum (fun y ↦ ‖⟪x i, ψ y⟫_ℂ‖ ^ 2) (q i)) (hq1 : HasSum q 1) :
    ∑' j, ENNReal.ofReal (Real.negMulLog (p j)) ≤ ∑' i, ENNReal.ofReal (Real.negMulLog (q i)) := by
  have hp := h.hasSum_eigenvalues hψ
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ by
    simpa using sum_le_hasSum {j} (fun i _ ↦ (h.pos i).le) hp
  have hη : ∀ j, 0 ≤ Real.negMulLog (p j) := fun j ↦ Real.negMulLog_nonneg (h.pos j).le (hp1 j)
  let w : σ → ι → ℝ := fun i j ↦ ‖⟪u j, x i⟫_ℂ‖ ^ 2
  have hw0 : ∀ i j, 0 ≤ w i j := fun _ _ ↦ sq_nonneg _
  have hwq : ∀ i, HasSum (fun j ↦ w i j * p j) (q i) := fun i ↦ by
    rw [(hq i).unique (hasSum_sq_norm_inner hψ.summable (x i))]
    exact h.hasSum_mul_sq_norm_inner (x i)
  have hwS : ∀ i, Summable (w i) := fun i ↦ h.orthonormal.inner_products_summable (x := x i)
  have hw1 : ∀ i, ∑' j, w i j ≤ 1 := fun i ↦ by
    simpa [hx.1 i] using h.orthonormal.tsum_inner_products_le (x := x i)
  -- one element of the orthonormal family
  have key : ∀ i, ∑' j, ENNReal.ofReal (w i j) * ENNReal.ofReal (Real.negMulLog (p j)) ≤
      ENNReal.ofReal (Real.negMulLog (q i)) := fun i ↦ by
    have hq0 : 0 ≤ q i := (hwq i).nonneg fun j ↦ mul_nonneg (hw0 i j) (h.pos j).le
    simp only [← ENNReal.ofReal_mul (hw0 i _)]
    rcases hq0.eq_or_lt with h0 | h0
    · have h1 := (hasSum_zero_iff_of_nonneg fun j ↦ mul_nonneg (hw0 i j) (h.pos j).le).1
        (h0 ▸ hwq i)
      refine le_of_eq_of_le (tsum_congr fun j ↦ ?_) (tsum_zero.trans_le zero_le)
      have h2 := (mul_eq_zero.1 (congrFun h1 j)).resolve_right (h.pos j).ne'
      rw [h2, zero_mul, ENNReal.ofReal_zero]
    · have h1 : HasSum (fun j ↦ w i j * (q i - p j - p j * Real.log (q i)))
          ((∑' j, w i j) * q i - q i * (1 + Real.log (q i))) := by
        refine (((hwS i).hasSum.mul_right (q i)).sub
          ((hwq i).mul_right (1 + Real.log (q i)))).congr_fun fun j ↦ ?_
        ring
      have h2 : ∀ j, w i j * Real.negMulLog (p j) ≤ w i j * (q i - p j - p j * Real.log (q i)) :=
        fun j ↦ mul_le_mul_of_nonneg_left (Real.negMulLog_le_sub_sub (h.pos j) h0) (hw0 i j)
      have h3 : ∀ j, 0 ≤ w i j * Real.negMulLog (p j) := fun j ↦ mul_nonneg (hw0 i j) (hη j)
      have h4 : (∑' j, w i j) * q i - q i * (1 + Real.log (q i)) ≤ Real.negMulLog (q i) := by
        rw [Real.negMulLog]
        nlinarith [mul_le_mul_of_nonneg_right (hw1 i) h0.le]
      rw [← ENNReal.ofReal_tsum_of_nonneg h3 (h1.summable.of_nonneg_of_le h3 h2)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h4)
      exact (Summable.tsum_le_tsum h2 (h1.summable.of_nonneg_of_le h3 h2) h1.summable).trans_eq
        h1.tsum_eq
  -- the eigenvectors are in the closed span of the family
  have hW1 : ∀ j, ∑' i, ENNReal.ofReal (w i j) ≤ 1 := fun j ↦ by
    have h1 : ∀ i, w i j = ‖⟪x i, u j⟫_ℂ‖ ^ 2 := fun i ↦ by
      change ‖⟪u j, x i⟫_ℂ‖ ^ 2 = _
      rw [norm_inner_symm]
    simp only [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (hx.inner_products_summable (x := u j)), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [h.orthonormal.1 j] using hx.tsum_inner_products_le (x := u j))
  have hW : ∀ j, ∑' i, ENNReal.ofReal (w i j) = 1 := by
    by_contra! hne
    obtain ⟨j₀, hj₀⟩ := hne
    have h1 : ∑' j, (∑' i, ENNReal.ofReal (w i j)) * ENNReal.ofReal (p j) = 1 := by
      simp only [← ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul (hw0 _ _)]
      rw [tsum_comm, ← ENNReal.ofReal_one, ← hq1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun i ↦ (hwq i).nonneg fun j ↦ mul_nonneg (hw0 i j) (h.pos j).le) hq1.summable]
      refine tsum_congr fun i ↦ ?_
      rw [← (hwq i).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (hw0 i j) (h.pos j).le) (hwq i).summable]
    have h2 : ∑' j, ENNReal.ofReal (p j) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (h.pos j).le) hp.summable, hp.tsum_eq,
        ENNReal.ofReal_one]
    have h3 : ∑' j, (∑' i, ENNReal.ofReal (w i j)) * ENNReal.ofReal (p j) <
        ∑' j, ENNReal.ofReal (p j) := by
      refine ENNReal.tsum_lt_tsum (i := j₀) (by rw [h1]; exact ENNReal.one_ne_top)
        (fun j ↦ mul_le_of_le_one_left zero_le (hW1 j)) ?_
      conv_rhs => rw [← one_mul (ENNReal.ofReal (p j₀))]
      exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (h.pos j₀)).ne' ENNReal.ofReal_ne_top
        ((hW1 j₀).lt_of_ne hj₀)
    rw [h1, h2] at h3
    exact lt_irrefl _ h3
  calc ∑' j, ENNReal.ofReal (Real.negMulLog (p j))
      = ∑' j, ∑' i, ENNReal.ofReal (w i j) * ENNReal.ofReal (Real.negMulLog (p j)) :=
        tsum_congr fun j ↦ by rw [ENNReal.tsum_mul_right, hW, one_mul]
    _ = ∑' i, ∑' j, ENNReal.ofReal (w i j) * ENNReal.ofReal (Real.negMulLog (p j)) :=
        tsum_comm
    _ ≤ _ := tsum_le_tsum key

end Spectral

end LGT

namespace ManyBody

/-! ### Algebras with minimal projections of rank one -/

section Rank

variable {X Y Z : Type*} (e : Z ≃ Y × X)

/-- **The minimal projections have rank one**, times `1`, if the algebra contains the projections
onto the elements of the basis of `ℓ²(X)`. -/
theorem IsMinimalProjection.exists_rankOne [Nonempty Y]
    {𝒜 : Subalgebra ℂ (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))}
    (hdiag : ∀ a, ampliation e (InnerProductSpace.rankOne ℂ (ketL2 a) (ketL2 a)) ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, ampliation e T = a) {E : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hE : IsMinimalProjection 𝒜 E) :
    ∃ x : ℓ²(X, ℂ), ‖x‖ = 1 ∧ E = ampliation e (InnerProductSpace.rankOne ℂ x x) := by
  obtain ⟨P, rfl⟩ := hex _ hE.mem
  have hinj := ampliation_injective e
  have hPP : P * P = P := hinj (by rw [map_mul, hE.isStarProjection.isIdempotentElem.eq])
  have hPs : star P = P := hinj (by rw [map_star, hE.isStarProjection.isSelfAdjoint.star_eq])
  have hP0 : P ≠ 0 := fun h ↦ hE.ne_zero (by rw [h, map_zero])
  obtain ⟨a, ha⟩ : ∃ a, P (ketL2 a) ≠ 0 := by
    by_contra! h
    exact hP0 (ext_ketL2 fun a ↦ by rw [h a]; rfl)
  set v := P (ketL2 a) with hv
  obtain ⟨z, hz⟩ := hE.exists_smul_eq _ (hdiag a)
  have h1 : InnerProductSpace.rankOne ℂ v v = z • P := by
    refine hinj ?_
    rw [map_smul, ← hz, ← map_mul, ← map_mul]
    congr 1
    ext1 y
    change ⟪v, y⟫_ℂ • v = P (⟪ketL2 a, P y⟫_ℂ • ketL2 a)
    have h2 : ⟪ketL2 a, P y⟫_ℂ = ⟪v, y⟫_ℂ := by
      rw [hv, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hPs]
    rw [map_smul, h2]
  have h3 : P v = v := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (ketL2 a)) hPP
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hz' : z = ((‖v‖ : ℝ) : ℂ) ^ 2 := by
    have h4 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T v) h1
    change ⟪v, v⟫_ℂ • v = z • P v at h4
    rw [h3, inner_self_eq_norm_sq_to_K] at h4
    exact (smul_left_injective ℂ ha h4).symm
  refine ⟨((‖v‖ : ℝ) : ℂ)⁻¹ • v, ?_, congrArg _ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hv0]
  · have hc : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0
    have h5 : P = z⁻¹ • InnerProductSpace.rankOne ℂ v v := by
      rw [h1, smul_smul, inv_mul_cancel₀ (by rw [hz']; exact pow_ne_zero 2 hc), one_smul]
    rw [h5, hz']
    ext1 y
    change ((((‖v‖ : ℝ) : ℂ) ^ 2)⁻¹) • ⟪v, y⟫_ℂ • v =
      ⟪(((‖v‖ : ℝ) : ℂ)⁻¹) • v, y⟫_ℂ • (((‖v‖ : ℝ) : ℂ)⁻¹) • v
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul, smul_smul]
    congr 1
    ring

/-- **The lower bound.** Let the algebra `𝒜` consist of operators `T ⊗ 1` and contain the
projections `|a⟩⟨a| ⊗ 1` onto the elements of the basis. The entropy of the unit vector `Ω` between
the two factors is at most its entropy on `𝒜`. -/
theorem entanglementEntropy_le_algebraEntropy {Ω : ℓ²(Z, ℂ)} (hΩ : ‖Ω‖ = 1)
    {𝒜 : Subalgebra ℂ (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))}
    (hdiag : ∀ a, ampliation e (InnerProductSpace.rankOne ℂ (ketL2 a) (ketL2 a)) ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, ampliation e T = a) :
    LGT.SiteEntropy.entanglementEntropy (fun x y ↦ Ω (e.symm (y, x))) ≤ algebraEntropy 𝒜 Ω := by
  have hψ : HasSum (fun y ↦ ‖sliceL2 e y Ω‖ ^ 2) 1 := by
    simpa [hΩ] using hasSum_norm_sliceL2_sq e Ω
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hψ)
  obtain ⟨ι, u, p, hu⟩ := LGT.exists_isEigenfamily hψ.summable
  rw [LGT.SiteEntropy.entanglementEntropy_eq_tsum (fun j ↦ (hu.pos j).le)
    (hu.hasSum_eigenvalues hψ) hu.orthonormal (hu.orthonormal_partner hψ.summable) fun x y ↦ by
      have h1 := (hu.hasSum_smul hψ.summable y).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
      refine h1.congr_fun fun q ↦ ?_
      rw [mul_right_comm, hu.sqrt_mul_partner_apply hψ.summable]
      rfl]
  refine le_iInf₂ fun F hF ↦ ?_
  choose x hx1 hx using fun E : F ↦ (hF.isMinimalProjection E E.property).exists_rankOne e hdiag hex
  have hort : Orthonormal ℂ x := by
    refine ⟨hx1, fun E E' h ↦ ?_⟩
    have h1 := hF.mul_eq_zero E.property E'.property fun h' ↦ h (Subtype.ext h')
    simp only [hx] at h1
    rw [← map_mul] at h1
    have h2 := ampliation_injective e (h1.trans (map_zero _).symm)
    have h3 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (x E')) h2
    change ⟪x E, ⟪x E', x E'⟫_ℂ • x E'⟫_ℂ • x E = 0 at h3
    rw [inner_self_eq_norm_sq_to_K, hx1] at h3
    have h4 : x E ≠ 0 := fun h0 ↦ by simpa [h0] using hx1 E
    simpa using (smul_eq_zero.1 h3).resolve_right h4
  refine hu.tsum_negMulLog_le hψ hort (fun E ↦ ?_) (by simpa [hΩ] using hF.hasSum)
  have h1 := hasSum_sq_norm_ampliation e (InnerProductSpace.rankOne ℂ (x E) (x E)) Ω
  rw [← hx E] at h1
  refine h1.congr_fun fun y ↦ ?_
  rw [InnerProductSpace.rankOne_apply, norm_smul, hx1, mul_one]

/-- **The entropy on the algebra of all operators on one factor is the entropy between the two
factors.** -/
theorem algebraEntropy_eq_entanglementEntropy {Ω : ℓ²(Z, ℂ)} (hΩ : ‖Ω‖ = 1)
    {𝒜 : Subalgebra ℂ (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))} (hmem : ∀ T, ampliation e T ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, ampliation e T = a) :
    algebraEntropy 𝒜 Ω = LGT.SiteEntropy.entanglementEntropy fun x y ↦ Ω (e.symm (y, x)) :=
  (algebraEntropy_le_entanglementEntropy e hΩ (𝒢 := ∅) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun T _ ↦ hmem T) fun a ha ↦ (hex a ha).imp fun _ h ↦ ⟨fun _ h ↦ h.elim, h⟩).antisymm
      (entanglementEntropy_le_algebraEntropy e hΩ (fun _ ↦ hmem _) hex)

end Rank

end ManyBody

end
