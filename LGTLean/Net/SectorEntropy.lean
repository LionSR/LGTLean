/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropyLower
import LGTLean.Net.SectorDecomposition

/-!
# The entropy on an algebra with several sectors

Let `ℓ²(X) = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` be a decomposition into sectors (`LGT.IsSectorSum`), let `Ω` be
a unit vector of `ℓ²(X × Y)`, and let `𝒜` be the algebra of the operators `T ⊗ 1` with
`T = ⨁_k 1 ⊗ T_k`. Its centre consists of the functions of `k`. The sector `k` has

* the weight `p_k` (`LGT.sectorWeight`), the probability of the sector in the state of `Ω`,
* the density operator `ρ_k` on `ℓ²(M_k)`, the partial trace of the state over `ℂ^{d_k}` and
  `ℓ²(Y)`, divided by `p_k`; its entropy `S(ρ_k) = -tr ρ_k log ρ_k` is `LGT.sectorEntropy`.

**Theorem** (`ManyBody.algebraEntropy_eq_sectors`). *For every unit vector `Ω`*

`S(𝒜, Ω) = ∑_k η(p_k) + ∑_k p_k S(ρ_k)`, `η t = -t log t`,

*in `[0, ∞]`, with the infimum `ManyBody.algebraEntropy` over the families of minimal projections
on the left.*

**Theorem** (`ManyBody.entanglementEntropy_eq_algebraEntropy_add`). *If the density operator of `Ω`
on `ℓ²(X)` is itself of the form `⨁_k 1 ⊗ T_k`, the entropy of `Ω` between `X` and `Y` is*

`S(𝒜, Ω) + ∑_k p_k log d_k`.

There may be infinitely many sectors, and the multiplicities may be infinite.

*Proof.* A minimal projection is `1 ⊗ |x⟩⟨x|` on one sector
(`LGT.IsSectorSum.exists_sectorLift_rankOne`) and has the weight `p_k ⟨x, ρ_k x⟩`. So the numbers
of a family are the expectation values of the operator `⨁_k p_k ρ_k` on `⨁_k ℓ²(M_k)` in an
orthonormal family. The spectral measurement has the least entropy
(`LGT.IsEigenfamily.tsum_negMulLog_le`), and the eigenvectors of the `ρ_k` attain it.
If the density operator is `⨁_k 1 ⊗ T_k`, then `T_k = p_k ρ_k / d_k`, and every eigenvalue `λ` of
`p_k ρ_k` gives `d_k` eigenvalues `λ / d_k`; `d η(λ / d) = η(λ) + λ log d`.

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

open ManyBody

/-- **The entropy of a square-summable family in terms of its eigenvalues.** -/
theorem IsEigenfamily.entanglementEntropy_eq {X Y ι : Type*} {ψ : Y → ℓ²(X, ℂ)}
    {u : ι → ℓ²(X, ℂ)} {p : ι → ℝ} (hu : IsEigenfamily ψ u p)
    (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) 1) :
    SiteEntropy.entanglementEntropy (fun x y ↦ ψ y x) =
      ∑' j, ENNReal.ofReal (Real.negMulLog (p j)) := by
  refine SiteEntropy.entanglementEntropy_eq_tsum (fun j ↦ (hu.pos j).le)
    (hu.hasSum_eigenvalues hψ) hu.orthonormal (hu.orthonormal_partner hψ.summable) fun x y ↦ ?_
  have h1 := (hu.hasSum_smul hψ.summable y).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
  refine h1.congr_fun fun q ↦ ?_
  rw [mul_right_comm, hu.sqrt_mul_partner_apply hψ.summable]
  rfl

/-! ### The entropy of a family that is not normalized -/

/-- **The chain rule for one sector**: `∑_j η(p_j) = η(P) + P S(ρ / P)`, `P = ∑_j p_j ≤ 1`, for the
eigenvalues `p_j` of the density operator `ρ` of a family of vectors with trace `P`. -/
theorem IsEigenfamily.tsum_negMulLog_eq {X Y ι : Type*} {ψ : Y → ℓ²(X, ℂ)}
    {u : ι → ℓ²(X, ℂ)} {p : ι → ℝ} (hu : IsEigenfamily ψ u p) {P : ℝ}
    (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) P) (hP : P ≤ 1) :
    ∑' j, ENNReal.ofReal (Real.negMulLog (p j)) = ENNReal.ofReal (Real.negMulLog P) +
      ENNReal.ofReal P *
        SiteEntropy.entanglementEntropy fun x y ↦ ((√P : ℝ) : ℂ)⁻¹ * ψ y x := by
  have hp := hu.hasSum_eigenvalues hψ
  rcases (hp.nonneg fun j ↦ (hu.pos j).le).eq_or_lt with h0 | h0
  · have hι : IsEmpty ι := ⟨fun j ↦ (hu.pos j).ne'
      (congrFun ((hasSum_zero_iff_of_nonneg fun j ↦ (hu.pos j).le).1 (h0 ▸ hp)) j)⟩
    simp [← h0]
  have hq : HasSum (fun j ↦ p j / P) 1 := by simpa [h0.ne'] using hp.div_const P
  have hq0 : ∀ j, 0 ≤ p j / P := fun j ↦ div_nonneg (hu.pos j).le h0.le
  have hq1 : ∀ j, p j / P ≤ 1 := fun j ↦ by
    simpa using sum_le_hasSum {j} (fun i _ ↦ hq0 i) hq
  have hS : SiteEntropy.entanglementEntropy (fun x y ↦ ((√P : ℝ) : ℂ)⁻¹ * ψ y x) =
      ∑' j, ENNReal.ofReal (Real.negMulLog (p j / P)) := by
    refine SiteEntropy.entanglementEntropy_eq_tsum hq0 hq hu.orthonormal
      (hu.orthonormal_partner hψ.summable) fun x y ↦ ?_
    have h1 := ((hu.hasSum_smul hψ.summable y).mapL
      (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)).mul_left ((√P : ℝ) : ℂ)⁻¹
    refine h1.congr_fun fun j ↦ ?_
    rw [Real.sqrt_div (hu.pos j).le, Complex.ofReal_div, mul_right_comm, div_mul_eq_mul_div,
      hu.sqrt_mul_partner_apply hψ.summable, div_eq_inv_mul, mul_assoc]
    rfl
  rw [hS, ← ENNReal.tsum_mul_left]
  have h2 : ENNReal.ofReal (Real.negMulLog P) =
      ∑' j, ENNReal.ofReal (p j / P * Real.negMulLog P) := by
    have hη := Real.negMulLog_nonneg h0.le hP
    have h3 := hq.mul_right (Real.negMulLog P)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hq0 j) hη) h3.summable, h3.tsum_eq,
      one_mul]
  rw [h2, ← tsum_add]
  refine tsum_congr fun j ↦ ?_
  rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add
    (mul_nonneg (hq0 j) (Real.negMulLog_nonneg h0.le hP))
    (mul_nonneg h0.le (Real.negMulLog_nonneg (hq0 j) (hq1 j))), ← Real.negMulLog_mul,
    mul_div_cancel₀ _ h0.ne']

/-! ### Orthogonal sums of families -/

section Sum

variable {K : Type*} {M Q ι : K → Type*} {χ : ∀ k, Q k → ℓ²(M k, ℂ)}

theorem inner_embedL2_sigmaMk_of_ne {k k' : K} (h : k ≠ k') (x : ℓ²(M k, ℂ)) (y : ℓ²(M k', ℂ)) :
    ⟪embedL2 (Function.Embedding.sigmaMk (β := M) k) x,
      embedL2 (Function.Embedding.sigmaMk (β := M) k') y⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique (hasSum_zero.congr_fun fun ⟨l, m⟩ ↦ ?_)
  by_cases hl : l = k
  · subst hl
    rw [embedL2_apply_of_notMem (Function.Embedding.sigmaMk k') y
      fun a h' ↦ h (congrArg Sigma.fst h').symm, inner_zero_right]
  · rw [embedL2_apply_of_notMem (Function.Embedding.sigmaMk k) x
      fun a h' ↦ hl (congrArg Sigma.fst h').symm, inner_zero_left]

/-- **Eigenvectors of an orthogonal sum**: families of eigenvectors for each `k` together are one
for the sum over `k`. -/
theorem IsEigenfamily.sigma {u : ∀ k, ι k → ℓ²(M k, ℂ)} {p : ∀ k, ι k → ℝ}
    (hu : ∀ k, IsEigenfamily (χ k) (u k) (p k))
    (hχ : Summable fun q : Σ k, Q k ↦ ‖χ q.1 q.2‖ ^ 2) :
    IsEigenfamily (fun q : Σ k, Q k ↦ embedL2 (Function.Embedding.sigmaMk (β := M) q.1) (χ q.1 q.2))
      (fun j : Σ k, ι k ↦ embedL2 (Function.Embedding.sigmaMk (β := M) j.1) (u j.1 j.2))
      fun j ↦ p j.1 j.2 := by
  classical
  have hχk : ∀ k, Summable fun q ↦ ‖χ k q‖ ^ 2 := fun k ↦ by
    have h1 := hχ.comp_injective (sigma_mk_injective (i := k))
    exact h1
  have hΦ : Summable fun q : Σ k, Q k ↦
      ‖embedL2 (Function.Embedding.sigmaMk (β := M) q.1) (χ q.1 q.2)‖ ^ 2 := by simpa using hχ
  refine ⟨⟨fun j ↦ by rw [LinearIsometry.norm_map, (hu j.1).orthonormal.1], ?_⟩,
    fun j ↦ (hu j.1).pos j.2, ?_, fun x hx ↦ ?_⟩
  · rintro ⟨k, i⟩ ⟨k', j⟩ h
    by_cases hk : k = k'
    · subst hk
      change ⟪embedL2 _ _, embedL2 _ _⟫_ℂ = 0
      rw [LinearIsometry.inner_map_map]
      exact (hu k).orthonormal.2 fun h' ↦ h (congrArg (Sigma.mk k) h')
    · exact inner_embedL2_sigmaMk_of_ne hk _ _
  · rintro ⟨k, j⟩
    refine ext_inner_left ℂ fun z ↦ ?_
    have h1 := hasSum_densityOperator_inner hΦ z
      (embedL2 (Function.Embedding.sigmaMk (β := M) k) (u k j))
    have h2 := hasSum_densityOperator_inner (hχk k) (ContinuousLinearMap.adjoint
      (embedL2 (Function.Embedding.sigmaMk (β := M) k)).toContinuousLinearMap z) (u k j)
    rw [(hu k).apply_eq, inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      LinearIsometry.coe_toContinuousLinearMap] at h2
    rw [inner_smul_right]
    refine h1.unique (((sigma_mk_injective (i := k)).hasSum_iff ?_).1 (h2.congr_fun fun q ↦ ?_))
    · rintro ⟨k', q⟩ hq
      have hne : k' ≠ k := by
        rintro rfl
        exact hq ⟨q, rfl⟩
      rw [inner_embedL2_sigmaMk_of_ne hne, mul_zero]
    · rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
      change _ * ⟪embedL2 _ _, embedL2 _ _⟫_ℂ = _
      rw [LinearIsometry.inner_map_map]
  · have h1 : ∀ q : Σ k, Q k,
        ⟪embedL2 (Function.Embedding.sigmaMk (β := M) q.1) (χ q.1 q.2), x⟫_ℂ = 0 := fun ⟨k, q⟩ ↦ by
      have h2 := (hu k).apply_eq_zero (ContinuousLinearMap.adjoint
        (embedL2 (Function.Embedding.sigmaMk (β := M) k)).toContinuousLinearMap x) fun i ↦ by
          rw [ContinuousLinearMap.adjoint_inner_right]
          exact hx ⟨k, i⟩
      have h3 := inner_eq_zero_of_densityOperator (hχk k) h2 q
      rw [ContinuousLinearMap.adjoint_inner_left] at h3
      exact inner_eq_zero_symm.1 h3
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [inner_zero_right]
    refine (hasSum_densityOperator_inner hΦ z x).unique (hasSum_zero.congr_fun fun q ↦ ?_)
    rw [h1, mul_zero]

end Sum

/-! ### The weight and the entropy of a sector -/

section Sector

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {K : Type*} {d : K → ℕ} {M : K → Type*} {Y : Type*}

/-- The components in the sector `k` of the vectors `ψ_y`, as vectors of `ℓ²(M_k)`. Their density
operator is the partial trace over `ℂ^{d_k}` of the part of `∑_y |ψ_y⟩⟨ψ_y|` in this sector. -/
def sectorVectors (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (ψ : Y → 𝓗) (k : K)
    (q : Fin (d k) × Y) : ℓ²(M k, ℂ) := sectorPart J ⟨k, q.1⟩ (ψ q.2)

/-- **The weight `p_k` of a sector** in the state with the density operator `∑_y |ψ_y⟩⟨ψ_y|`. -/
def sectorWeight (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (ψ : Y → 𝓗) (k : K) : ℝ :=
  ∑' q, ‖sectorVectors J ψ k q‖ ^ 2

/-- **The entropy `S(ρ_k)`** of the normalized density operator of a sector on `ℓ²(M_k)`. -/
def sectorEntropy (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (ψ : Y → 𝓗) (k : K) : ℝ≥0∞ :=
  SiteEntropy.entanglementEntropy fun (m : M k) (q : Fin (d k) × Y) ↦
    ((√(sectorWeight J ψ k) : ℝ) : ℂ)⁻¹ * sectorVectors J ψ k q m

variable {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗} (hJ : IsSectorSum J) {ψ : Y → 𝓗}

include hJ

theorem IsSectorSum.hasSum_sectorVectors {t : ℝ} (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) t) :
    HasSum (fun q : Σ k, Fin (d k) × Y ↦ ‖sectorVectors J ψ q.1 q.2‖ ^ 2) t := by
  let e : (Σ k, Fin (d k) × Y) ≃ Y × Σ k, Fin (d k) :=
    ⟨fun q ↦ (q.2.2, ⟨q.1, q.2.1⟩), fun q ↦ ⟨q.2.1, (q.2.2, q.1)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 := fun y ↦ hJ.hasSum_sq (ψ y)
  have h2 : Summable fun q : Y × Σ k, Fin (d k) ↦ ‖sectorPart J q.2 (ψ q.1)‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2 ⟨fun y ↦ (h1 y).summable,
      hψ.summable.congr fun y ↦ (h1 y).tsum_eq.symm⟩
  have h3 := h2.hasSum
  rw [(h3.prod_fiberwise h1).unique hψ] at h3
  exact e.hasSum_iff.2 h3

theorem IsSectorSum.hasSum_sectorWeight {t : ℝ} (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) t) (k : K) :
    HasSum (fun q ↦ ‖sectorVectors J ψ k q‖ ^ 2) (sectorWeight J ψ k) :=
  ((hJ.hasSum_sectorVectors hψ).summable.comp_injective (sigma_mk_injective (i := k))).hasSum

/-- **The weights of the sectors sum to the trace.** -/
theorem IsSectorSum.hasSum_weights {t : ℝ} (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) t) :
    HasSum (sectorWeight J ψ) t :=
  (hJ.hasSum_sectorVectors hψ).sigma fun k ↦ hJ.hasSum_sectorWeight hψ k

omit hJ in
theorem sectorWeight_nonneg (k : K) : 0 ≤ sectorWeight J ψ k := tsum_nonneg fun _ ↦ sq_nonneg _

/-- The entropies of all sectors in terms of eigenvectors. -/
theorem IsSectorSum.tsum_negMulLog_eq (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) 1) {ι : K → Type*}
    {u : ∀ k, ι k → ℓ²(M k, ℂ)} {p : ∀ k, ι k → ℝ}
    (hu : ∀ k, IsEigenfamily (sectorVectors J ψ k) (u k) (p k)) :
    ∑' j : Σ k, ι k, ENNReal.ofReal (Real.negMulLog (p j.1 j.2)) =
      ∑' k, ENNReal.ofReal (Real.negMulLog (sectorWeight J ψ k)) +
        ∑' k, ENNReal.ofReal (sectorWeight J ψ k) * sectorEntropy J ψ k := by
  rw [tsum_sigma', ← tsum_add]
  refine tsum_congr fun k ↦ (hu k).tsum_negMulLog_eq (hJ.hasSum_sectorWeight hψ k) ?_
  simpa using sum_le_hasSum {k} (fun _ _ ↦ sectorWeight_nonneg _) (hJ.hasSum_weights hψ)

/-- **Eigenvectors of a density operator of the form `⨁_k 1 ⊗ T_k`.** Every eigenvector of the
density operator of the sector `k` on `ℓ²(M_k)`, with the eigenvalue `p`, gives `d_k` eigenvectors
with the eigenvalue `p / d_k`. -/
theorem IsSectorSum.isEigenfamily (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2)
    (hρ : IsSectorial J (densityOperator ψ)) {ι : K → Type*} {u : ∀ k, ι k → ℓ²(M k, ℂ)}
    {p : ∀ k, ι k → ℝ} (hu : ∀ k, IsEigenfamily (sectorVectors J ψ k) (u k) (p k)) :
    IsEigenfamily ψ (fun j : Σ k, Fin (d k) × ι k ↦ J ⟨j.1, j.2.1⟩ (u j.1 j.2.2))
      fun j ↦ p j.1 j.2.2 / d j.1 := by
  have hd : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hJ.pos k
  choose R hR using hρ
  -- the density operator of a sector is `d_k R_k`
  have key : ∀ k x, densityOperator (sectorVectors J ψ k) x = (d k : ℂ) • R k x := fun k x ↦ by
    refine ext_inner_left ℂ fun z ↦ ?_
    have h1 := hasSum_densityOperator_inner (hJ.hasSum_sectorWeight hψ.hasSum k).summable z x
    have h2 : HasSum (fun q : Y × Fin (d k) ↦ ⟪z, sectorVectors J ψ k q.swap⟫_ℂ *
        ⟪sectorVectors J ψ k q.swap, x⟫_ℂ) _ := (Equiv.prodComm Y (Fin (d k))).hasSum_iff.2 h1
    have h3 := h2.prod_fiberwise fun y ↦ hasSum_fintype _
    refine h3.unique ?_
    have h4 : ∀ α : Fin (d k), HasSum (fun y ↦ ⟪z, sectorVectors J ψ k (α, y)⟫_ℂ *
        ⟪sectorVectors J ψ k (α, y), x⟫_ℂ) ⟪z, R k x⟫_ℂ := fun α ↦ by
      have h5 := hasSum_densityOperator_inner hψ (J ⟨k, α⟩ z) (J ⟨k, α⟩ x)
      rw [hR, LinearIsometry.inner_map_map] at h5
      refine h5.congr_fun fun y ↦ ?_
      exact congrArg₂ _ (inner_sectorPart_mk k α z _) (sectorPart_inner_mk k α x _)
    have h6 := hasSum_sum (s := Finset.univ) fun α _ ↦ h4 α
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    rw [inner_smul_right]
    exact h6
  have hdc : ∀ k, (d k : ℂ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.2 (hJ.pos k).ne'
  refine ⟨⟨fun j ↦ by rw [LinearIsometry.norm_map, (hu j.1).orthonormal.1], ?_⟩,
    fun j ↦ div_pos ((hu j.1).pos j.2.2) (hd _), ?_, fun x hx ↦ ?_⟩
  · rintro ⟨k, α, i⟩ ⟨k', β, j⟩ h
    by_cases hs : (⟨k, α⟩ : Σ k, Fin (d k)) = ⟨k', β⟩
    · obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.1 hs
      obtain rfl := eq_of_heq hs
      change ⟪J ⟨k, α⟩ _, J ⟨k, α⟩ _⟫_ℂ = 0
      rw [LinearIsometry.inner_map_map]
      exact (hu k).orthonormal.2 fun h' ↦
        h (congrArg (fun j ↦ (⟨k, α, j⟩ : Σ k, Fin (d k) × ι k)) h')
    · exact hJ.inner_eq_zero _ _ hs _ _
  · rintro ⟨k, α, j⟩
    have h1 : R k (u k j) = ((p k j / d k : ℝ) : ℂ) • u k j := by
      have h2 := key k (u k j)
      rw [(hu k).apply_eq] at h2
      rw [← inv_smul_smul₀ (hdc k) (R k (u k j)), ← h2, smul_smul, Complex.ofReal_div,
        Complex.ofReal_natCast, div_eq_inv_mul]
    change densityOperator ψ (J ⟨k, α⟩ (u k j)) = _ • J ⟨k, α⟩ (u k j)
    rw [hR, h1, map_smul]
  · refine hJ.eq_zero_of_sectorPart fun ⟨k, α⟩ ↦ ?_
    have h1 := (hu k).apply_eq_zero (sectorPart J ⟨k, α⟩ x) fun i ↦ by
      rw [inner_sectorPart_mk]
      exact hx ⟨k, α, i⟩
    rw [key] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_left (hdc k)
    -- the density operator is self-adjoint
    have hs := (isPositive_densityOperator hψ).isSymmetric
    have hsk := (isPositive_densityOperator
      (hJ.hasSum_sectorWeight hψ.hasSum k).summable).isSymmetric
    refine ext_inner_left ℂ fun z ↦ ?_
    have h3 : ⟪J ⟨k, α⟩ z, densityOperator ψ x⟫_ℂ = ⟪densityOperator ψ (J ⟨k, α⟩ z), x⟫_ℂ :=
      (hs _ _).symm
    have h4 : ⟪densityOperator (sectorVectors J ψ k) z, sectorPart J ⟨k, α⟩ x⟫_ℂ =
        ⟪z, densityOperator (sectorVectors J ψ k) (sectorPart J ⟨k, α⟩ x)⟫_ℂ := hsk _ _
    rw [key, key, h2, smul_zero, inner_zero_right, inner_smul_left] at h4
    refine (inner_sectorPart_mk k α z _).trans ?_
    rw [h3, hR, ← inner_sectorPart_mk, inner_zero_right]
    exact (mul_eq_zero.1 h4).resolve_left (by simpa using hdc k)

end Sector

end LGT

namespace ManyBody

open LGT

section Algebra

variable {X Y Z : Type*} (e : Z ≃ Y × X) {K : Type*} {d : K → ℕ} {M : K → Type*}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(X, ℂ)}

/-- The weight of a minimal projection. -/
theorem hasSum_sq_norm_ampliation_sectorLift (hJ : IsSectorSum J) (Ω : ℓ²(Z, ℂ)) (k : K)
    {x : ℓ²(M k, ℂ)} (hx : ‖x‖ = 1) :
    HasSum (fun q ↦ ‖⟪x, sectorVectors J (fun y ↦ sliceL2 e y Ω) k q⟫_ℂ‖ ^ 2)
      (‖ampliation e (sectorLift J k (InnerProductSpace.rankOne ℂ x x)) Ω‖ ^ 2) := by
  have h1 := hasSum_sq_norm_ampliation e (sectorLift J k (InnerProductSpace.rankOne ℂ x x)) Ω
  simp only [hJ.sq_norm_sectorLift, InnerProductSpace.rankOne_apply, norm_smul, hx, mul_one] at h1
  have h2 : Summable fun q : Y × Fin (d k) ↦
      ‖⟪x, sectorPart J ⟨k, q.2⟩ (sliceL2 e q.1 Ω)⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2 ⟨fun y ↦ (hasSum_fintype _).summable,
      h1.summable.congr fun y ↦ (tsum_fintype _).symm⟩
  have h3 := h2.hasSum
  rw [(h3.prod_fiberwise fun y ↦ hasSum_fintype _).unique h1] at h3
  exact (Equiv.prodComm (Fin (d k)) Y).hasSum_iff.2 h3

variable {Ω : ℓ²(Z, ℂ)} {𝒜 : Subalgebra ℂ (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))}

/-- **The entropy on an algebra with several sectors.** Let `𝒜` be the algebra of the operators
`T ⊗ 1` with `T = ⨁_k 1 ⊗ T_k` in a decomposition `ℓ²(X) = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)`. For every unit
vector `Ω` the entropy `S(𝒜, Ω)` is `∑_k η(p_k) + ∑_k p_k S(ρ_k)`, with the weights `p_k` of the
sectors and the normalized density operators `ρ_k` on `ℓ²(M_k)`. -/
theorem algebraEntropy_eq_sectors (hJ : IsSectorSum J) (hΩ : ‖Ω‖ = 1)
    (hmem : ∀ T, IsSectorial J T → ampliation e T ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, IsSectorial J T ∧ ampliation e T = a) :
    algebraEntropy 𝒜 Ω =
      ∑' k, ENNReal.ofReal (Real.negMulLog (sectorWeight J (fun y ↦ sliceL2 e y Ω) k)) +
        ∑' k, ENNReal.ofReal (sectorWeight J (fun y ↦ sliceL2 e y Ω) k) *
          sectorEntropy J (fun y ↦ sliceL2 e y Ω) k := by
  set ψ := fun y ↦ sliceL2 e y Ω with hψdef
  have hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) 1 := by
    simpa [hΩ] using hasSum_norm_sliceL2_sq e Ω
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hψ)
  have hinj := ampliation_injective e
  have hV := hJ.hasSum_sectorVectors hψ
  choose ι u p hu using fun k ↦
    exists_isEigenfamily (hJ.hasSum_sectorWeight hψ k).summable
  have huΦ := IsEigenfamily.sigma hu hV.summable
  have hΦ : HasSum (fun q : Σ k, Fin (d k) × Y ↦ ‖embedL2 (Function.Embedding.sigmaMk (β := M) q.1)
      (sectorVectors J ψ q.1 q.2)‖ ^ 2) 1 := by simpa using hV
  rw [← hJ.tsum_negMulLog_eq hψ hu]
  refine le_antisymm ?_ (le_iInf₂ fun F hF ↦ ?_)
  · -- the projections onto the eigenvectors
    let P (j : Σ k, ι k) := sectorLift J j.1 (InnerProductSpace.rankOne ℂ (u j.1 j.2) (u j.1 j.2))
    have hw : ∀ j, ‖ampliation e (P j) Ω‖ ^ 2 = p j.1 j.2 := fun j ↦
      (hasSum_sq_norm_ampliation_sectorLift e hJ Ω j.1 ((hu j.1).orthonormal.1 j.2)).unique
        ((hu j.1).hasSum_sq (hJ.hasSum_sectorWeight hψ j.1).summable j.2)
    have hr : ∀ k (x y : ℓ²(M k, ℂ)), InnerProductSpace.rankOne ℂ x x *
        InnerProductSpace.rankOne ℂ y y = ⟪x, y⟫_ℂ • InnerProductSpace.rankOne ℂ x y :=
      fun k x y ↦ by
        ext1 z
        change ⟪x, ⟪y, z⟫_ℂ • y⟫_ℂ • x = ⟪x, y⟫_ℂ • ⟪y, z⟫_ℂ • x
        rw [inner_smul_right, smul_smul, mul_comm]
    have hself : ∀ j : Σ k, ι k, ⟪u j.1 j.2, u j.1 j.2⟫_ℂ = 1 := fun j ↦ by
      rw [inner_self_eq_norm_sq_to_K, (hu j.1).orthonormal.1]
      simp
    refine (algebraEntropy_le_tsum (e := fun j ↦ ampliation e (P j)) (fun j ↦ ?_)
      (fun i j h ↦ ?_) ?_).trans_eq (tsum_congr fun j ↦ by rw [hw])
    · refine ⟨hmem _ (hJ.isSectorial_sectorLift _ _), ?_, fun h ↦ ?_, fun a ha ↦ ?_⟩
      · refine IsStarProjection.map (x := P j) ⟨?_, ?_⟩ (ampliation e)
        · change P j * P j = P j
          rw [hJ.sectorLift_mul, hr, hself, one_smul]
        · change star (P j) = P j
          rw [IsSectorSum.star_sectorLift]
          congr 1
          rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
      · have h1 := hw j
        change ampliation e (P j) = 0 at h
        rw [h] at h1
        exact ((hu j.1).pos j.2).ne' (by simpa using h1.symm)
      · obtain ⟨T, hT, rfl⟩ := hex a ha
        obtain ⟨S, hS⟩ := hT j.1
        refine ⟨⟪u j.1 j.2, S (u j.1 j.2)⟫_ℂ, ?_⟩
        rw [← map_mul, ← map_mul, ← map_smul]
        congr 1
        refine hJ.ext_clm fun ⟨k', α⟩ x ↦ ?_
        change P j (T (P j (J ⟨k', α⟩ x))) = ⟪u j.1 j.2, S (u j.1 j.2)⟫_ℂ • P j (J ⟨k', α⟩ x)
        obtain ⟨k, i⟩ := j
        by_cases hk : k' = k
        · subst hk
          rw [hJ.sectorLift_self, hS, hJ.sectorLift_self, ← map_smul]
          congr 1
          simp only [InnerProductSpace.rankOne_apply, map_smul, smul_smul, mul_comm]
        · rw [hJ.sectorLift_of_ne hk, map_zero, map_zero, smul_zero]
    · obtain ⟨k, i⟩ := i
      obtain ⟨k', j⟩ := j
      change ampliation e (P ⟨k, i⟩) * ampliation e (P ⟨k', j⟩) = 0
      rw [← map_mul, ← map_zero (ampliation e)]
      congr 1
      by_cases hk : k = k'
      · subst hk
        change sectorLift J k _ * sectorLift J k _ = 0
        rw [hJ.sectorLift_mul, hr,
          (hu k).orthonormal.2 fun h' ↦ h (congrArg (Sigma.mk k) h'), zero_smul]
        simp [sectorLift]
      · refine hJ.ext_clm fun ⟨l, α⟩ x ↦ ?_
        change sectorLift J k _ (sectorLift J k' _ (J ⟨l, α⟩ x)) = 0
        by_cases hl : l = k'
        · subst hl
          rw [hJ.sectorLift_self, hJ.sectorLift_of_ne (Ne.symm hk)]
        · rw [hJ.sectorLift_of_ne hl, map_zero]
    · simp only [hw, hΩ, one_pow]
      exact huΦ.hasSum_eigenvalues hΦ
  · -- every family of minimal projections
    have hmin : ∀ E : F, ∃ k, ∃ x : ℓ²(M k, ℂ), ‖x‖ = 1 ∧
        (E : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) =
          ampliation e (sectorLift J k (InnerProductSpace.rankOne ℂ x x)) := fun E ↦ by
      have hE := hF.isMinimalProjection E E.property
      obtain ⟨P, hP, hPE⟩ := hex _ hE.mem
      obtain ⟨k, x, hx, h⟩ := hJ.exists_sectorLift_rankOne hP
        (hinj (by rw [map_star, hPE, hE.isStarProjection.isSelfAdjoint.star_eq]))
        (hinj (by rw [map_mul, hPE, hE.isStarProjection.isIdempotentElem.eq]))
        (fun h ↦ hE.ne_zero (by rw [← hPE, h, map_zero])) fun T hT ↦ by
          obtain ⟨z, hz⟩ := hE.exists_smul_eq _ (hmem T hT)
          exact ⟨z, hinj (by rw [map_mul, map_mul, map_smul, hPE, hz])⟩
      exact ⟨k, x, hx, by rw [← h, hPE]⟩
    choose k x hx hE using hmin
    have hort : Orthonormal ℂ fun E : F ↦
        embedL2 (Function.Embedding.sigmaMk (β := M) (k E)) (x E) := by
      refine ⟨fun E ↦ by rw [LinearIsometry.norm_map, hx], fun E E' h ↦ ?_⟩
      have h1 := hF.mul_eq_zero E.property E'.property fun h' ↦ h (Subtype.ext h')
      rw [hE, hE, ← map_mul] at h1
      have h2 := hinj (h1.trans (map_zero _).symm)
      have key : ∀ (l l' : K) (a : ℓ²(M l, ℂ)) (b : ℓ²(M l', ℂ)), ‖a‖ = 1 → ‖b‖ = 1 →
          sectorLift J l (InnerProductSpace.rankOne ℂ a a) *
            sectorLift J l' (InnerProductSpace.rankOne ℂ b b) = 0 →
          ⟪embedL2 (Function.Embedding.sigmaMk (β := M) l) a,
            embedL2 (Function.Embedding.sigmaMk (β := M) l') b⟫_ℂ = 0 := by
        intro l l' a b ha hb h
        by_cases hl : l = l'
        · subst hl
          have h3 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (J ⟨l, ⟨0, hJ.pos l⟩⟩ b)) h
          change sectorLift J l _ (sectorLift J l _ (J ⟨l, ⟨0, hJ.pos l⟩⟩ b)) = 0 at h3
          rw [hJ.sectorLift_self, hJ.sectorLift_self, InnerProductSpace.rankOne_apply,
            InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hb] at h3
          have h4 := (J ⟨l, ⟨0, hJ.pos l⟩⟩).injective (h3.trans (map_zero _).symm)
          have h5 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
          rw [LinearIsometry.inner_map_map]
          simpa using (smul_eq_zero.1 h4).resolve_right h5
        · exact inner_embedL2_sigmaMk_of_ne hl _ _
      exact key _ _ _ _ (hx E) (hx E') h2
    refine huΦ.tsum_negMulLog_le hΦ hort (fun E ↦ ?_) (by simpa [hΩ] using hF.hasSum)
    have h1 := hasSum_sq_norm_ampliation_sectorLift e hJ Ω (k E) (hx E)
    rw [← hE E] at h1
    refine ((sigma_mk_injective (i := k E)).hasSum_iff ?_).1 (h1.congr_fun fun q ↦ ?_)
    · rintro ⟨k', q⟩ hq
      have hne : k E ≠ k' := by
        rintro rfl
        exact hq ⟨q, rfl⟩
      rw [inner_embedL2_sigmaMk_of_ne hne]
      simp
    · change ‖⟪embedL2 _ _, embedL2 _ _⟫_ℂ‖ ^ 2 = _
      rw [LinearIsometry.inner_map_map]

/-- **The dimension term.** If the density operator of the unit vector `Ω` on `ℓ²(X)` is of the form
`⨁_k 1 ⊗ T_k`, the entropy of `Ω` between `X` and `Y` is the entropy on the algebra of these
operators plus `∑_k p_k log d_k`. -/
theorem entanglementEntropy_eq_algebraEntropy_add (hJ : IsSectorSum J) (hΩ : ‖Ω‖ = 1)
    (hmem : ∀ T, IsSectorial J T → ampliation e T ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, IsSectorial J T ∧ ampliation e T = a)
    (hρ : IsSectorial J (densityOperator fun y ↦ sliceL2 e y Ω)) :
    LGT.SiteEntropy.entanglementEntropy (fun x y ↦ Ω (e.symm (y, x))) = algebraEntropy 𝒜 Ω +
      ∑' k, ENNReal.ofReal (sectorWeight J (fun y ↦ sliceL2 e y Ω) k * Real.log (d k)) := by
  have hψ : HasSum (fun y ↦ ‖sliceL2 e y Ω‖ ^ 2) 1 := by
    simpa [hΩ] using hasSum_norm_sliceL2_sq e Ω
  choose ι u p hu using fun k ↦
    exists_isEigenfamily (hJ.hasSum_sectorWeight hψ k).summable
  have h1 := (hJ.isEigenfamily hψ.summable hρ hu).entanglementEntropy_eq hψ
  refine (Eq.trans (congrArg _ rfl) h1).trans ?_
  rw [algebraEntropy_eq_sectors e hJ hΩ hmem hex, ← hJ.tsum_negMulLog_eq hψ hu,
    tsum_sigma', tsum_sigma', ← tsum_add]
  refine tsum_congr fun k ↦ ?_
  have hd : (1 : ℝ) ≤ d k := by exact_mod_cast hJ.pos k
  have hp := (hu k).hasSum_eigenvalues (hJ.hasSum_sectorWeight hψ k)
  have hP1 : sectorWeight J (fun y ↦ sliceL2 e y Ω) k ≤ 1 := by
    simpa using sum_le_hasSum {k} (fun _ _ ↦ sectorWeight_nonneg _) (hJ.hasSum_weights hψ)
  have hp1 : ∀ j, p k j ≤ 1 := fun j ↦ le_trans (by
    simpa using sum_le_hasSum {j} (fun i _ ↦ ((hu k).pos i).le) hp) hP1
  have h2 := hp.mul_right (Real.log (d k))
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg ((hu k).pos j).le (Real.log_nonneg hd)) h2.summable, ← tsum_add,
    tsum_prod', tsum_comm]
  refine tsum_congr fun j ↦ ?_
  have h3 : (d k : ℝ) * Real.negMulLog (p k j / d k) =
      Real.negMulLog (p k j) + p k j * Real.log (d k) := by
    have h0 := ((hu k).pos j).ne'
    rw [Real.negMulLog, Real.negMulLog, Real.log_div h0 (by positivity)]
    field_simp
    ring
  change ∑' _ : Fin (d k), ENNReal.ofReal (Real.negMulLog (p k j / d k)) =
    ENNReal.ofReal (Real.negMulLog (p k j)) + _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h3,
    ENNReal.ofReal_add (Real.negMulLog_nonneg ((hu k).pos j).le (hp1 j))
      (mul_nonneg ((hu k).pos j).le (Real.log_nonneg hd))]

end Algebra

end ManyBody

end
