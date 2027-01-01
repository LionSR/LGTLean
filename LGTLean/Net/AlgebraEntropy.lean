/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Net.DensityOperator
import LGTLean.Net.SchmidtEntropy

/-!
# The entropy of a vector on an algebra of operators

Let `𝒜` be an algebra of bounded operators on a Hilbert space, and let `Ω` be a vector. A minimal
projection of `𝒜` is a projection `e ≠ 0` of `𝒜` with `e 𝒜 e = ℂ e`. The number
`S(𝒜, Ω)` of this file (`ManyBody.algebraEntropy`) is the infimum of

`∑_i η(‖e_i Ω‖²)`, `η t = -t log t`,

over the families of pairwise orthogonal minimal projections `e_i` of `𝒜` with
`∑_i ‖e_i Ω‖² = ‖Ω‖²`. It is a number in `[0, ∞]`, and `∞` if there is no such family, for example
for the algebra of the multiplication operators by continuous functions on an interval.

For the algebra of all operators `T ⊗ 1` on one of two factors the infimum is the entanglement
entropy `-tr ρ log ρ` of `Ω` (`ManyBody.algebraEntropy_eq_entanglementEntropy` in
`LGTLean/Net/AlgebraEntropyLower.lean`). For a direct sum `𝒜 = ⨁_k 1 ⊗ B(K_k)` it is the entropy
`H(p) + ∑_k p_k S(ρ_k)` of the state of `Ω` on `𝒜`, with the weights `p_k` of the summands and the
normalized density operators `ρ_k` (`ManyBody.algebraEntropy_eq_sectors` in
`LGTLean/Net/SectorEntropy.lean`). This file has an upper bound.

* `ManyBody.algebraEntropy_le_entanglementEntropy`: let `Ω` be a unit vector of `ℓ²(X × Y)`, and let
  `𝒜` consist of the operators `T ⊗ 1` for which `T` commutes with a set `𝒢`. If `𝒢` contains the
  adjoints of its elements and commutes with the density operator `ρ` of `Ω` on `ℓ²(X)`, then
  `S(𝒜, Ω)` is at most the entropy of `Ω` between `X` and `Y`.

*Proof.* The space `ℓ²(X)` is, up to the kernel of `ρ`, the orthogonal sum of finite-dimensional
irreducible invariant subspaces `W_i` of `𝒢` on which `ρ` is a number `r_i > 0`. By Schur's lemma
the operators `P_i ⊗ 1` are minimal projections of `𝒜`. Their weights are `m_i r_i` with
`m_i = dim W_i`, and `η(m r) ≤ m η(r)`. The sum of the `m_i η(r_i)` is the entropy of `Ω`, by the
Schmidt decomposition.

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace ManyBody

section Definition

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- **A minimal projection** of an algebra `𝒜` of operators: a projection `e ≠ 0` of `𝒜` with
`e 𝒜 e = ℂ e`. -/
structure IsMinimalProjection (𝒜 : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)) (e : 𝓗 →L[ℂ] 𝓗) : Prop where
  /-- The operator is in the algebra. -/
  mem : e ∈ 𝒜
  /-- The operator is an orthogonal projection. -/
  isStarProjection : IsStarProjection e
  /-- The projection is not zero. -/
  ne_zero : e ≠ 0
  /-- The compressions of the elements of the algebra are numbers. -/
  exists_smul_eq : ∀ a ∈ 𝒜, ∃ z : ℂ, e * a * e = z • e

/-- **A set of pairwise orthogonal minimal projections** of `𝒜` that together carry the whole norm
of `Ω`. -/
structure IsMinimalFamily (𝒜 : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (F : Set (𝓗 →L[ℂ] 𝓗)) : Prop where
  /-- The elements are minimal projections. -/
  isMinimalProjection : ∀ e ∈ F, IsMinimalProjection 𝒜 e
  /-- Different elements are orthogonal. -/
  mul_eq_zero : F.Pairwise fun e e' ↦ e * e' = 0
  /-- The weights sum to the square of the norm. -/
  hasSum : HasSum (fun e : F ↦ ‖(e : 𝓗 →L[ℂ] 𝓗) Ω‖ ^ 2) (‖Ω‖ ^ 2)

/-- **The entropy of a vector on an algebra of operators**: the infimum of the Shannon entropies of
the measurements by pairwise orthogonal minimal projections of the algebra. -/
def algebraEntropy (𝒜 : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) : ℝ≥0∞ :=
  ⨅ (F : Set (𝓗 →L[ℂ] 𝓗)) (_ : IsMinimalFamily 𝒜 Ω F),
    ∑' e : F, ENNReal.ofReal (Real.negMulLog (‖(e : 𝓗 →L[ℂ] 𝓗) Ω‖ ^ 2))

/-- Every family of minimal projections gives an upper bound. -/
theorem algebraEntropy_le_tsum {𝒜 : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗} {ι : Type*}
    {e : ι → 𝓗 →L[ℂ] 𝓗} (he : ∀ i, IsMinimalProjection 𝒜 (e i))
    (hort : ∀ i j, i ≠ j → e i * e j = 0) (hsum : HasSum (fun i ↦ ‖e i Ω‖ ^ 2) (‖Ω‖ ^ 2)) :
    algebraEntropy 𝒜 Ω ≤ ∑' i, ENNReal.ofReal (Real.negMulLog (‖e i Ω‖ ^ 2)) := by
  have hinj : Function.Injective e := fun i j hij ↦ by
    by_contra h
    have h1 := hort i j h
    rw [← hij, (he i).isStarProjection.isIdempotentElem.eq] at h1
    exact (he i).ne_zero h1
  set E := Equiv.ofInjective e hinj
  have hF : IsMinimalFamily 𝒜 Ω (Set.range e) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact he i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      exact hort i j fun h' ↦ h (congrArg e h')
    · exact E.hasSum_iff.1 hsum
  refine (iInf₂_le _ hF).trans_eq ?_
  exact (E.tsum_eq fun a : Set.range e ↦
    ENNReal.ofReal (Real.negMulLog (‖(a : 𝓗 →L[ℂ] 𝓗) Ω‖ ^ 2))).symm

end Definition

/-- `η(m r) ≤ m η(r)` for a natural number `m` and `r ≥ 0`. -/
theorem negMulLog_natCast_mul_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.negMulLog (m * r) ≤ m * Real.negMulLog r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.negMulLog_mul, Real.negMulLog]
  have h2 : 0 ≤ r * (m * Real.log m) := by positivity
  linarith

section Bound

variable {X Y Z : Type*} (e : Z ≃ Y × X)

/-- **The upper bound for an algebra of the operators on one factor.** Let `𝒜` consist of the
operators `T ⊗ 1` for which `T` commutes with the set `𝒢` of operators on `ℓ²(X)`. If `𝒢` contains
the adjoints of its elements and commutes with the density operator of the unit vector `Ω`, the
entropy of `Ω` on `𝒜` is at most the entropy of `Ω` between the two factors. -/
theorem algebraEntropy_le_entanglementEntropy {Ω : ℓ²(Z, ℂ)} (hΩ : ‖Ω‖ = 1)
    {𝒢 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢)
    (hρ : ∀ g ∈ 𝒢, Commute g (LGT.densityOperator fun y ↦ sliceL2 e y Ω))
    {𝒜 : Subalgebra ℂ (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))}
    (hmem : ∀ T, (∀ g ∈ 𝒢, Commute g T) → ampliation e T ∈ 𝒜)
    (hex : ∀ a ∈ 𝒜, ∃ T, (∀ g ∈ 𝒢, Commute g T) ∧ ampliation e T = a) :
    algebraEntropy 𝒜 Ω ≤ LGT.SiteEntropy.entanglementEntropy fun x y ↦ Ω (e.symm (y, x)) := by
  classical
  have hψ : HasSum (fun y ↦ ‖sliceL2 e y Ω‖ ^ 2) 1 := by
    simpa [hΩ] using hasSum_norm_sliceL2_sq e Ω
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hψ)
  obtain ⟨ι, W, r, _, hr, hW, hort, hu, hP⟩ :=
    LGT.exists_isEigenfamily_irreducible h𝒢 hψ.summable hρ
  have hp := hu.hasSum_eigenvalues hψ
  -- the weights of the projections
  have hweight : ∀ i, ‖ampliation e (W i).starProjection Ω‖ ^ 2 = Module.finrank ℂ (W i) * r i :=
    fun i ↦ (hasSum_sq_norm_ampliation e (W i).starProjection Ω).unique (hP i)
  have hsum : HasSum (fun i ↦ ‖ampliation e (W i).starProjection Ω‖ ^ 2) (‖Ω‖ ^ 2) := by
    rw [hΩ, one_pow]
    refine (hp.sigma fun i ↦ hasSum_fintype _).congr_fun fun i ↦ ?_
    rw [hweight]
    simp
  have hmin : ∀ i, IsMinimalProjection 𝒜 (ampliation e (W i).starProjection) := fun i ↦ by
    refine ⟨hmem _ fun g hg ↦ (hW i).invariant.commute_starProjection h𝒢 hg,
      isStarProjection_starProjection.map (ampliation e), fun h ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 : (W i).starProjection = 0 := ampliation_injective e (h.trans (map_zero _).symm)
      refine (hW i).ne_bot ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)
      rw [← (W i).starProjection_eq_self_iff.2 hx, h1]
      rfl
    · obtain ⟨T, hT, rfl⟩ := hex a ha
      obtain ⟨z, hz⟩ := (hW i).exists_smul_eq h𝒢 hT
      exact ⟨z, by rw [← map_mul, ← map_mul, hz, map_smul]⟩
  have hort' : ∀ i j, i ≠ j →
      ampliation e (W i).starProjection * ampliation e (W j).starProjection = 0 := fun i j h ↦ by
    have h1 : (W i).starProjection * (W j).starProjection = 0 := by
      ext1 x
      exact (Submodule.starProjection_apply_eq_zero_iff _).2
        ((hort j i h.symm) (Submodule.starProjection_apply_mem _ _))
    rw [← map_mul, h1, map_zero]
  have hS : LGT.SiteEntropy.entanglementEntropy (fun x y ↦ Ω (e.symm (y, x))) =
      ∑' q : Σ i, Fin (Module.finrank ℂ (W i)), ENNReal.ofReal (Real.negMulLog (r q.1)) := by
    refine LGT.SiteEntropy.entanglementEntropy_eq_tsum (fun q ↦ (hr q.1).le) hp hu.orthonormal
      (hu.orthonormal_partner hψ.summable) fun x y ↦ ?_
    have h1 := (hu.hasSum_smul hψ.summable y).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
    refine h1.congr_fun fun q ↦ ?_
    rw [mul_right_comm, hu.sqrt_mul_partner_apply hψ.summable]
    rfl
  refine (algebraEntropy_le_tsum hmin hort' hsum).trans ?_
  rw [hS, tsum_sigma']
  refine tsum_le_tsum fun i ↦ ?_
  have h1 : ∑' j : Fin (Module.finrank ℂ (W i)),
      ENNReal.ofReal (Real.negMulLog (r (⟨i, j⟩ : Σ i, Fin (Module.finrank ℂ (W i))).1)) =
        Module.finrank ℂ (W i) * ENNReal.ofReal (Real.negMulLog (r i)) := by
    rw [tsum_fintype]
    simp
  rw [hweight, h1]
  refine (ENNReal.ofReal_le_ofReal (negMulLog_natCast_mul_le _ (hr i).le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Bound

end ManyBody

end
