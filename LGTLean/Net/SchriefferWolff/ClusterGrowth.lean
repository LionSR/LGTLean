/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Clusters
import LGTLean.Net.SchriefferWolff.DiagonalOperator
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The growth of the gaps

The Schrieffer–Wolff transformation for infinitely many clusters,
`LGTLean.Net.SchriefferWolff.Clusters`, needs a bound `C` of the row sums of the weights
`ManyBody.clusterWeight`. For simple levels `e_n`, `n ∈ ℕ`, measured from the point `c`:

* **Geometric growth suffices.** If `|e_{n+1}| ≥ λ |e_n|` with `λ > 1`, then `C = 2 λ / (λ - 1)²`
  (`ManyBody.sum_clusterWeight_le`). The signs of the `e_n` are arbitrary.
* **Geometric growth is necessary** for a perturbation that is only relatively bounded. If
  `0 < ω_0 ≤ ω_1 ≤ …` are the eigenvalues of `T`, there is a symmetric `V` with `‖V x‖ ≤ 2 ‖T x‖`
  such that a bounded solution of the first-order equation `[S, T] = ε (V - 𝒟 V)` forces
  `|ε| ω_n ≤ ‖S‖ (ω_{n+1} - ω_n)` for all `n`
  (`ManyBody.exists_symmetric_forall_le_of_solution`), that is, `ω_{n+1} ≥ (1 + |ε| / ‖S‖) ω_n`.
* **What fails without growth.** If the levels do not grow geometrically, the first-order equation
  for a certain `V` has no bounded solution for any `ε ≠ 0`
  (`ManyBody.exists_symmetric_not_exists_solution`). The operator `T + ε V` is self-adjoint on the
  domain of `T` for small `ε`; the statement concerns the generator, not `T + ε V`. Examples are the
  levels `n + 1`, with all gaps equal to `1`, and `(n + 1)²`, with gaps that grow without bound
  (`ManyBody.exists_succ_pow_lt`). The matrix of `V` has entries between neighbouring levels only:
  a band structure does not help, since these entries grow like the energy, and the gaps do not.

For bounded `V`, and for `V` bounded relative to the square root of `T`, a uniform gap of the levels
and of their square roots suffices, see `LGTLean.Net.SchriefferWolff.SeparatedLevels`.

The clusters of a diagonal operator on `ℓ²`, with any degeneracy, and of an operator with an
orthonormal basis of eigenvectors are `ManyBody.isClusterSplitting_diagonalOperator` and
`ManyBody.IsClusterSplitting.of_hilbertBasis`.

The file states no gauge theory and belongs in QICLean. The statements are not taken from a source.
-/

open scoped lp InnerProductSpace

namespace ManyBody

/-! ### Geometric growth -/

section Geometric

private theorem sum_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : Set.InjOn φ t) : ∑ k ∈ t, q ^ (φ k + 1) ≤ q / (1 - q) := by
  rw [← Finset.sum_image (f := fun d ↦ q ^ (d + 1)) hφ]
  have h : HasSum (fun d : ℕ ↦ q ^ (d + 1)) (q / (1 - q)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  exact sum_le_hasSum _ (fun d _ ↦ by positivity) h

private theorem pow_mul_le {e : ℕ → ℝ} {lam : ℝ} (hl : 0 ≤ lam)
    (h : ∀ n, lam * |e n| ≤ |e (n + 1)|) (j d : ℕ) : lam ^ d * |e j| ≤ |e (j + d)| := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hl).trans (h _)

/-- One weight for levels that grow geometrically. -/
private theorem clusterWeight_le_pow {e : ℕ → ℝ} {lam : ℝ} (hl : 1 < lam) (h0 : ∀ n, e n ≠ 0)
    (h : ∀ n, lam * |e n| ≤ |e (n + 1)|) (j d : ℕ) :
    clusterWeight e 0 j (j + (d + 1)) ≤ lam / (lam - 1) * lam⁻¹ ^ (d + 1) := by
  have hl0 : 0 < lam := one_pos.trans hl
  have h1 := pow_mul_le hl0.le h j (d + 1)
  have h2 : 0 < |e j| := abs_pos.mpr (h0 j)
  have h3 : lam ≤ lam ^ (d + 1) := le_self_pow₀ hl.le (Nat.succ_ne_zero d)
  have h4 : (lam ^ (d + 1) - 1) * |e j| ≤ |e j - e (j + (d + 1))| := by
    have h5 := abs_sub_abs_le_abs_sub (e (j + (d + 1))) (e j)
    rw [abs_sub_comm] at h5
    linarith
  have h5 : 0 < lam ^ (d + 1) - 1 := by linarith
  rw [clusterWeight, ite_eq_right (by omega)]
  simp only [Pi.zero_apply, add_zero, sub_zero]
  have h6 : min |e j| |e (j + (d + 1))| / |e j - e (j + (d + 1))| ≤
      |e j| / ((lam ^ (d + 1) - 1) * |e j|) :=
    div_le_div₀ h2.le (min_le_left _ _) (by positivity) h4
  refine h6.trans ?_
  rw [div_mul_cancel_right₀ h2.ne', inv_pow, ← div_eq_mul_inv, div_div, inv_eq_one_div,
    div_le_div_iff₀ h5 (mul_pos (by linarith) (by positivity))]
  nlinarith

/-- **Geometric growth suffices**: if `|e_{n+1}| ≥ λ |e_n|` with `λ > 1`, for levels of either sign,
the row sums of the weights are at most `2 λ / (λ - 1)²`. -/
theorem sum_clusterWeight_le {e : ℕ → ℝ} {lam : ℝ} (hl : 1 < lam) (h0 : ∀ n, e n ≠ 0)
    (h : ∀ n, lam * |e n| ≤ |e (n + 1)|) (j : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, clusterWeight e 0 j k ≤ 2 * lam / (lam - 1) ^ 2 := by
  have hl0 : 0 < lam := one_pos.trans hl
  have hl1 : 0 < lam - 1 := by linarith
  have hw : ∀ k, clusterWeight e 0 j k ≤
      (if j < k then lam / (lam - 1) * lam⁻¹ ^ (k - j - 1 + 1) else 0) +
        if k < j then lam / (lam - 1) * lam⁻¹ ^ (j - k - 1 + 1) else 0 := fun k ↦ by
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      rw [ite_eq_left hjk, ite_eq_right (by omega), add_zero,
        show j + d + 1 - j - 1 = d by omega]
      exact clusterWeight_le_pow hl h0 h j d
    · rw [ite_eq_right (lt_irrefl _), clusterWeight, ite_eq_left rfl, add_zero]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      rw [ite_eq_right (by omega), ite_eq_left hjk, zero_add,
        show k + d + 1 - k - 1 = d by omega, clusterWeight_comm]
      exact clusterWeight_le_pow hl h0 h k d
  have hq : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hsum : ∀ (t : Finset ℕ) (φ : ℕ → ℕ), Set.InjOn φ t →
      ∑ k ∈ t, lam / (lam - 1) * lam⁻¹ ^ (φ k + 1) ≤ lam / (lam - 1) ^ 2 := fun t φ hφ ↦ by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_le (by positivity) hq t φ hφ)
      (by positivity)).trans_eq ?_
    field_simp
  refine (Finset.sum_le_sum fun k _ ↦ hw k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, two_mul, add_div]
  refine add_le_add (hsum _ (fun k ↦ k - j - 1) ?_) (hsum _ (fun k ↦ j - k - 1) ?_)
  · intro k hk l hl hkl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk hl hkl
    omega
  · intro k hk l hl hkl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk hl hkl
    omega

end Geometric

/-! ### Diagonal operators -/

section Diagonal

variable {κ J : Type*}

/-- **The clusters of a diagonal operator**: if the levels `ω'` of the configurations are grouped by
a label, with `|ω'_k - ω_j| ≤ r_j` for the configurations with the label `j`, the projections onto
the configurations with a given label decompose the operator into clusters. The clusters may have
any degeneracy. -/
theorem isClusterSplitting_diagonalOperator (ω' : κ → ℝ) (l : κ → J) {ω r : J → ℝ}
    (hr : ∀ j, 0 ≤ r j) (h : ∀ k, |ω' k - ω (l k)| ≤ r (l k)) :
    IsClusterSplitting (diagonalOperator ω')
      (fun j ↦ (cutoffSpace fun k ↦ l k = j).starProjection) ω r := by
  classical
  refine ⟨⟨fun j ↦ isStarProjection_starProjection, fun {j j'} hj ↦ ?_, fun {x} hx ↦ ?_⟩,
    fun j x y hxy ↦ ?_, hr, fun j x y hxy hx ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ ?_)
    rw [mul_apply_eq_comp, starProjection_cutoffSpace_apply, starProjection_cutoffSpace_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hj
    · rfl
    · rfl
  · refine lp.ext (funext fun k ↦ ?_)
    have h1 := congrArg (fun z : ℓ²(κ, ℂ) ↦ z k) (hx (l k))
    change (cutoffSpace fun k' ↦ l k' = l k).starProjection x k = 0 at h1
    rwa [starProjection_cutoffSpace_apply, ite_eq_left rfl] at h1
  · rw [mem_graph_diagonalOperator] at hxy ⊢
    intro k
    rw [starProjection_cutoffSpace_apply, starProjection_cutoffSpace_apply, hxy]
    split_ifs
    · rfl
    · rw [mul_zero]
  · rw [mem_graph_diagonalOperator] at hxy
    refine norm_le_mul_norm_of_forall (hr j) fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, hxy, smul_eq_mul, ← sub_mul,
      norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : l k = j
    · rw [← hk]
      gcongr
      exact h k
    · rw [← hx, starProjection_cutoffSpace_apply, ite_eq_right hk, norm_zero, mul_zero, mul_zero]

end Diagonal

/-! ### Necessity of the growth -/

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*} {T : E →ₗ.[ℂ] E} (u : HilbertBasis κ ℂ E) {ω : κ → ℝ}

/-- An operator with an orthonormal basis of eigenvectors has the clusters `|u_n⟩⟨u_n|` of radius
zero. -/
theorem IsClusterSplitting.of_hilbertBasis (hT : IsSelfAdjoint T)
    (hu : ∀ n, (u n, (ω n : ℂ) • u n) ∈ T.graph) :
    IsClusterSplitting T (fun n ↦ InnerProductSpace.rankOne ℂ (u n) (u n)) ω 0 := by
  have hn : ∀ n, ‖u n‖ = 1 := u.orthonormal.norm_eq_one
  have h1 : ∀ n {x y}, (x, y) ∈ T.graph → ⟪u n, y⟫_ℂ = ω n * ⟪u n, x⟫_ℂ := fun n x y hxy ↦ by
    have h2 := hT.mem_graph_iff_inner.mp hxy _ _ (hu n)
    rw [inner_smul_left, Complex.conj_ofReal] at h2
    exact h2.symm
  refine ⟨⟨fun n ↦ ?_, fun {j k} hjk ↦ ?_, fun {x} hx ↦ ?_⟩, fun n x y hxy ↦ ?_,
    fun _ ↦ le_rfl, fun n x y hxy hx ↦ ?_⟩
  · exact InnerProductSpace.isStarProjection_rankOne_self (hn n)
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, u.orthonormal.inner_eq_zero hjk, mul_zero, zero_smul]
    rfl
  · refine u.repr.injective (lp.ext (funext fun n ↦ ?_))
    have h2 := hx n
    rw [InnerProductSpace.rankOne_apply, smul_eq_zero] at h2
    rw [u.repr_apply_apply, map_zero]
    exact h2.resolve_right (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  · rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h1 n hxy, mul_comm,
      mul_smul]
    exact T.graph.smul_mem ⟪u n, x⟫_ℂ (hu n)
  · rw [InnerProductSpace.rankOne_apply] at hx
    have h2 : (x, (ω n : ℂ) • x) ∈ T.graph := by
      have h3 := T.graph.smul_mem ⟪u n, x⟫_ℂ (hu n)
      change (⟪u n, x⟫_ℂ • u n, ⟪u n, x⟫_ℂ • (ω n : ℂ) • u n) ∈ T.graph at h3
      rwa [smul_comm, hx] at h3
    rw [T.mem_graph_snd_inj hxy h2 rfl, sub_self, norm_zero, Pi.zero_apply, zero_mul]

/-- **Growth is necessary.** Let `T` have an orthonormal basis of eigenvectors `u_n`, `n ∈ ℕ`, with
the eigenvalues `0 < ω_0 ≤ ω_1 ≤ …`. There is a symmetric `V` on the domain of `T` with
`‖V x‖ ≤ 2 ‖T x‖` such that a bounded solution `S` of the first-order equation
`⟨u_j, [S, T] u_k⟩ = ε ⟨u_j, V u_k⟩`, `j ≠ k`, for a number `ε`, forces
`|ε| ω_n ≤ ‖S‖ (ω_{n+1} - ω_n)` for all `n`: the levels grow geometrically if `ε ≠ 0`. The matrix
of `V` has the entries `ω_n` at `(n + 1, n)` and `(n, n + 1)`, and no other. -/
theorem exists_symmetric_forall_le_of_solution {u : HilbertBasis ℕ ℂ E} {ω : ℕ → ℝ}
    (hT : IsSelfAdjoint T) (hu : ∀ n, (u n, (ω n : ℂ) • u n) ∈ T.graph) (h0 : 0 < ω 0)
    (hω : Monotone ω) :
    ∃ V : T.domain →ₗ[ℂ] E, (∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) ∧
      (∀ x, ‖V x‖ ≤ 2 * ‖T x‖) ∧
      ∀ (S : E →L[ℂ] E) (ε : ℂ),
        (∀ j k, j ≠ k → ((ω k : ℂ) - ω j) * ⟪u j, S (u k)⟫_ℂ =
          ε * ⟪u j, V ⟨u k, LinearPMap.mem_domain_of_mem_graph (hu k)⟩⟫_ℂ) →
        ∀ n, ‖ε‖ * ω n ≤ ‖S‖ * (ω (n + 1) - ω n) := by
  have hpos : ∀ n, 0 < ω n := fun n ↦ h0.trans_le (hω (Nat.zero_le n))
  have hne : ∀ n, (ω n : ℂ) ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (hpos n).ne'
  have hn : ∀ n, ‖u n‖ = 1 := u.orthonormal.norm_eq_one
  have hu1 : ∀ n, ⟪u n, u n⟫_ℂ = 1 := fun n ↦ by
    rw [inner_self_eq_norm_sq_to_K, hn]
    simp
  have hcl := IsClusterSplitting.of_hilbertBasis u hT hu
  have hP := hcl.isProjectionFamily
  obtain ⟨R, hR, hRs, -⟩ := exists_isResolventAt (c := 0) hT h0 fun x ↦
    hcl.le_norm_sub h0.le (fun n ↦ by
      rw [Pi.zero_apply, zero_add, sub_zero, abs_of_pos (hpos n)]
      exact hω (Nat.zero_le n)) (T.mem_graph x)
  have hRu : ∀ n, R (u n) = ((ω n)⁻¹ : ℂ) • u n := fun n ↦ by
    have h1 := hR.apply_eq (hu n)
    rw [Complex.ofReal_zero, zero_smul, sub_zero, map_smul] at h1
    rw [eq_inv_smul_iff₀ (hne n), h1]
  have hblock : ∀ (M : E →L[ℂ] E) j k, InnerProductSpace.rankOne ℂ (u j) (u j) * M *
      InnerProductSpace.rankOne ℂ (u k) (u k) =
        ⟪u j, M (u k)⟫_ℂ • InnerProductSpace.rankOne ℂ (u j) (u k) := fun M j k ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change InnerProductSpace.rankOne ℂ (u j) (u j)
      (M (InnerProductSpace.rankOne ℂ (u k) (u k) x)) =
        ⟪u j, M (u k)⟫_ℂ • InnerProductSpace.rankOne ℂ (u j) (u k) x
    simp only [InnerProductSpace.rankOne_apply, map_smul]
    exact smul_comm _ _ _
  -- the matrix of `V T⁻¹`
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ → ℝ, ∀ j k, b j k =
      if j = k + 1 then 1 else if k = j + 1 then ω j / ω k else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hb1 : ∀ j k, ‖(b j k : ℂ)‖ ≤ if j = k + 1 ∨ k = j + 1 then 1 else 0 := fun j k ↦ by
    rw [hb, Complex.norm_real]
    by_cases h1 : j = k + 1
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]
      exact norm_one.le
    by_cases h2 : k = j + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2),
        Real.norm_of_nonneg (div_nonneg (hpos j).le (hpos k).le)]
      exact div_le_one_of_le₀ (hω (by omega)) (hpos k).le
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
      exact norm_zero.le
  have hcard : ∀ j (s : Finset ℕ), (∑ k ∈ s, if j = k + 1 ∨ k = j + 1 then (1 : ℝ) else 0) ≤ 2 :=
    fun j s ↦ by
      rw [Finset.sum_boole]
      have h1 : s.filter (fun k ↦ j = k + 1 ∨ k = j + 1) ⊆ {j - 1, j + 1} := fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_le_two
  obtain ⟨A, hAn, hA⟩ := hP.exists_of_blocks
    (B := fun j k ↦ (b j k : ℂ) • InnerProductSpace.rankOne ℂ (u j) (u k))
    (m := fun j k ↦ if j = k + 1 ∨ k = j + 1 then 1 else 0)
    (fun j k ↦ by
      rw [hblock]
      congr 1
      change ⟪u j, (b j k : ℂ) • InnerProductSpace.rankOne ℂ (u j) (u k) (u k)⟫_ℂ = _
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right, hu1, hu1, mul_one,
        mul_one])
    (fun j k ↦ by
      rw [norm_smul, InnerProductSpace.norm_rankOne, hn, hn, mul_one, mul_one]
      exact hb1 j k) hcard
    (fun k s ↦ by simpa only [or_comm] using hcard k s) zero_le_two
  have hAe : ∀ j k, ⟪u j, A (u k)⟫_ℂ = b j k := fun j k ↦ by
    have h1 := (hblock A j k).symm.trans (hA j k)
    have h2 := congrArg (fun B : E →L[ℂ] E ↦ ⟪u j, B (u k)⟫_ℂ) h1
    change ⟪u j, ⟪u j, A (u k)⟫_ℂ • InnerProductSpace.rankOne ℂ (u j) (u k) (u k)⟫_ℂ =
      ⟪u j, (b j k : ℂ) • InnerProductSpace.rankOne ℂ (u j) (u k) (u k)⟫_ℂ at h2
    simpa only [InnerProductSpace.rankOne_apply, inner_smul_right, hu1, mul_one] using h2
  have hbs : ∀ j k, (ω j)⁻¹ * b j k = (ω k)⁻¹ * b k j := fun j k ↦ by
    have h1 := (hpos j).ne'
    have h2 := (hpos k).ne'
    rw [hb, hb]
    rcases lt_trichotomy j k with h | rfl | h
    · by_cases h3 : k = j + 1
      · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_left h3]
        field_simp
      · rw [ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h3, ite_eq_right (by omega),
          mul_zero, mul_zero]
    · rfl
    · by_cases h3 : j = k + 1
      · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_left h3]
        field_simp
      · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3,
          mul_zero, mul_zero]
  have hRsym : ∀ x y, ⟪x, R y⟫_ℂ = ⟪R x, y⟫_ℂ := fun x y ↦ by
    conv_rhs => rw [← hRs, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hmem : (A, star A) ∈ relativeBimodule R := by
    change R * A = star A * R
    refine hP.ext_blocks fun j k ↦ ?_
    rw [hblock, hblock]
    congr 1
    change ⟪u j, R (A (u k))⟫_ℂ = ⟪u j, star A (R (u k))⟫_ℂ
    rw [hRsym, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hRu,
      hRu, inner_smul_left, inner_smul_right, hAe, ← inner_conj_symm, hAe, Complex.conj_ofReal,
      map_inv₀, Complex.conj_ofReal]
    exact_mod_cast hbs j k
  refine ⟨mulSub T (0 : ℝ) A, mulSub_symm hR hRs (X := ⟨(A, star A), hmem⟩) rfl, fun x ↦ ?_,
    fun S ε hS n ↦ ?_⟩
  · refine (norm_mulSub_le A x).trans ?_
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
    gcongr
  · have h1 := hS (n + 1) n (by omega)
    have h2 : T ⟨u n, LinearPMap.mem_domain_of_mem_graph (hu n)⟩ = (ω n : ℂ) • u n :=
      T.mem_graph_snd_inj (T.mem_graph _) (hu n) rfl
    rw [mulSub_apply, h2, Complex.ofReal_zero, zero_smul, sub_zero, map_smul, inner_smul_right,
      hAe, hb, ite_eq_left rfl, Complex.ofReal_one, mul_one] at h1
    have h3 := congrArg norm h1
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hpos n).le, norm_sub_rev,
      Real.norm_of_nonneg (sub_nonneg.mpr (hω n.le_succ))] at h3
    rw [← h3, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hω n.le_succ))
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hn, one_mul]
    exact (S.le_opNorm _).trans_eq (by rw [hn, mul_one])

/-- **Without geometric growth there is no bounded generator.** Let the levels
`0 < ω_0 ≤ ω_1 ≤ …` violate `ω_{n+1} ≥ (1 + η) ω_n` for some `n`, for every `η > 0`. There is a
symmetric `V` with `‖V x‖ ≤ 2 ‖T x‖`, which couples neighbouring levels only, such that the
first-order equation of the Schrieffer–Wolff transformation for `ε V` has no bounded solution for
any `ε ≠ 0`, however small. Gaps that are bounded below, or even grow, do not help; see
`ManyBody.exists_succ_pow_lt` for the levels `(n + 1)^p`. -/
theorem exists_symmetric_not_exists_solution {ω : ℕ → ℝ} (h0 : 0 < ω 0) (hω : Monotone ω)
    (hg : ∀ η > 0, ∃ n, ω (n + 1) < (1 + η) * ω n) :
    ∃ (u : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (hu : ∀ n, (u n, (ω n : ℂ) • u n) ∈
        (diagonalOperator ω).graph) (V : (diagonalOperator ω).domain →ₗ[ℂ] ℓ²(ℕ, ℂ)),
      (∀ x y : (diagonalOperator ω).domain, ⟪V x, y⟫_ℂ = ⟪(x : ℓ²(ℕ, ℂ)), V y⟫_ℂ) ∧
      (∀ x, ‖V x‖ ≤ 2 * ‖diagonalOperator ω x‖) ∧
      ∀ ε : ℂ, ε ≠ 0 → ¬∃ S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ∀ j k : ℕ, j ≠ k →
        ((ω k : ℂ) - ω j) * ⟪u j, S (u k)⟫_ℂ =
          ε * ⟪u j, V ⟨u k, LinearPMap.mem_domain_of_mem_graph (hu k)⟩⟫_ℂ := by
  let u : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hu : ∀ n, (u n, (ω n : ℂ) • u n) ∈ (diagonalOperator ω).graph := fun n ↦ by
    have h1 : u n = lp.single 2 n 1 := (u.repr_symm_single n).symm
    rw [h1, mem_graph_diagonalOperator]
    intro k
    by_cases hk : k = n
    · rw [hk]
      rfl
    · rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ hk, mul_zero, smul_zero]
  obtain ⟨V, h1, h2, h3⟩ := exists_symmetric_forall_le_of_solution
    (isSelfAdjoint_diagonalOperator _) hu h0 hω
  refine ⟨u, hu, V, h1, h2, fun ε hε ⟨S, hS⟩ ↦ ?_⟩
  have hε' : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  obtain ⟨n, hn⟩ := hg (‖ε‖ / (‖S‖ + 1)) (by positivity)
  have h4 := h3 S ε hS n
  have h5 : 0 < ω n := h0.trans_le (hω (Nat.zero_le n))
  have h6 : (‖S‖ + 1) * (ω (n + 1) - ω n) < ‖ε‖ * ω n := by
    have h7 : ω (n + 1) - ω n < ‖ε‖ / (‖S‖ + 1) * ω n := by linarith
    calc _ < (‖S‖ + 1) * (‖ε‖ / (‖S‖ + 1) * ω n) := by gcongr
      _ = _ := by field_simp
  have h7 := hω n.le_succ
  linarith [sub_nonneg.mpr h7]

/-- The levels `(n + 1)^p`, for instance `(n + 1)²` with the growing gaps `2 n + 3`, do not grow
geometrically. -/
theorem exists_succ_pow_lt (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ p < (1 + η) * ((n : ℝ) + 1) ^ p := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) ^ p) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow p
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (by linarith : (1 : ℝ) < 1 + η)).exists
  refine ⟨n, ?_⟩
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc _ = (1 + 1 / ((n : ℝ) + 1)) ^ p * ((n : ℝ) + 1) ^ p := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp
    _ < _ := by gcongr

end Necessity

end ManyBody
