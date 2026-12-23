/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxSpectrum
import LGTLean.Net.MinMaxValue
import LGTLean.Net.SymmetricBasis
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# A diagonal operator plus a bounded one has a compact resolvent

Let `D` be diagonal in an orthonormal algebraic basis of `M`, with real eigenvalues of which
finitely many lie below every level, and let `V` be symmetric and bounded. Then `D + V` has a
compact resolvent (`ManyBody.exists_isCompactResolvent`), so its closure is self-adjoint and its
eigenvalues are the min–max values of `D + V`. The resolvent is the Neumann series
`(1 + R₀ V)⁻¹ R₀` for the diagonal compact operator `R₀ = (D + s)⁻¹` and `s` large.

The same holds on every subspace `L` of `M` invariant under `D` and `V`
(`ManyBody.exists_isCompactResolvent_restrict`): `D` is diagonalized on `L`, and its eigenvalues on
`L` have the same finiteness property. The Rayleigh bounds of the restriction are the sets
`ManyBody.minMaxBoundsOn` (`ManyBody.ritzBounds_restrict`).

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {M : Type*} [AddCommGroup M]
  [Module ℂ M]

/-- An operator diagonal in the basis `b` with real eigenvalues is symmetric for the inner product
in which `b` is orthonormal. -/
theorem isAdjointPair_of_eigenbasis {κ : Type*} (b : Module.Basis κ ℂ M) {T : Module.End ℂ M}
    {ev : κ → ℝ} (hT : ∀ k, T (b k) = (ev k : ℂ) • b k) : IsAdjointPair b T T := by
  classical
  refine isAdjointPair_iff.2 fun k l ↦ ?_
  rw [repr_apply_of_eigenbasis b hT, repr_apply_of_eigenbasis b hT, b.repr_self, b.repr_self]
  by_cases h : k = l
  · subst h
    simp
  · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]

section Diagonal

variable {κ : Type*} (c : Module.Basis κ ℂ M) {J : M →ₗ[ℂ] 𝓗} (hc : Orthonormal ℂ (J ∘ c))

/-- The operator with the eigenvalues `a k` in a basis. -/
private def diagonalEnd (a : κ → ℝ) : Module.End ℂ M :=
  c.constr ℂ fun k ↦ (a k : ℂ) • c k

private theorem diagonalEnd_basis (a : κ → ℝ) (k : κ) :
    diagonalEnd c a (c k) = (a k : ℂ) • c k :=
  c.constr_basis ℂ _ k

include hc

private theorem inner_embedding (x y : M) :
    ⟪J x, J y⟫_ℂ = basisInner c x y := by
  have h : ∀ x : M, J x = Finsupp.linearCombination ℂ (J ∘ c) (c.repr x) := fun x ↦ by
    conv_lhs => rw [← c.linearCombination_repr x]
    rw [Finsupp.apply_linearCombination]
  rw [h x, h y, hc.inner_finsupp_eq_sum_left, basisInner_eq_sum c subset_rfl]
  rfl

private theorem inner_diagonalEnd (a : κ → ℝ) (x : M) :
    ⟪J x, J (diagonalEnd c a x)⟫_ℂ =
      ((∑ k ∈ (c.repr x).support, a k * ‖c.repr x k‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_embedding c hc, basisInner_apply_of_eigenbasis c (diagonalEnd_basis c a)]

private theorem norm_embedding_sq (x : M) :
    ‖J x‖ ^ 2 = ∑ k ∈ (c.repr x).support, ‖c.repr x k‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (J x)
  rw [inner_embedding c hc, basisInner_self_eq_sum] at h
  exact h.symm

private theorem inner_diagonalEnd_left (a : κ → ℝ) (x y : M) :
    ⟪J (diagonalEnd c a x), J y⟫_ℂ = ⟪J x, J (diagonalEnd c a y)⟫_ℂ := by
  rw [inner_embedding c hc, inner_embedding c hc]
  exact isAdjointPair_of_eigenbasis c (diagonalEnd_basis c a) x y

private theorem norm_diagonalEnd_sq (a : κ → ℝ) (x : M) :
    ‖J (diagonalEnd c a x)‖ ^ 2 = ∑ k ∈ (c.repr x).support, a k ^ 2 * ‖c.repr x k‖ ^ 2 := by
  have h1 : diagonalEnd c a (diagonalEnd c a x) = diagonalEnd c (fun k ↦ a k ^ 2) x := by
    have : diagonalEnd c a ∘ₗ diagonalEnd c a = diagonalEnd c fun k ↦ a k ^ 2 := by
      refine c.ext fun k ↦ ?_
      rw [LinearMap.comp_apply, diagonalEnd_basis, map_smul, diagonalEnd_basis, diagonalEnd_basis,
        smul_smul]
      push_cast
      rw [sq]
    exact LinearMap.congr_fun this x
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (J (diagonalEnd c a x))
  rw [inner_diagonalEnd_left c hc, h1, inner_diagonalEnd c hc] at h2
  exact h2.symm

private theorem norm_diagonalEnd_le {a : κ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ k, |a k| ≤ ε)
    (x : M) : ‖J (diagonalEnd c a x)‖ ≤ ε * ‖J x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_diagonalEnd_sq c hc, norm_embedding_sq c hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq' (neg_le_of_abs_le (ha k)) (le_of_abs_le (ha k))

variable [CompleteSpace 𝓗] (hJ : DenseRange J)

include hJ

/-- **A diagonal operator with eigenvalues tending to zero is compact.** -/
private theorem exists_compact_diagonal {a : κ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ k, |a k| ≤ ε)
    (hfin : ∀ δ, 0 < δ → {k | δ < |a k|}.Finite) :
    ∃ A : 𝓗 →L[ℂ] 𝓗, IsCompactOperator A ∧ ‖A‖ ≤ ε ∧ ∀ x, A (J x) = J (diagonalEnd c a x) := by
  classical
  have hext : ∀ (a : κ → ℝ) (ε : ℝ), 0 ≤ ε → (∀ k, |a k| ≤ ε) →
      ∃ A : 𝓗 →L[ℂ] 𝓗, ‖A‖ ≤ ε ∧ ∀ x, A (J x) = J (diagonalEnd c a x) := fun a ε hε ha ↦
    ⟨(J ∘ₗ diagonalEnd c a).extendOfNorm J,
      LinearMap.opNorm_extendOfNorm_le hJ hε (norm_diagonalEnd_le c hc hε ha),
      LinearMap.extendOfNorm_eq hJ ⟨ε, norm_diagonalEnd_le c hc hε ha⟩⟩
  obtain ⟨A, hA, hAJ⟩ := hext a ε hε ha
  refine ⟨A, ?_, hA, hAJ⟩
  have hcl : IsClosed {A : 𝓗 →L[ℂ] 𝓗 | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ ↦ ?_)
  -- the truncation to the finitely many eigenvalues larger than `δ / 2`
  let F := (hfin (δ / 2) (half_pos hδ)).toFinset
  let B : 𝓗 →L[ℂ] 𝓗 := ∑ k ∈ F, (a k : ℂ) • (innerSL ℂ (J (c k))).smulRight (J (c k))
  obtain ⟨E, hE, hEJ⟩ := hext (fun k ↦ if k ∈ F then 0 else a k) (δ / 2) (half_pos hδ).le
    fun k ↦ by
      split_ifs with hk
      · simpa using (half_pos hδ).le
      · by_contra! h1
        exact hk ((hfin _ (half_pos hδ)).mem_toFinset.2 h1)
  have hAB : A - B = E := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    refine congrFun (hJ.equalizer (A - B).continuous E.continuous (funext fun x ↦ ?_)) y
    have h1 : (A - B : 𝓗 →L[ℂ] 𝓗).toLinearMap ∘ₗ J = E.toLinearMap ∘ₗ J := by
      refine c.ext fun j ↦ ?_
      change A (J (c j)) - B (J (c j)) = E (J (c j))
      rw [hAJ, hEJ, diagonalEnd_basis, diagonalEnd_basis]
      have h2 : B (J (c j)) = if j ∈ F then (a j : ℂ) • J (c j) else 0 := by
        have h3 : ∀ k, ⟪J (c k), J (c j)⟫_ℂ = if k = j then 1 else 0 := fun k ↦
          orthonormal_iff_ite.1 hc k j
        simp only [B, sum_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h3, ite_smul, one_smul,
          zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq']
      rw [h2]
      split_ifs <;> simp
    exact LinearMap.congr_fun h1 x
  refine ⟨B, ?_, ?_⟩
  · refine Finset.sum_induction _ (fun B : 𝓗 →L[ℂ] 𝓗 ↦ IsCompactOperator B)
      (fun _ _ h h' ↦ h.add h') isCompactOperator_zero fun k _ ↦ ?_
    refine IsCompactOperator.smul ?_ _
    exact (isCompactOperator_id.comp_clm (innerSL ℂ (J (c k)))).clm_comp
      ((1 : ℂ →L[ℂ] ℂ).smulRight (J (c k)))
  · rw [dist_eq_norm, hAB]
    exact hE.trans_lt (half_lt_self hδ)

/-- **A diagonal operator plus a bounded symmetric one has a compact resolvent.** Let `J` be a
linear map from `M` to a dense subspace of a Hilbert space that sends the basis `c` to an
orthonormal family, let `D` be diagonal in the basis `c` with real eigenvalues of which finitely
many lie below every level, and let `V` be symmetric and bounded for the norm of the Hilbert
space. Then `D + V` has a compact resolvent. -/
theorem exists_isCompactResolvent {D V : Module.End ℂ M} {ev : κ → ℝ}
    (hD : ∀ k, D (c k) = (ev k : ℂ) • c k) (hfin : ∀ e, {k | ev k ≤ e}.Finite)
    (hV : ∀ x y, ⟪J (V x), J y⟫_ℂ = ⟪J x, J (V y)⟫_ℂ) {C : ℝ} (hVC : ∀ x, ‖J (V x)‖ ≤ C * ‖J x‖) :
    ∃ (s : ℝ) (R : 𝓗 →L[ℂ] 𝓗), IsCompactResolvent J (D + V) s R := by
  classical
  -- a nonnegative bound, and a lower bound for the eigenvalues
  set K := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hVK : ∀ x, ‖J (V x)‖ ≤ K * ‖J x‖ := fun x ↦ (hVC x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ k, -m ≤ ev k := by
    obtain ⟨m, hm⟩ := ((hfin 0).image ev).bddBelow
    refine ⟨max (-m) 0, fun k ↦ ?_⟩
    by_cases hk : ev k ≤ 0
    · have := hm ⟨k, hk, rfl⟩
      linarith [le_max_left (-m) 0]
    · linarith [le_max_right (-m) 0]
  set s := m + K + 1 with hs
  have hpos : ∀ k, K + 1 ≤ ev k + s := fun k ↦ by linarith [hm k]
  have hpos' : ∀ k, 0 < ev k + s := fun k ↦ by linarith [hpos k]
  let a : κ → ℝ := fun k ↦ (ev k + s)⁻¹
  have ha0 : ∀ k, 0 < a k := fun k ↦ inv_pos.2 (hpos' k)
  have haK : ∀ k, a k ≤ (K + 1)⁻¹ := fun k ↦ inv_anti₀ (by linarith) (hpos k)
  obtain ⟨R₀, hR₀c, hR₀n, hR₀⟩ := exists_compact_diagonal c hc hJ (a := a) (ε := (K + 1)⁻¹)
    (by positivity) (fun k ↦ by rw [abs_of_pos (ha0 k)]; exact haK k) fun δ hδ ↦ by
      refine (hfin (δ⁻¹ - s)).subset fun k hk ↦ ?_
      rw [Set.mem_ofPred_eq, abs_of_pos (ha0 k)] at hk
      have := (lt_inv_comm₀ hδ (hpos' k)).1 hk
      change ev k ≤ δ⁻¹ - s
      linarith
  let U : 𝓗 →L[ℂ] 𝓗 := (J ∘ₗ V).extendOfNorm J
  have hU : ∀ x, U (J x) = J (V x) := LinearMap.extendOfNorm_eq hJ ⟨K, hVK⟩
  have hUn : ‖U‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hJ hK0 hVK
  have hDa : ∀ x, (D + (s : ℂ) • 1) (diagonalEnd c a x) = x := fun x ↦ by
    have : (D + (s : ℂ) • 1) ∘ₗ diagonalEnd c a = LinearMap.id := by
      refine c.ext fun k ↦ ?_
      have h1 : ((ev k + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos' k).ne'
      rw [LinearMap.comp_apply, diagonalEnd_basis, map_smul, LinearMap.add_apply, hD,
        LinearMap.smul_apply, Module.End.one_apply, ← add_smul, smul_smul, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hpos' k).ne', Complex.ofReal_one, one_smul,
        LinearMap.id_apply]
    exact LinearMap.congr_fun this x
  have haD : ∀ x, diagonalEnd c a (D x + (s : ℂ) • x) = x := fun x ↦ by
    have : diagonalEnd c a ∘ₗ (D + (s : ℂ) • 1) = LinearMap.id := by
      refine c.ext fun k ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.add_apply, hD, LinearMap.smul_apply, Module.End.one_apply,
        ← add_smul, map_smul, diagonalEnd_basis, smul_smul, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (hpos' k).ne', Complex.ofReal_one, one_smul,
        LinearMap.id_apply]
    exact LinearMap.congr_fun this x
  have hsmall : (K + 1)⁻¹ * K < 1 := by
    rw [inv_mul_lt_iff₀ (by linarith)]
    linarith
  have hRU : IsUnit (1 + R₀ * U) := by
    rw [← sub_neg_eq_add]
    refine isUnit_one_sub_of_norm_lt_one ?_
    rw [norm_neg]
    exact ((norm_mul_le _ _).trans (mul_le_mul hR₀n hUn (norm_nonneg _) (by positivity))).trans_lt
      hsmall
  have hUR : IsUnit (1 + U * R₀) := by
    rw [← sub_neg_eq_add]
    refine isUnit_one_sub_of_norm_lt_one ?_
    rw [norm_neg, mul_comm] at *
    exact ((norm_mul_le _ _).trans (mul_le_mul hUn hR₀n (norm_nonneg _) hK0)).trans_lt hsmall
  obtain ⟨P, hP⟩ := hRU
  -- the symmetry of the two bounded operators and the lower bound for `R₀`
  have hR₀s : ∀ x y, ⟪R₀ x, y⟫_ℂ = ⟪x, R₀ y⟫_ℂ := by
    refine hJ.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y ↦ ?_
    rw [hR₀, hR₀, inner_diagonalEnd_left c hc]
  have hUs : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ := by
    refine hJ.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y ↦ ?_
    rw [hU, hU, hV]
  have hR₀p : ∀ y, (K + 1) * ‖R₀ y‖ ^ 2 ≤ (⟪y, R₀ y⟫_ℂ).re := by
    refine fun y ↦ hJ.induction_on (p := fun y ↦ (K + 1) * ‖R₀ y‖ ^ 2 ≤ (⟪y, R₀ y⟫_ℂ).re) y
      (isClosed_le (by fun_prop) (Complex.continuous_re.comp (by fun_prop))) fun x ↦ ?_
    rw [hR₀, norm_diagonalEnd_sq c hc, inner_diagonalEnd c hc, Complex.ofReal_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : (K + 1) * a k ≤ 1 := by
      calc (K + 1) * a k ≤ (K + 1) * (K + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (haK k) (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    nlinarith [ha0 k]
  let R : 𝓗 →L[ℂ] 𝓗 := (↑P⁻¹ : 𝓗 →L[ℂ] 𝓗) * R₀
  have hPR : ∀ y, R y + R₀ (U (R y)) = R₀ y := fun y ↦ by
    have h1 : (1 + R₀ * U) * R = R₀ := by
      rw [← hP, ← mul_assoc, Units.mul_inv, one_mul]
    exact congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A y) h1
  have hRP : ∀ x y, R₀ y = x + R₀ (U x) → R y = x := fun x y hxy ↦ by
    have h1 : (↑P⁻¹ : 𝓗 →L[ℂ] 𝓗) ((1 + R₀ * U) x) = x := by
      have : (↑P⁻¹ : 𝓗 →L[ℂ] 𝓗) * (1 + R₀ * U) = 1 := by rw [← hP, Units.inv_mul]
      exact congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A x) this
    change (↑P⁻¹ : 𝓗 →L[ℂ] 𝓗) (R₀ y) = x
    rw [hxy]
    exact h1
  have hR' : ∀ y, R₀ (y - U (R y)) = R y := fun y ↦ by
    rw [map_sub, sub_eq_iff_eq_add]
    exact (hPR y).symm
  refine ⟨s, R, ⟨hR₀c.clm_comp _, fun x y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, hJ, ?_⟩⟩
  · change ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ
    conv_lhs => rw [← hR' x, hR₀s, ← hPR y]
    rw [inner_add_right, ← hR₀s, hR', inner_sub_left, hUs, sub_add_cancel]
  · have h1 := hR₀p (y - U (R y))
    rw [hR', inner_sub_left, Complex.sub_re] at h1
    have h2 : |(⟪U (R y), R y⟫_ℂ).re| ≤ K * ‖R y‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hUn (norm_nonneg _))) (norm_nonneg _)
    nlinarith [neg_le_of_abs_le h2, sq_nonneg ‖R y‖]
  · refine hRP _ _ ?_
    have h1 : J ((D + V) x) + (s : ℂ) • J x = J (D x + (s : ℂ) • x) + J (V x) := by
      rw [LinearMap.add_apply, map_add, map_add, map_smul]
      abel
    rw [h1, map_add, hR₀, haD, hU]
  · have h1 : Function.Surjective (1 + U * R₀ : 𝓗 →L[ℂ] 𝓗) :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 hUR).2
    refine (h1.denseRange.comp hJ (1 + U * R₀ : 𝓗 →L[ℂ] 𝓗).continuous).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨diagonalEnd c a x, ?_⟩
    have h2 := congrArg J (hDa x)
    rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, Module.End.one_apply, map_smul] at h2
    change J ((D + V) (diagonalEnd c a x)) + (s : ℂ) • J (diagonalEnd c a x) =
      J x + U (R₀ (J x))
    rw [hR₀, hU, LinearMap.add_apply, map_add, ← h2]
    abel

end Diagonal

/-! ### Restriction to an invariant subspace -/

section Restrict

variable {κ : Type*} {b : Module.Basis κ ℂ M} {L : Submodule ℂ M} {J : L →ₗ[ℂ] 𝓗}
  (hb : ∀ x y : L, ⟪J x, J y⟫_ℂ = basisInner b (x : M) y)

include hb

theorem injective_of_inner_eq_basisInner : Function.Injective J := by
  refine (injective_iff_map_eq_zero J).2 fun x hx ↦ ?_
  have h := hb x x
  rw [hx, inner_zero_left, basisInner_self_eq_sum] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).1
    (Complex.ofReal_eq_zero.1 h.symm)
  refine Subtype.ext (b.repr.injective (Finsupp.ext fun k ↦ ?_))
  by_contra hk
  have h2 := h1 k (Finsupp.mem_support_iff.2 (by simpa using hk))
  exact hk (by simpa using h2)

/-- **The Rayleigh bounds of the restriction** of an operator to an invariant subspace `L`, with `L`
embedded isometrically in a Hilbert space, are the Rayleigh bounds of the operator on `L`. -/
theorem ritzBounds_restrict {T : Module.End ℂ M} (hT : ∀ x ∈ L, T x ∈ L) (k : ℕ) :
    ritzBounds J (T.restrict hT) k = minMaxBoundsOn b T L k := by
  have hn : ∀ x : L, ‖J x‖ ^ 2 = (basisInner b (x : M) x).re := fun x ↦ by
    rw [← hb]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (J x)).symm
  ext e
  constructor
  · rintro ⟨W, hW, hWe⟩
    refine ⟨W.map L.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [← hW]
      exact (Submodule.equivMapOfInjective L.subtype L.injective_subtype W).finrank_eq.symm
    · rintro _ ⟨x, hx, rfl⟩
      have h := hWe x hx
      rwa [hb, hn] at h
  · rintro ⟨W, hWL, hW, hWe⟩
    refine ⟨W.comap L.subtype, ?_, fun x hx ↦ ?_⟩
    · rw [← hW]
      exact (Submodule.comapSubtypeEquivOfLe hWL).finrank_eq
    · rw [hb, hn]
      exact hWe x hx

/-- **The restriction to an invariant subspace has a compact resolvent.** Let `D` be diagonal in the
basis `b` of `M` with real eigenvalues of which finitely many lie below every level, and `V`
symmetric for the inner product in which `b` is orthonormal. Let `L` be a subspace invariant under
`D` and `V`, embedded by `J` isometrically and with dense range in a Hilbert space, on which `V` is
bounded. Then the restriction of `D + V` to `L` has a compact resolvent. -/
theorem exists_isCompactResolvent_restrict [CompleteSpace 𝓗] (hJ : DenseRange J)
    {D V : Module.End ℂ M} {ev : κ → ℝ} (hD : ∀ k, D (b k) = (ev k : ℂ) • b k)
    (hfin : ∀ e, {k | ev k ≤ e}.Finite) (hV : IsAdjointPair b V V)
    (hDL : ∀ x ∈ L, D x ∈ L) (hVL : ∀ x ∈ L, V x ∈ L) {C : ℝ}
    (hVC : ∀ x : L, ‖J ⟨V x, hVL x x.2⟩‖ ≤ C * ‖J x‖) :
    ∃ (s : ℝ) (R : 𝓗 →L[ℂ] 𝓗), IsCompactResolvent J
      ((D + V).restrict fun x hx ↦ L.add_mem (hDL x hx) (hVL x hx)) s R := by
  classical
  have hinj := injective_of_inner_eq_basisInner hb
  -- the space has countable dimension
  have hκ : Countable κ := by
    have h1 : (Set.univ : Set κ) = ⋃ n : ℕ, {k | ev k ≤ n} := by
      refine (Set.eq_univ_of_forall fun k ↦ Set.mem_iUnion.2 ?_).symm
      exact exists_nat_ge (ev k)
    exact Set.countable_univ_iff.1 (h1 ▸ Set.countable_iUnion fun n ↦ (hfin n).countable)
  have hrank : Module.rank ℂ (LinearMap.range J) ≤ Cardinal.aleph0 := by
    have h1 : Module.rank ℂ M ≤ Cardinal.aleph0 := by
      have h2 := b.mk_eq_rank
      rw [← Cardinal.lift_le_aleph0, ← h2, Cardinal.lift_le_aleph0]
      exact Cardinal.mk_le_aleph0
    have h2 := (LinearEquiv.ofInjective J hinj).lift_rank_eq
    rw [← Cardinal.lift_le_aleph0, ← h2, Cardinal.lift_le_aleph0]
    exact (Submodule.rank_le L).trans h1
  -- an orthonormal eigenbasis of `D` on `L`
  let e := LinearEquiv.ofInjective J hinj
  let D' : Module.End ℂ L := D.restrict hDL
  have hDs : ∀ x y : L, ⟪J (D' x), J y⟫_ℂ = ⟪J x, J (D' y)⟫_ℂ := fun x y ↦ by
    rw [hb, hb]
    exact isAdjointPair_of_eigenbasis b hD x y
  have hei : ∀ x : LinearMap.range J, J (e.symm x) = x := fun x ↦
    congrArg Subtype.val (e.apply_symm_apply x)
  obtain ⟨κ', c, ev', hc, hev⟩ := exists_orthonormal_eigenbasis (T := e.conj D') hrank
    (fun x y ↦ by
      change ⟪J (D' (e.symm x)), (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), J (D' (e.symm y))⟫_ℂ
      rw [← hei y, hDs, hei]) fun f ↦ by
      -- the span of the basis vectors in the support of `f`, intersected with `L`
      let W : Submodule ℂ L :=
        (Submodule.span ℂ (b '' (b.repr (e.symm f : L)).support)).comap L.subtype
      have hWf : FiniteDimensional ℂ W := by
        have := FiniteDimensional.span_of_finite ℂ
          ((b.repr (e.symm f : L)).support.finite_toSet.image b)
        exact Module.Finite.of_injective ((L.subtype.domRestrict W).codRestrict
          (Submodule.span ℂ (b '' (b.repr (e.symm f : L)).support)) fun x ↦ x.2)
          fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg
            (fun z : Submodule.span ℂ (b '' (b.repr (e.symm f : L)).support) ↦ (z : M)) hxy))
      refine ⟨W.map e.toLinearMap, inferInstance, ⟨e.symm f, ?_, e.apply_symm_apply f⟩, ?_⟩
      · exact b.mem_span_image.2 subset_rfl
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨D' x, ?_, ?_⟩
        · change D (x : M) ∈ Submodule.span ℂ _
          have hx' : (x : M) ∈ Submodule.span ℂ (b '' (b.repr (e.symm f : L)).support) := hx
          refine (Submodule.span_le (p := (Submodule.span ℂ _).comap D)).2 ?_ hx'
          rintro _ ⟨k, hk, rfl⟩
          refine Submodule.mem_comap.2 ?_
          rw [hD]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
        · change e (D' x) = e (D' (e.symm (e x)))
          rw [e.symm_apply_apply]
  let c' : Module.Basis κ' ℂ L := c.map e.symm
  have hc' : ∀ k, J (c' k) = c k := fun k ↦ hei (c k)
  have hDc : ∀ k, D' (c' k) = (ev' k : ℂ) • c' k := fun k ↦ by
    refine e.injective ?_
    rw [map_smul]
    change e (D' (e.symm (c k))) = _ • e (e.symm (c k))
    rw [e.apply_symm_apply]
    exact hev k
  have hfin' : ∀ r, {k | ev' k ≤ r}.Finite := fun r ↦ by
    let F := Submodule.span ℂ (b '' {k | ev k ≤ r})
    have hF : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ ((hfin r).image b)
    have hmem : ∀ k : {k | ev' k ≤ r}, ((c' k : L) : M) ∈ F := fun k ↦ by
      refine b.mem_span_image.2 fun j hj ↦ ?_
      have h1 := repr_apply_of_eigenbasis b hD (c' k : L) j
      have h2 : D (c' k : L) = (ev' k : ℂ) • ((c' k : L) : M) := congrArg Subtype.val (hDc k)
      rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      have h3 := mul_right_cancel₀ (Finsupp.mem_support_iff.1 hj) h1
      change ev j ≤ r
      rw [← Complex.ofReal_injective h3]
      exact k.2
    have hli : LinearIndependent ℂ fun k : {k | ev' k ≤ r} ↦ (⟨c' k, hmem k⟩ : F) := by
      refine LinearIndependent.of_comp F.subtype ?_
      exact ((c'.linearIndependent.map' L.subtype L.ker_subtype).comp _ Subtype.val_injective)
    exact Set.finite_coe_iff.1 hli.finite
  have h := exists_isCompactResolvent c' (J := J) (D := D') (V := V.restrict hVL)
    (by
      have : J ∘ c' = fun k ↦ ((c k : LinearMap.range J) : 𝓗) := funext hc'
      rw [this]
      exact hc.comp_linearIsometry (LinearMap.range J).subtypeₗᵢ) hJ hDc hfin'
    (fun x y ↦ by rw [hb, hb]; exact hV x y) hVC
  exact h

end Restrict

end ManyBody

end
