/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent
import LGTLean.Net.DynamicsSymmetry
import LGTLean.Net.MatrixSelfAdjoint
import LGTLean.Net.QuadraticForm

/-!
# Compact resolvents from bounds of the quadratic form

Let `H` be an operator on the finite combinations of a basis of configurations whose closure in `ℓ²`
is self-adjoint, and let

`Re ⟨x, H x⟩ ≥ Σ_k (ω_k - C) |x_k|²` for the finite combinations `x`,

where `ω` is a real function of the configurations with finite level sets `{ω ≤ e}`. Then `H` has a
compact resolvent (`ManyBody.exists_isCompactResolvent_of_formValue`). Unlike in
`LGTLean/Net/BoundedPerturbation.lean`, no term of `H` has to be small compared to `ω`.

A closed subspace that is invariant under the resolvent has an orthonormal basis of eigenvectors of
`H`, with finitely many eigenvalues below every level
(`ManyBody.IsCompactResolvent.exists_hilbertBasis_of_invariant`). If it is not zero, it contains a
state of lowest energy (`ManyBody.IsCompactResolvent.exists_lowest_of_invariant`). This applies to
the states that are supported on the configurations with given values of conserved functions
(`ManyBody.IsCompactResolvent.mem_cutoffSpace`).

*Proof.* For `s` large, `H + s ≥ 1`, so that the resolvent `R` exists and has norm at most `1`. For
`y = (H + s) x` and a level `e`, the part of `R y = x` on the configurations with
`ω_k + s - C > e` has a squared norm at most `Re ⟨x, (H + s) x⟩ / e ≤ ‖y‖² / e`. Hence `R` is a
limit of operators of finite rank.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Functions with finite level sets -/

/-- A real function with finite level sets is bounded from below. -/
theorem exists_le_of_finite_le {α : Type*} {g : α → ℝ} (hg : ∀ a, {x | g x ≤ a}.Finite) :
    ∃ m, ∀ x, m ≤ g x := by
  rcases isEmpty_or_nonempty α with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ h.elim x⟩
  obtain ⟨x, -, hx⟩ := Set.exists_min_image _ g (hg (g x₀)) ⟨x₀, le_refl (g x₀)⟩
  refine ⟨g x, fun y ↦ ?_⟩
  by_cases hy : g y ≤ g x₀
  · exact hx y hy
  · exact (hx x₀ (le_refl (g x₀))).trans (not_le.mp hy).le

/-- A sum `g(x) + h(y)` of functions with finite level sets has finite level sets. -/
theorem finite_add_le {α α' : Type*} {g : α → ℝ} {h : α' → ℝ} (hg : ∀ a, {x | g x ≤ a}.Finite)
    (hh : ∀ a, {y | h y ≤ a}.Finite) (a : ℝ) : {p : α × α' | g p.1 + h p.2 ≤ a}.Finite := by
  obtain ⟨m, hm⟩ := exists_le_of_finite_le hg
  obtain ⟨m', hm'⟩ := exists_le_of_finite_le hh
  refine ((hg (a - m')).prod (hh (a - m))).subset fun p (hp : g p.1 + h p.2 ≤ a) ↦ ⟨?_, ?_⟩
  · change g p.1 ≤ a - m'
    linarith [hm' p.2]
  · change h p.2 ≤ a - m
    linarith [hm p.1]

/-- A finite sum `Σ_i g_i(x_i)` of functions with finite level sets has finite level sets. -/
theorem finite_sum_le {ι : Type*} [Fintype ι] {α : ι → Type*} {g : ∀ i, α i → ℝ}
    (hg : ∀ i a, {x | g i x ≤ a}.Finite) (a : ℝ) :
    {x : ∀ i, α i | ∑ i, g i (x i) ≤ a}.Finite := by
  classical
  choose m hm using fun i ↦ exists_le_of_finite_le (hg i)
  refine (Set.Finite.pi' fun i ↦ hg i (a - ∑ j ∈ Finset.univ.erase i, m j)).subset
    fun x (hx : ∑ i, g i (x i) ≤ a) i ↦ ?_
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hm j (x j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx
  change g i (x i) ≤ _
  linarith

/-! ### The compact resolvent -/

/-- **The range of an essentially self-adjoint operator `T + s ≥ 1` is dense.** -/
theorem denseRange_add_of_isSelfAdjoint_closure {𝓗 M : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] 𝓗}
    {T : Module.End ℂ M} (hJ : DenseRange J) (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
    (hsa : IsSelfAdjoint (operatorOn J T).closure) {s : ℝ}
    (hs : ∀ x, ‖J x‖ ^ 2 ≤ (⟪J x, J (T x) + (s : ℂ) • J x⟫_ℂ).re) :
    DenseRange fun x ↦ J (T x) + (s : ℂ) • J x := by
  let F : M →ₗ[ℂ] 𝓗 := J ∘ₗ T + (s : ℂ) • J
  change Dense (LinearMap.range F : Set 𝓗)
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_))
  have h1 : (ψ, (-(s : ℂ)) • ψ) ∈ (operatorOn J T).closure.graph := by
    refine hsa.mem_graph_iff_inner.mpr fun x y hxy ↦ ?_
    refine forall_mem_graph_closure_operatorOn hJ hT
      (S := {p | ⟪p.2, ψ⟫_ℂ = ⟪p.1, (-(s : ℂ)) • ψ⟫_ℂ})
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x ↦ ?_) hxy
    have h2 : ⟪J (T x) + (s : ℂ) • J x, ψ⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hψ (F x) ⟨x, rfl⟩
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal] at h2
    change ⟪J (T x), ψ⟫_ℂ = ⟪J x, (-(s : ℂ)) • ψ⟫_ℂ
    rw [inner_smul_right]
    linear_combination h2
  have h2 : ‖ψ‖ ^ 2 ≤ (⟪ψ, (-(s : ℂ)) • ψ + (s : ℂ) • ψ⟫_ℂ).re :=
    forall_mem_graph_closure_operatorOn hJ hT
      (S := {p | ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2 + (s : ℂ) • p.1⟫_ℂ).re})
      (isClosed_le (by fun_prop) (Complex.continuous_re.comp (by fun_prop))) hs h1
  rw [neg_smul, neg_add_cancel, inner_zero_right, Complex.zero_re] at h2
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

section Exists

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M}

/-- **A bound of the form from below by a function with finite level sets gives a compact
resolvent.** Let the closure of `H` be self-adjoint, and `Re ⟨x, H x⟩ ≥ Σ_k ω_k |x_k|² - C ‖x‖²` for
the finite combinations `x` of the configurations, with finitely many `k` with `ω_k ≤ e` for every
`e`. Then `H` has a compact resolvent. -/
theorem exists_isCompactResolvent_of_formValue
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {ω : κ → ℝ} {C : ℝ}
    (hω : ∀ e, {k | ω k ≤ e}.Finite)
    (hform : ∀ x, formValue b (diagonalEnd b fun k ↦ (ω k : ℂ)) x - C * ‖toL2 b x‖ ^ 2 ≤
      formValue b H x) :
    ∃ (s : ℝ) (R : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)), IsCompactResolvent (toL2 b) H s R := by
  classical
  have hs := basisInner_symm_of_isSelfAdjoint hH
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ k, -m ≤ ω k := by
    obtain ⟨m, hm⟩ := ((hω 0).image ω).bddBelow
    refine ⟨max (-m) 0, fun k ↦ ?_⟩
    by_cases hk : ω k ≤ 0
    · have := hm ⟨k, hk, rfl⟩
      linarith [le_max_left (-m) 0]
    · linarith [le_max_right (-m) 0]
  set s := m + C + 1 with hsdef
  -- the bound for `H + s`
  let F : M →ₗ[ℂ] ℓ²(κ, ℂ) := toL2 b ∘ₗ (H + (s : ℂ) • 1)
  have hF : ∀ x, F x = toL2 b (H x) + (s : ℂ) • toL2 b x := fun x ↦ by
    simp only [F, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_add, map_smul]
  have hF1 : ∀ x, (⟪toL2 b x, F x⟫_ℂ).re = formValue b H x + s * ‖toL2 b x‖ ^ 2 := fun x ↦ by
    rw [← formValue_one x, ← formValue_smul, ← formValue_add]
    rfl
  have hF2 : ∀ x, formValue b (diagonalEnd b fun k ↦ ((ω k + m + 1 : ℝ) : ℂ)) x ≤
      (⟪toL2 b x, F x⟫_ℂ).re := fun x ↦ by
    have h1 : (diagonalEnd b fun k ↦ ((ω k + m + 1 : ℝ) : ℂ)) =
        (diagonalEnd b fun k ↦ (ω k : ℂ)) + diagonalEnd b fun _ ↦ ((m + 1 : ℝ) : ℂ) :=
      b.ext fun k ↦ by
        rw [LinearMap.add_apply, diagonalEnd_basis, diagonalEnd_basis, diagonalEnd_basis,
          ← add_smul]
        push_cast
        ring_nf
    rw [h1, formValue_add, formValue_diagonalEnd_const, hF1, hsdef]
    linarith [hform x]
  have hF3 : ∀ x, ‖toL2 b x‖ ^ 2 ≤ (⟪toL2 b x, F x⟫_ℂ).re := fun x ↦ by
    refine le_trans ?_ (hF2 x)
    rw [← one_mul (‖toL2 b x‖ ^ 2), ← formValue_diagonalEnd_const]
    exact formValue_diagonalEnd_mono x fun k ↦ by linarith [hm k]
  have hF4 : ∀ x, ‖toL2 b x‖ ≤ 1 * ‖F x‖ := fun x ↦ by
    have h1 := (hF3 x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rcases (norm_nonneg (toL2 b x)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [one_mul]
      exact le_of_mul_le_mul_left (by rwa [← sq]) h0
  -- the range of `H + s` is dense
  have hF' : (F : M → ℓ²(κ, ℂ)) = fun x ↦ toL2 b (H x) + (s : ℂ) • toL2 b x := funext hF
  have hd : DenseRange F := by
    rw [hF']
    exact denseRange_add_of_isSelfAdjoint_closure (denseRange_toL2 b)
      (fun x y ↦ by rw [inner_toL2, inner_toL2, hs]) hH fun x ↦ hF x ▸ hF3 x
  let R : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := (toL2 b).extendOfNorm F
  have hR : ∀ x, R (F x) = toL2 b x := LinearMap.extendOfNorm_eq hd ⟨1, hF4⟩
  refine ⟨s, R, ?_, ?_, ?_, fun x ↦ by rw [← hF]; exact hR x, denseRange_toL2 b,
    hF' ▸ hd⟩
  · -- `R` is a limit of operators of finite rank
    have hcl : IsClosed {A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) | IsCompactOperator A} :=
      isClosed_setOfPred_isCompactOperator
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ ↦ ?_)
    let χ : κ → ℝ := fun k ↦ if ω k ≤ 4 / δ ^ 2 - m - 1 then 1 else 0
    have hχ : (Function.support χ).Finite := (hω (4 / δ ^ 2 - m - 1)).subset fun k hk ↦ by
      by_contra h
      exact hk (ite_eq_right h)
    let P : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
      ⟨toL2 b ∘ₗ cutoffMap b χ hχ, continuous_map_cutoffMap hχ (toL2 b)⟩
    have hP : IsCompactOperator P := by
      have h1 : P = ∑ k ∈ hχ.toFinset, ((lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).smulRight
          ((χ k : ℂ) • toL2 b (b k))) := by
        ext1 ψ
        change toL2 b (∑ k ∈ hχ.toFinset, ((χ k : ℂ) * ψ k) • b k) = _
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
        rfl
      rw [h1]
      refine Finset.sum_induction _ (fun B : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ IsCompactOperator B)
        (fun _ _ h h' ↦ h.add h') isCompactOperator_zero fun k _ ↦ ?_
      exact (isCompactOperator_id.comp_clm (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k)).clm_comp
        ((1 : ℂ →L[ℂ] ℂ).smulRight ((χ k : ℂ) • toL2 b (b k)))
    refine ⟨P ∘L R, hP.comp_clm R, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hδ).le fun y ↦ ?_)
      (half_lt_self hδ)
    refine hd.induction_on (p := fun y ↦ ‖(R - P ∘L R) y‖ ≤ δ / 2 * ‖y‖) y
      (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
    have h1 : (R - P ∘L R) (F x) =
        toL2 b (diagonalEnd b (fun k ↦ ((1 - χ k : ℝ) : ℂ)) x) := by
      rw [sub_apply, ContinuousLinearMap.comp_apply, hR]
      change toL2 b x - toL2 b (cutoffMap b χ hχ (toL2 b x)) = _
      rw [cutoffMap_toL2, ← map_sub]
      refine congrArg _ (b.repr.injective (Finsupp.ext fun k ↦ ?_))
      rw [map_sub, Finsupp.sub_apply, repr_diagonalEnd, repr_diagonalEnd]
      push_cast
      ring
    rw [h1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have hδ2 : 0 < δ ^ 2 / 4 := by positivity
    calc _ ≤ formValue b (diagonalEnd b fun k ↦
              ((δ ^ 2 / 4 * (ω k + m + 1) : ℝ) : ℂ)) x := by
          rw [norm_sq_toL2_diagonalEnd]
          refine formValue_diagonalEnd_mono x fun k ↦ ?_
          have h2 := hm k
          simp only [χ]
          split_ifs with hk
          · rw [sub_self, zero_pow two_ne_zero]
            exact mul_nonneg hδ2.le (by linarith)
          · have h3 : 4 / δ ^ 2 ≤ ω k + m + 1 := by linarith [not_le.mp hk]
            calc (1 - 0 : ℝ) ^ 2 = δ ^ 2 / 4 * (4 / δ ^ 2) := by field_simp; norm_num
              _ ≤ _ := mul_le_mul_of_nonneg_left h3 hδ2.le
      _ = δ ^ 2 / 4 * formValue b (diagonalEnd b fun k ↦ ((ω k + m + 1 : ℝ) : ℂ)) x := by
          rw [formValue_diagonalEnd, formValue_diagonalEnd, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ δ ^ 2 / 4 * ‖F x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((hF2 x).trans ?_) hδ2.le
          refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
          have h2 := hF4 x
          rw [one_mul] at h2
          rw [sq]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  · refine hd.induction_on₂ (p := fun x y ↦ ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x y ↦ ?_
    rw [hR, hR, hF, hF, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_toL2, inner_toL2 (b := b) (H x), hs, Complex.conj_ofReal]
  · refine fun y ↦ hd.induction_on (p := fun y ↦ 0 ≤ (⟪y, R y⟫_ℂ).re) y
      (isClosed_le continuous_const (Complex.continuous_re.comp (by fun_prop))) fun x ↦ ?_
    rw [hR, ← inner_conj_symm, Complex.conj_re]
    exact (sq_nonneg _).trans (hF3 x)

end Exists

/-! ### Eigenvectors in invariant subspaces -/

namespace IsCompactResolvent

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ}
  {R : 𝓗 →L[ℂ] 𝓗} (h : IsCompactResolvent J T s R)
include h

/-- **The spectral theorem in an invariant subspace**: a closed subspace that is invariant under a
compact resolvent of `T` has an orthonormal basis of eigenvectors of the closure of `T`, with real
eigenvalues of which finitely many lie below every level. -/
theorem exists_hilbertBasis_of_invariant {S : Submodule ℂ 𝓗} (hS : IsClosed (S : Set 𝓗))
    (hR : ∀ y ∈ S, R y ∈ S) :
    ∃ (η : Type u) (v : HilbertBasis η ℂ S) (E : η → ℝ),
      (∀ j, ((v j : 𝓗), (E j : ℂ) • (v j : 𝓗)) ∈ (operatorOn J T).closure.graph) ∧
        ∀ e, {j | E j ≤ e}.Finite := by
  have : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨η, v, r, hr, hv, hfin⟩ := exists_hilbertBasis_of_isCompactOperator
    (R := R.restrict (p := S) (q := S) hR) (h.isCompactOperator.restrict hR hS)
    (fun x y ↦ h.isSymmetric x y) (fun y ↦ h.re_inner_nonneg y)
    fun y hy ↦ Subtype.ext (h.eq_zero_of_apply_eq_zero (congrArg Subtype.val hy))
  refine ⟨η, v, fun j ↦ (r j)⁻¹ - s, fun j ↦
    h.mem_graph_of_apply_eq (hr j).ne' (congrArg Subtype.val (hv j)), fun e ↦ ?_⟩
  by_cases he : 0 < e + s
  · refine (hfin (e + s)⁻¹ (inv_pos.2 he)).subset fun j hj ↦ ?_
    exact inv_le_of_inv_le₀ (hr j) (by linarith [show (r j)⁻¹ - s ≤ e from hj])
  · refine Set.finite_empty.subset fun j hj ↦ he ?_
    linarith [inv_pos.mpr (hr j), show (r j)⁻¹ - s ≤ e from hj]

/-- **A state of lowest energy in an invariant subspace.** A nonzero closed subspace `S` that is
invariant under a compact resolvent of `T` contains a normalized eigenvector `Ω` of the closure `H`
of `T`, and its eigenvalue `E` is the lowest energy in `S`: `⟨x, H x⟩ ≥ E ‖x‖²` for every `x` in `S`
and in the domain of `H`. -/
theorem exists_lowest_of_invariant {S : Submodule ℂ 𝓗} (hS : IsClosed (S : Set 𝓗))
    (hR : ∀ y ∈ S, R y ∈ S) (hS0 : S ≠ ⊥) :
    ∃ (E : ℝ) (Ω : 𝓗), Ω ∈ S ∧ ‖Ω‖ = 1 ∧ (Ω, (E : ℂ) • Ω) ∈ (operatorOn J T).closure.graph ∧
      ∀ x y, (x, y) ∈ (operatorOn J T).closure.graph → x ∈ S → E * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  have : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨η, v, E, hv, hfin⟩ := h.exists_hilbertBasis_of_invariant hS hR
  obtain ⟨j₀⟩ : Nonempty η := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    refine hS0 ((Submodule.eq_bot_iff S).mpr fun x hx ↦ ?_)
    have h1 := (v.hasSum_repr ⟨x, hx⟩).unique hasSum_empty
    exact congrArg Subtype.val h1
  obtain ⟨j, -, hj⟩ := Set.exists_min_image {j | E j ≤ E j₀} E (hfin _) ⟨j₀, le_refl (E j₀)⟩
  have hmin : ∀ i, E j ≤ E i := fun i ↦ by
    by_cases hi : E i ≤ E j₀
    · exact hj i hi
    · exact (hj j₀ (le_refl (E j₀))).trans (not_le.mp hi).le
  refine ⟨E j, v j, (v j).property, v.orthonormal.1 j, hv j, fun x y hxy hx ↦ ?_⟩
  let x' : S := ⟨x, hx⟩
  let y' : S := S.orthogonalProjectionOnto y
  have h1 : ∀ i, ⟪v i, y'⟫_ℂ = (E i : ℂ) * ⟪v i, x'⟫_ℂ := fun i ↦ by
    have h2 := h.inner_symm_of_mem_graph (hv i) hxy
    rw [inner_smul_left, Complex.conj_ofReal] at h2
    rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left, ← h2]
    rfl
  have h3 : (⟪x, y⟫_ℂ).re = (⟪x', y'⟫_ℂ).re :=
    congrArg _ (S.inner_orthogonalProjectionOnto_eq_of_mem_left x' y).symm
  have h4 := (v.hasSum_inner_mul_inner x' y').mapL Complex.reCLM
  have h5 := (v.hasSum_inner_mul_inner x' x').mapL Complex.reCLM
  have h6 : (⟪x', x'⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x'
  rw [h3, ← h6]
  refine hasSum_le (fun i ↦ ?_) (h5.mul_left (E j)) h4
  have h7 : ⟪x', v i⟫_ℂ * ⟪v i, x'⟫_ℂ = ((‖⟪v i, x'⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  change E j * (⟪x', v i⟫_ℂ * ⟪v i, x'⟫_ℂ).re ≤ (⟪x', v i⟫_ℂ * ⟪v i, y'⟫_ℂ).re
  rw [h1, mul_left_comm, h7, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)

omit h
/-- A compact resolvent of an operator that commutes with the projection onto the configurations
satisfying `p` preserves the space of the states supported on them. -/
theorem mem_cutoffSpace {κ : Type*} {b : Module.Basis κ ℂ M} {p : κ → Prop} [DecidablePred p]
    {R : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (h : IsCompactResolvent (toL2 b) T s R)
    (hp : Commute (cutoffEnd b p) T) {y : ℓ²(κ, ℂ)} (hy : y ∈ cutoffSpace p) :
    R y ∈ cutoffSpace p := by
  have h1 : ∀ z, R ((cutoffSpace p).starProjection z) = (cutoffSpace p).starProjection (R z) := by
    refine fun z ↦ h.denseRange_add.induction_on
      (p := fun z ↦ R ((cutoffSpace p).starProjection z) = (cutoffSpace p).starProjection (R z)) z
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    rw [h.apply_add, map_add, map_smul, ← toL2_cutoffEnd, ← toL2_cutoffEnd,
      show cutoffEnd b p (T x) = T (cutoffEnd b p x) from LinearMap.congr_fun hp.eq x, h.apply_add]
  rw [← Submodule.starProjection_eq_self_iff.mpr hy, h1]
  exact Submodule.starProjection_apply_mem _ _

end IsCompactResolvent

end ManyBody

end
