/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Monomial

/-!
# Two theories that agree below a cutoff

Let `H = D + ∑_a T_a` be a Hamiltonian on the square-summable functions of a set `κ` of
configurations as in `LGTLean/Net/Leakage/Configurations.lean`, with heights `f i`, `i ∈ ι`, and
let `H'` be another Hamiltonian, on the square-summable functions of a set `κ'`. Let
`ψ : κ' → κ` be an injection that contains all configurations of heights at most `k + m` in its
range, the *window*, and suppose that the matrix elements of `H` and `H'` between two configurations
of the window agree, up to an error at most `δ` in the diagonal ones. The restriction
`J x = x ∘ ψ` (`ManyBody.pullbackL2`) identifies the states supported in the window.

* If `H'` preserves the window, then for a state `x` of heights at most `k`
  `‖J e^{-itH} x - e^{-itH'} J x‖ ≤ (B + δ |t|) ‖x‖`, where
  `B = √N (χ|t|)^{m+1}/(m+1)! + N (χ|t|)^{m+2}/(m+2)!` is the bound for the truncation of `H`
  (`ManyBody.IsGeneratedBy.norm_pullback_sub_le`). This applies to every truncated Hamiltonian,
  not only to `P H P`: what it does outside the window is irrelevant.
* If `H'` does not preserve the window but has the same heights and constants, the bound is
  `2 B + δ |t|` (`ManyBody.IsGeneratedBy.norm_pullback_sub_le_two`). This applies to `H` and `H'`
  with an infinite and a finite set of configurations that differ only at the cutoff, such as
  integer fluxes and fluxes modulo `N`.

Both are deduced from the truncation theorem of Tong, Albert, McClean, Preskill and Su,
arXiv:2110.06942, `main_quantum.tex`, `thm:truncate_ham`, lines 954–971, in the form
`ManyBody.IsGeneratedBy.truncation`. This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp InnerProductSpace Nat

noncomputable section

namespace ManyBody

variable {κ κ' : Type*}

/-! ### Restriction to a set of configurations -/

theorem memℓp_comp_injective {ψ : κ' → κ} (hψ : Function.Injective ψ) (x : ℓ²(κ, ℂ)) :
    Memℓp (fun q ↦ x (ψ q)) 2 := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by simp)] at h ⊢
  exact h.comp_injective hψ

/-- The restriction of a square-summable function along an injection, as a linear map. -/
def pullbackMap (ψ : κ' → κ) (hψ : Function.Injective ψ) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ', ℂ) where
  toFun x := ⟨fun q ↦ x (ψ q), memℓp_comp_injective hψ x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_pullbackMap_le (ψ : κ' → κ) (hψ : Function.Injective ψ) (x : ℓ²(κ, ℂ)) :
    ‖pullbackMap ψ hψ x‖ ≤ 1 * ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by simp
  rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2,
    lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
  have hs := (memℓp_gen_iff h2).1 (lp.memℓp x)
  exact (hs.comp_injective hψ).tsum_le_tsum_of_inj ψ hψ
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl) hs

/-- **The restriction of a square-summable function along an injection**, `(J x)(q) = x(ψ q)`: a
contraction. -/
def pullbackL2 (ψ : κ' → κ) (hψ : Function.Injective ψ) : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ', ℂ) :=
  (pullbackMap ψ hψ).mkContinuous 1 (norm_pullbackMap_le ψ hψ)

@[simp]
theorem pullbackL2_apply {ψ : κ' → κ} (hψ : Function.Injective ψ) (x : ℓ²(κ, ℂ)) (q : κ') :
    pullbackL2 ψ hψ x q = x (ψ q) := rfl

theorem norm_pullbackL2_apply_le {ψ : κ' → κ} (hψ : Function.Injective ψ) (x : ℓ²(κ, ℂ)) :
    ‖pullbackL2 ψ hψ x‖ ≤ ‖x‖ := (norm_pullbackMap_le ψ hψ x).trans (one_mul _).le

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  [AddCommGroup M'] [Module ℂ M'] {b' : Module.Basis κ' ℂ M'}

theorem pullbackL2_toL2_basis {ψ : κ' → κ} (hψ : Function.Injective ψ) (q : κ') :
    pullbackL2 ψ hψ (toL2 b (b (ψ q))) = toL2 b' (b' q) := by
  classical
  refine lp.ext (funext fun j ↦ ?_)
  rw [pullbackL2_apply, toL2_apply, toL2_apply, b.repr_self, b'.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [hψ.eq_iff]

/-- The matrix elements of a basis vector in the two theories agree when the labels do. -/
theorem repr_basis_eq_repr_basis {ψ : κ' → κ} {l' j : κ'} {l : κ} (h : l' = j ↔ l = ψ j) :
    b'.repr (b' l') j = b.repr (b l) (ψ j) := by
  classical
  rw [b.repr_self, b'.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  rw [eq_comm (a := j), eq_comm (a := ψ j), h]

/-- A diagonal operator with real entries is symmetric. -/
theorem basisInner_apply_of_diagonal {A : Module.End ℂ M} {a : κ → ℝ}
    (hA : ∀ k, A (b k) = (a k : ℂ) • b k) (x y : M) :
    basisInner b (A x) y = basisInner b x (A y) := by
  classical
  refine basisInner_apply_of_basis (fun k j ↦ ?_) x y
  rw [hA, hA]
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, Complex.conj_ofReal]
  rw [basisInner_basis]
  by_cases hkj : k = j
  · rw [hkj]
  · rw [ite_eq_right hkj, smul_zero, smul_zero]

/-- Two bounded operators agree on the states supported on `p` if they agree on the basis vectors
satisfying `p`. -/
theorem eqOn_cutoffSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S S' : ℓ²(κ, ℂ) →L[ℂ] F} {p : κ → Prop} (b : Module.Basis κ ℂ M)
    (h : ∀ k, p k → S (toL2 b (b k)) = S' (toL2 b (b k))) {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace p) : S x = S' x := by
  refine ((hasSum_smul_toL2_basis (b := b) x).mapL S).unique ?_
  convert (hasSum_smul_toL2_basis (b := b) x).mapL S' using 2 with k
  rw [map_smul, map_smul]
  by_cases hk : p k
  · rw [h k hk]
  · rw [hx k hk, zero_smul, zero_smul]

/-! ### The comparison -/

namespace IsGeneratedBy

variable {τ τ' : Type*} [Fintype τ] [Fintype τ'] {H : Module.End ℂ M} {ω : κ → ℝ}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {U : UnitaryFlow ℓ²(κ, ℂ)} {ι : Type*} [Fintype ι]
  {f : ι → κ → ℕ} {s : ι → Finset τ} {χ : ℝ} {k m : ℕ} {ψ : κ' → κ}
  {H' : Module.End ℂ M'} {ω' : κ' → ℝ} {T' : τ' → Module.End ℂ M'} {c' : τ' → ℝ}
  {U' : UnitaryFlow ℓ²(κ', ℂ)} {δ : ℝ}

/-- **Comparison with a Hamiltonian that preserves the window.** Let `U` be generated by
`H = D + ∑_a T_a` with heights `f i` as in `ManyBody.IsGeneratedBy.truncation`. Let `U'` be
generated by `H' = D' + ∑_a T'_a` on another set of configurations, let `ψ` be an injection whose
range contains the configurations of heights at most `k + m`, and suppose that `H'` preserves this
window and has there the matrix elements of `H` up to `δ` in the diagonal part. Then for every state
`x` of heights at most `k` and every `t`
`‖J U(t) x - U'(t) J x‖ ≤ (√N (χ|t|)^{m+1}/(m+1)! + N (χ|t|)^{m+2}/(m+2)! + δ |t|) ‖x‖`. -/
theorem norm_pullback_sub_le (hU : IsGeneratedBy b U H) (h : IsDiagonalAddTerms b H ω T c)
    (hf : ∀ i, IsHeight b T (f i) (s i)) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hψ : Function.Injective ψ) (hrange : ∀ j, (∀ i, f i j ≤ k + m) → j ∈ Set.range ψ)
    (hU' : IsGeneratedBy b' U' H') (h' : IsDiagonalAddTerms b' H' ω' T' c')
    (hinv : ∀ q, (∀ i, f i (ψ q) ≤ k + m) → ∀ j, b'.repr ((∑ a, T' a) (b' q)) j ≠ 0 →
      ∀ i, f i (ψ j) ≤ k + m)
    (hagree : ∀ q j, (∀ i, f i (ψ q) ≤ k + m) → (∀ i, f i (ψ j) ≤ k + m) →
      b'.repr ((∑ a, T' a) (b' q)) j = b.repr ((∑ a, T a) (b (ψ q))) (ψ j))
    (hδ0 : 0 ≤ δ) (hδ : ∀ q, (∀ i, f i (ψ q) ≤ k + m) → |ω (ψ q) - ω' q| ≤ δ)
    {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖pullbackL2 ψ hψ (U t x) - U' t (pullbackL2 ψ hψ x)‖ ≤
      (√(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
        Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!) + δ * |t|) * ‖x‖ := by
  classical
  let p : κ → Prop := fun j ↦ ∀ i, f i j ≤ k + m
  set J := pullbackL2 ψ hψ with hJ
  -- the truncated evolution
  have hc := h.cutoff p
  obtain ⟨Ut, hUt, -⟩ := hc.existsUnique_isGeneratedBy
  have hB := hU.truncation h hf hχ0 hχ (k := k) (m := m) hUt hx t
  have hUt' := hUt.eq_perturb hc.apply_basis' (hc.isL2Bounded_sum _) (hc.isSymmetric_sum _)
  -- the primed evolution with the diagonal part of `H` in the window
  set A' := ∑ a, T' a with hA'
  have hA'b := h'.isL2Bounded_sum Finset.univ
  have hA's := h'.isSymmetric_sum Finset.univ
  let ω'' : κ' → ℝ := fun q ↦ if p (ψ q) then ω (ψ q) else ω' q
  let Δ : Module.End ℂ M' := b'.constr ℂ fun q ↦ ((ω'' q - ω' q : ℝ) : ℂ) • b' q
  have hΔ : ∀ q, Δ (b' q) = ((ω'' q - ω' q : ℝ) : ℂ) • b' q := fun q ↦ b'.constr_basis ℂ _ q
  have hΔb : IsL2Bounded b' Δ δ := isL2Bounded_of_basis (σ := id) hΔ (Set.injOn_id _) hδ0 fun q ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hq : p (ψ q)
    · simp only [ω'', ite_eq_left hq]; exact hδ q hq
    · simp only [ω'', ite_eq_right hq, sub_self, abs_zero]; exact hδ0
  have hΔs : ∀ x y, basisInner b' (Δ x) y = basisInner b' x (Δ y) :=
    basisInner_apply_of_diagonal hΔ
  have hsb := hΔb.add hA'b
  have hss := isSymmetric_extendL2 hsb fun x y ↦ by
    have h1 : basisInner b' (A' x) y = basisInner b' x (A' y) := by
      simp only [hA', LinearMap.sum_apply, map_sum, h'.symm]
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hΔs, h1]
  have hgen := isGeneratedBy_perturb (H := H' + Δ) (ω := ω') (A := Δ + A') (fun q ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, h'.apply_basis']; abel) hsb hss
  have hgen' := hgen.eq_perturb (ω := ω'') (A := A') (fun q ↦ by
    rw [LinearMap.add_apply, h'.apply_basis', hΔ, add_right_comm, ← add_smul]
    congr 2
    push_cast; ring) hA'b hA's
  -- the restriction intertwines the truncated evolution with it
  have hxp : x ∈ cutoffSpace p := by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ k + m, Submodule.mem_iInf]
    exact fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)
  have hrepr : ∀ l j, b.repr ((∑ a, cutoffEnd b p * T a * cutoffEnd b p) (b l)) j =
      if p j then (if p l then b.repr ((∑ a, T a) (b l)) j else 0) else 0 := fun l j ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum, repr_cutoffEnd_mul_mul]
  have hJT : J (Ut t x) = (diagonalFlow ω').perturb (extendL2 b' (Δ + A')) hss t (J x) := by
    rw [hgen', hUt']
    refine UnitaryFlow.map_perturb_of_eqOn J (K := cutoffSpace p)
      (preserves_cutoffSpace _ p) (fun t x hx ↦ ?_) _ (fun x hx ↦ ?_) _ (fun x hx ↦ ?_) hxp t
    · refine lp.ext (funext fun q ↦ ?_)
      rw [hJ, pullbackL2_apply, diagonalFlow_apply, diagonalFlow_apply, pullbackL2_apply]
      by_cases hq : p (ψ q)
      · simp only [ω'', ite_eq_left hq]
      · rw [hx _ hq, mul_zero, mul_zero]
    · refine extendL2_mem_cutoffSpace (hc.isL2Bounded_sum _) (fun l _ j hj ↦ ?_) hx
      rw [hrepr] at hj
      by_contra hj'
      exact hj (ite_eq_right hj')
    · refine eqOn_cutoffSpace b (S := J.comp _) (S' := (extendL2 b' A').comp J) (fun l hl ↦ ?_) hx
      obtain ⟨q, rfl⟩ := hrange l hl
      refine lp.ext (funext fun j ↦ ?_)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        extendL2_toL2 (hc.isL2Bounded_sum _), hJ, pullbackL2_apply, toL2_apply, hrepr,
        ite_eq_left hl, pullbackL2_toL2_basis (b' := b'), extendL2_toL2 hA'b, toL2_apply]
      by_cases hj : p (ψ j)
      · rw [ite_eq_left hj, hagree q j hl hj]
      · rw [ite_eq_right hj]
        by_contra h0
        exact hj (hinv q hl j (Ne.symm h0))
  -- the diagonal error
  have hU'' := hU'.eq_perturb h'.apply_basis' hA'b hA's
  have hdiff : ‖extendL2 b' (Δ + A') - extendL2 b' A'‖ ≤ δ := by
    have : extendL2 b' (Δ + A') - extendL2 b' A' = extendL2 b' Δ :=
      (extendL2_eq_of_toL2 hΔb fun x ↦ by
        rw [sub_apply, extendL2_toL2 hsb, extendL2_toL2 hA'b, ← map_sub, LinearMap.add_apply,
          add_sub_cancel_right]).symm
    rw [this]
    exact norm_extendL2_le hδ0 hΔb
  have h2 := (diagonalFlow ω').norm_perturb_sub_perturb_le hss hA's (J x) t
  rw [← hJT, ← hU''] at h2
  have hJx := norm_pullbackL2_apply_le hψ x
  have h1 := (norm_pullbackL2_apply_le hψ (U t x - Ut t x)).trans hB
  rw [map_sub, ← hJ] at h1
  calc ‖J (U t x) - U' t (J x)‖ ≤ ‖J (U t x) - J (Ut t x)‖ + ‖J (Ut t x) - U' t (J x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ + δ * |t| * ‖x‖ := add_le_add h1 (h2.trans (by gcongr))
    _ = _ := by ring

/-- **Comparison of two Hamiltonians with the same heights.** In the setting of
`ManyBody.IsGeneratedBy.norm_pullback_sub_le`, let `H'` have the heights `f i ∘ ψ` with constants
at most `χ` in place of preserving the window. Then for every state `x` of heights at most `k`
`‖J U(t) x - U'(t) J x‖ ≤ (2 (√N (χ|t|)^{m+1}/(m+1)! + N (χ|t|)^{m+2}/(m+2)!) + δ |t|) ‖x‖`. -/
theorem norm_pullback_sub_le_two (hU : IsGeneratedBy b U H) (h : IsDiagonalAddTerms b H ω T c)
    (hf : ∀ i, IsHeight b T (f i) (s i)) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hψ : Function.Injective ψ) (hrange : ∀ j, (∀ i, f i j ≤ k + m) → j ∈ Set.range ψ)
    (hU' : IsGeneratedBy b' U' H') (h' : IsDiagonalAddTerms b' H' ω' T' c')
    {s' : ι → Finset τ'} (hf' : ∀ i, IsHeight b' T' (fun q ↦ f i (ψ q)) (s' i))
    (hχ' : ∀ i, ∑ a ∈ s' i, c' a ≤ χ)
    (hagree : ∀ q j, (∀ i, f i (ψ q) ≤ k + m) → (∀ i, f i (ψ j) ≤ k + m) →
      b'.repr ((∑ a, T' a) (b' q)) j = b.repr ((∑ a, T a) (b (ψ q))) (ψ j))
    (hδ0 : 0 ≤ δ) (hδ : ∀ q, (∀ i, f i (ψ q) ≤ k + m) → |ω (ψ q) - ω' q| ≤ δ)
    {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖pullbackL2 ψ hψ (U t x) - U' t (pullbackL2 ψ hψ x)‖ ≤
      (2 * (√(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
        Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!)) + δ * |t|) * ‖x‖ := by
  classical
  let p' : κ' → Prop := fun q ↦ ∀ i, f i (ψ q) ≤ k + m
  have hc := h'.cutoff p'
  obtain ⟨Ut, hUt, -⟩ := hc.existsUnique_isGeneratedBy
  have hrepr : ∀ l j, b'.repr ((∑ a, cutoffEnd b' p' * T' a * cutoffEnd b' p') (b' l)) j =
      if p' j then (if p' l then b'.repr ((∑ a, T' a) (b' l)) j else 0) else 0 := fun l j ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum, repr_cutoffEnd_mul_mul]
  have h1 := hU.norm_pullback_sub_le h hf hχ0 hχ hψ hrange hUt hc
    (fun q _ j hj ↦ by
      rw [hrepr] at hj
      by_contra hj'
      exact hj (ite_eq_right hj'))
    (fun q j hq hj ↦ by
      rw [hrepr, ite_eq_left (show p' j from hj), ite_eq_left (show p' q from hq)]
      exact hagree q j hq hj) hδ0
    (fun q hq ↦ by rw [ite_eq_left (show p' q from hq)]; exact hδ q hq) hx t
  have h2 := hU'.truncation h' hf' hχ0 hχ' (k := k) (m := m) hUt
    (x := pullbackL2 ψ hψ x) (fun i q hq ↦ hx i (ψ q) hq) t
  have hJx := norm_pullbackL2_apply_le hψ x
  have hB0 : 0 ≤ √(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
      Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!) := by positivity
  rw [norm_sub_rev] at h2
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (Ut t (pullbackL2 ψ hψ x)) _
    _ ≤ _ := add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hJx hB0))
    _ = _ := by ring

omit [Fintype τ'] in
/-- **Truncating every term separately.** A truncated simulation cuts off each local operator, not
the Hamiltonian as a whole. Let `H = D + ∑_a T_a` with heights `f i`, `i ∈ ι`, raised only by the
terms in `s i`, let `P_a` be the projection onto the configurations whose heights `f i`, for those
`i` with `a ∈ s i`, are at most `k + m`, and let `Ũ` be generated by `D + ∑_a P_a T_a P_a`. Then for
a state `x` of heights at most `k` the error is bounded as for `P H P`
(`ManyBody.IsGeneratedBy.truncation`):
`‖U(t) x - Ũ(t) x‖ ≤ (√N (χ|t|)^{m+1} / (m+1)! + N (χ|t|)^{m+2} / (m+2)!) ‖x‖`. -/
theorem truncation_terms {D : Module.End ℂ M} (hD : ∀ k, D (b k) = (ω k : ℂ) • b k)
    (hU : IsGeneratedBy b U (D + ∑ a, T a))
    (h : IsDiagonalAddTerms b (D + ∑ a, T a) ω T c)
    (hf : ∀ i, IsHeight b T (f i) (s i)) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m] {U' : UnitaryFlow ℓ²(κ, ℂ)}
    (hU' : IsGeneratedBy b U' (D + ∑ a, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m) *
      T a * cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m)) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖U t x - U' t x‖ ≤ (√(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
      Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!)) * ‖x‖ := by
  have h1 := hU.norm_pullback_sub_le h hf hχ0 hχ (k := k) (m := m) (δ := 0)
    Function.injective_id (fun j _ ↦ ⟨j, rfl⟩) hU'
    (h.cutoffTerms hD fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m)
    (fun q hq j hj i ↦ ?_) (fun q j hq hj ↦ ?_) le_rfl (fun q _ ↦ by simp) hx t
  · have hJ : ∀ y : ℓ²(κ, ℂ), pullbackL2 id Function.injective_id y = y := fun _ ↦ rfl
    rwa [hJ, hJ, zero_mul, add_zero] at h1
  · obtain ⟨a, -, ha⟩ := IsDiagonalAddTerms.repr_sum_ne_zero hj
    rw [repr_cutoffEnd_mul_mul] at ha
    split_ifs at ha with hj' hq'
    · by_cases hi : a ∈ s i
      · exact hj' i hi
      · exact ((hf i).le_of_notMem a hi q j ha).trans (hq i)
    · exact absurd rfl ha
    · exact absurd rfl ha
  · simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [repr_cutoffEnd_mul_mul, ite_eq_left (show ∀ i, a ∈ s i → f i j ≤ k + m from fun i _ ↦ hj i),
      ite_eq_left (show ∀ i, a ∈ s i → f i q ≤ k + m from fun i _ ↦ hq i)]
    rfl

end IsGeneratedBy

end ManyBody

end
