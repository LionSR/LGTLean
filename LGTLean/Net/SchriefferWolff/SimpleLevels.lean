/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ResolventFlow
import LGTLean.Net.SchriefferWolff.QuadraticLevels

/-!
# All eigenvalues of a perturbed operator with simple levels

Let `T = ω + A` be an operator on the finite combinations of an orthonormal family `b_k`, dense in a
Hilbert space, with `ω b_k = ω_k b_k`, a symmetric `A` with `‖A x‖ ≤ C ‖x‖`, and different `ω_k` at
distance at least `δ`; the set of the `ω_k` can be unbounded in both directions. If `15 π C ≤ 2 δ`,
one unitary transformation `e^S` maps all `b_k` at the same time to eigenvectors. Hence the closure
of `T` has an orthonormal basis of eigenvectors `v_k`, one for every `k`, with simple eigenvalues
`E_k` in the order of the `ω_k` and

`|E_k - ω_k - ⟨b_k, A b_k⟩| ≤ 15 π C² / δ`

for all `k` (`ManyBody.IsCompactResolvent.exists_hilbertBasis_of_simple_levels`). The transformation
is `ManyBody.exists_isDomainConjugation_of_levels_bounded`, whose effective operator is diagonal
when the levels are simple.

The file states no gauge theory and belongs in QICLean. The theorem is not taken from a source.
-/

open scoped InnerProductSpace lp Real
open LGT

noncomputable section

namespace ManyBody

namespace IsCompactResolvent

variable {M 𝓗 : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℂ 𝓗] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}

/-- A pair `(x, y)` with `⟨y, z⟩ = ⟨x, T z⟩` for all vectors `z` of the algebraic domain is in the
graph of the closure of `T`. -/
theorem mem_graph_closure_of_inner (h : IsCompactResolvent J T s R) {x y : 𝓗}
    (hxy : ∀ z, ⟪y, J z⟫_ℂ = ⟪x, J (T z)⟫_ℂ) : (x, y) ∈ (operatorOn J T).closure.graph := by
  rw [h.mem_graph_closure_iff, ← sub_eq_zero]
  refine h.denseRange_add.eq_zero_of_inner_left ℂ fun z ↦ ?_
  rw [inner_sub_left, h.inner_apply, h.apply_add, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, hxy, sub_self]

/-- The eigenvectors of the closure of `T` are the combinations of the vectors `v_k` of a basis of
eigenvectors with the same eigenvalue; for a simple eigenvalue `m_k`, the multiples of `v_k`. -/
theorem eq_smul_of_mem_graph_closure (h : IsCompactResolvent J T s R) {κ : Type*}
    (v : HilbertBasis κ ℂ 𝓗) {m : κ → ℝ}
    (hv : ∀ k, (v k, (m k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) {x : 𝓗} (hx : x ≠ 0)
    {z : ℂ} (hz : (x, z • x) ∈ (operatorOn J T).closure.graph) :
    ∃ k, z = m k ∧ ((∀ i, m i = m k → i = k) → x = v.repr x k • v k) := by
  classical
  have h1 : ∀ k, z * v.repr x k = m k * v.repr x k := fun k ↦ by
    rw [← (h.mem_graph_closure_iff_repr v hv x (z • x)).mp hz k, map_smul]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, v.repr x k ≠ 0 := by
    by_contra! h2
    exact hx (v.repr.injective (lp.ext (funext fun k ↦ by rw [h2, map_zero]; rfl)))
  have hzk := mul_right_cancel₀ hk (h1 k)
  refine ⟨k, hzk, fun hs ↦ v.repr.injective (lp.ext (funext fun i ↦ ?_))⟩
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, v.repr_self, smul_eq_mul]
  by_cases hik : i = k
  · rw [hik, lp.single_apply_self, mul_one]
  · rw [lp.single_apply_ne _ _ _ hik, mul_zero]
    by_contra h2
    refine hik (hs i ?_)
    have h3 := mul_right_cancel₀ h2 (h1 i)
    rw [hzk] at h3
    exact_mod_cast h3.symm

/-- The spectrum is the set of the eigenvalues of a basis of eigenvectors. -/
theorem spectrumSet_closure_eq_range [CompleteSpace 𝓗] (h : IsCompactResolvent J T s R)
    {κ : Type*} (v : HilbertBasis κ ℂ 𝓗) {m : κ → ℝ}
    (hv : ∀ k, (v k, (m k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) :
    spectrumSet (operatorOn J T).closure = Set.range fun k ↦ (m k : ℂ) := by
  ext z
  rw [h.mem_spectrumSet_iff]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨k, hk, -⟩ := h.eq_smul_of_mem_graph_closure v hv hx hz
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨v k, v.orthonormal.ne_zero k, hv k⟩

/-- **All eigenvalues of a perturbed operator with simple levels.** Let `T b_k = ω_k b_k + A b_k` in
an orthonormal basis of the algebraic domain, with `|ω_i - ω_k| ≥ δ` for `i ≠ k`, and let `A` be
symmetric with `‖A x‖ ≤ C ‖x‖` and `15 π C ≤ 2 δ`. If the closure of `T` has a compact resolvent, it
has an orthonormal basis of eigenvectors `v_k` with the same labels, with simple eigenvalues
`E_k` in the order of the `ω_k` and `|E_k - ω_k - ⟨b_k, A b_k⟩| ≤ 15 π C² / δ`. -/
theorem exists_hilbertBasis_of_simple_levels [CompleteSpace 𝓗] (h : IsCompactResolvent J T s R)
    {κ : Type*} {b : Module.Basis κ ℂ M} (hb : Orthonormal ℂ fun k ↦ J (b k)) {ω : κ → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hω : ∀ i k, i ≠ k → δ ≤ |ω i - ω k|) {A : Module.End ℂ M}
    (hT : ∀ k, T (b k) = (ω k : ℂ) • b k + A (b k)) {C : ℝ}
    (hA : ∀ x, ‖J (A x)‖ ≤ C * ‖J x‖) (hAs : ∀ x y, ⟪J (A x), J y⟫_ℂ = ⟪J x, J (A y)⟫_ℂ)
    (hC : 15 * π * C ≤ 2 * δ) :
    ∃ (v : HilbertBasis κ ℂ 𝓗) (E : κ → ℝ),
      (∀ k, (v k, (E k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) ∧
      (∀ i k, ω i < ω k → E i < E k) ∧
      ∀ k, |E k - ω k - (⟪J (b k), J (A (b k))⟫_ℂ).re| ≤ 15 * π * C ^ 2 / δ := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · have h1 : ∀ x : 𝓗, x = 0 := fun x ↦ h.denseRange_embedding.eq_zero_of_inner_left ℂ fun z ↦ by
      rw [b.ext_elem (x := z) (y := 0) fun k ↦ hκ.elim k, map_zero, inner_zero_right]
    have h2 : (⊤ : Submodule ℂ 𝓗) ≤
        (Submodule.span ℂ (Set.range fun k ↦ J (b k))).topologicalClosure := fun x _ ↦ by
      rw [h1 x]
      exact Submodule.zero_mem _
    exact ⟨HilbertBasis.mk hb h2, 0, fun k ↦ hκ.elim k, fun k ↦ hκ.elim k, fun k ↦ hκ.elim k⟩
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hA (b k₀))
    rwa [hb.1 k₀, mul_one] at h1
  -- the Hilbert space in the coordinates of the basis
  have hdense : (⊤ : Submodule ℂ 𝓗) ≤
      (Submodule.span ℂ (Set.range fun k ↦ J (b k))).topologicalClosure := by
    have h1 : Submodule.span ℂ (Set.range fun k ↦ J (b k)) = LinearMap.range J := by
      rw [show (fun k ↦ J (b k)) = J ∘ b from rfl, Set.range_comp, ← Submodule.map_span, b.span_eq,
        Submodule.map_top]
    rw [h1]
    exact fun x _ ↦ h.denseRange_embedding x
  let u : HilbertBasis κ ℂ 𝓗 := HilbertBasis.mk hb hdense
  have hu : ∀ k, u k = J (b k) := fun k ↦ by rw [HilbertBasis.coe_mk]
  have hJ : ∀ x, u.repr (J x) = toL2 b x := fun x ↦ lp.ext (funext fun k ↦ by
    rw [u.repr_apply_apply, hu, toL2_apply]
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.apply_linearCombination]
    exact hb.inner_right_finsupp _ k)
  have hJn : ∀ x, ‖J x‖ = ‖toL2 b x‖ := fun x ↦ by rw [← hJ, LinearIsometryEquiv.norm_map]
  have hJi : ∀ x y, ⟪J x, J y⟫_ℂ = basisInner b x y := fun x y ↦ by
    rw [← inner_toL2, ← hJ, ← hJ, LinearIsometryEquiv.inner_map_map]
  have hA' : IsL2Bounded b A C := fun x ↦ by rw [← hJn, ← hJn]; exact hA x
  set W := extendL2 b A with hWdef
  have hWn : ‖W‖ ≤ C := norm_extendL2_le hC0 hA'
  have hW : IsSelfAdjoint W := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_extendL2 hA' fun x y ↦ by rw [← hJi, ← hJi, hAs])
  -- one transformation for all levels
  have h0 := exists_isDomainConjugation_of_levels_bounded (fun k : κ ↦ k) (f := ω) one_pos hδ hω hW
    (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hWn (by positivity)).trans hC)
  rw [show (fun k ↦ 1 * ω k) = ω from funext fun k ↦ one_mul _, one_mul] at h0
  obtain ⟨S, K, h1, -, hK, hcomm, -, hle⟩ := h0
  let e : κ → ℓ²(κ, ℂ) := fun k ↦ lp.single 2 k 1
  have he : ∀ k j, e k j = if j = k then 1 else 0 := fun k j ↦ by
    by_cases hj : j = k
    · subst hj
      simp [e]
    · rw [ite_eq_right hj]
      exact lp.single_apply_ne _ _ _ hj
  have hein : ∀ k (x : ℓ²(κ, ℂ)), ⟪e k, x⟫_ℂ = x k := fun k x ↦ by
    simp [e, lp.inner_single_left]
  have hen : ∀ k, ‖e k‖ = 1 := fun k ↦ by simp [e, lp.norm_single]
  have heb : ∀ k, toL2 b (b k) = e k := fun k ↦ lp.ext (funext fun j ↦ by
    rw [toL2_apply, b.repr_self, Finsupp.single_apply, he]
    exact if_congr eq_comm rfl rfl)
  have hP : ∀ k, (cutoffSpace fun j ↦ j = k).starProjection (e k) = e k := fun k ↦
    lp.ext (funext fun j ↦ by
      rw [starProjection_cutoffSpace_apply, he]
      split_ifs <;> rfl)
  let c : κ → ℝ := fun k ↦ (⟪e k, K (e k)⟫_ℂ).re
  have hc : ∀ k, ⟪e k, K (e k)⟫_ℂ = c k := fun k ↦ by
    have h2 : (starRingEnd ℂ) ⟪e k, K (e k)⟫_ℂ = ⟪e k, K (e k)⟫_ℂ := by
      rw [inner_conj_symm]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK _ _
    exact (Complex.conj_eq_iff_re.mp h2).symm
  have hKe : ∀ k, K (e k) = (c k : ℂ) • e k := fun k ↦ by
    have h2 : (cutoffSpace fun j ↦ j = k).starProjection (K (e k)) = K (e k) := by
      have h3 := congrArg (fun B : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ B (e k)) (hcomm k).eq
      simpa only [mul_apply_eq_comp, hP] using h3
    refine lp.ext (funext fun j ↦ ?_)
    rw [← h2, starProjection_cutoffSpace_apply, lp.coeFn_smul, Pi.smul_apply, he]
    split_ifs with hj
    · subst hj
      rw [← hein, hc, smul_eq_mul, mul_one]
    · rw [smul_zero]
  have hbound : ∀ k, |c k - (⟪J (b k), J (A (b k))⟫_ℂ).re| ≤ 15 * π * C ^ 2 / δ := fun k ↦ by
    have h2 : ⟪J (b k), J (A (b k))⟫_ℂ = ⟪e k, W (e k)⟫_ℂ := by
      rw [← heb, hWdef, extendL2_toL2 hA', inner_toL2, hJi]
    set Q := (cutoffSpace fun j ↦ j = k).starProjection with hQ
    have h3 : ⟪e k, (Q * (K - W) * Q) (e k)⟫_ℂ = ⟪e k, K (e k)⟫_ℂ - ⟪e k, W (e k)⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hP,
        ← Submodule.inner_starProjection_left_eq_right, hP, sub_apply,
        inner_sub_right]
    rw [h2]
    change |(⟪e k, K (e k)⟫_ℂ).re - _| ≤ _
    rw [← Complex.sub_re, ← h3]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hen, one_mul]
    refine ((Q * (K - W) * Q).le_opNorm _).trans ?_
    rw [hen, mul_one]
    refine (hle k).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
  -- the eigenvectors
  let U := Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := ℓ²(κ, ℂ)) ⟨_, h1.exp_mem_unitary⟩
  have hU : ∀ x, U x = NormedSpace.exp S x := fun x ↦ rfl
  let v : HilbertBasis κ ℂ 𝓗 := HilbertBasis.ofRepr (u.repr.trans U)
  have hv : ∀ k, U (u.repr (v k)) = e k := fun k ↦ v.repr_self k
  refine ⟨v, fun k ↦ ω k + c k, fun k ↦ h.mem_graph_closure_of_inner fun z ↦ ?_, fun i k hik ↦ ?_,
    fun k ↦ ?_⟩
  · have h2 : (e k, ((ω k + c k : ℝ) : ℂ) • e k) ∈ (addOn (diagonalOperator ω)
        (K.toLinearMap ∘ₗ (diagonalOperator ω).domain.subtype)).graph := by
      have h3 : (e k, (ω k : ℂ) • e k) ∈ (diagonalOperator ω).graph :=
        mem_graph_diagonalOperator.mpr fun j ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, he, smul_eq_mul]
          split_ifs with hj
          · rw [hj]
          · rw [mul_zero, mul_zero]
      obtain ⟨⟨x, hx⟩, rfl, hx'⟩ := (LinearPMap.mem_graph_iff _).mp h3
      refine mem_graph_addOn.mpr ⟨hx, ?_⟩
      change _ + K (e k) = _
      rw [hx', hKe, ← add_smul, Complex.ofReal_add]
    rw [← hv k, ← map_smul U, hU, hU, ← h1.mem_graph_iff] at h2
    have h3 : (toL2 b z, toL2 b (T z)) ∈ (addOn (diagonalOperator ω)
        (W.toLinearMap ∘ₗ (diagonalOperator ω).domain.subtype)).graph := by
      have h4 := toL2_mem_graph_diagonalOperator (ω := ω) (b := b) (D := T - A)
        (fun k ↦ by rw [LinearMap.sub_apply, hT, add_sub_cancel_right]) z
      obtain ⟨⟨x, hx⟩, hxz, hx'⟩ := (LinearPMap.mem_graph_iff _).mp h4
      simp only at hxz
      subst hxz
      refine mem_graph_addOn.mpr ⟨hx, ?_⟩
      change _ + W (toL2 b z) = _
      rw [hx', hWdef, extendL2_toL2 hA', ← map_add, LinearMap.sub_apply, sub_add_cancel]
    have h4 := h1.isSelfAdjoint_perturbed.mem_graph_iff_inner.mp h3 _ _ h2
    rw [← hJ, ← hJ, ← map_smul, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map] at h4
    exact h4
  · have h2 := hbound i
    have h3 := hbound k
    have h4 : ∀ k, |(⟪J (b k), J (A (b k))⟫_ℂ).re| ≤ C := fun k ↦ by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hb.1 k, one_mul]
      exact (hA _).trans_eq (by rw [hb.1 k, mul_one])
    have h5 := hω k i fun hki ↦ by rw [hki] at hik; exact lt_irrefl _ hik
    rw [abs_of_pos (sub_pos.mpr hik)] at h5
    have h6 : 15 * π * C ^ 2 / δ ≤ 2 * C := by
      rw [div_le_iff₀ hδ]
      nlinarith
    have h7 : 45 * C ≤ 2 * δ := by nlinarith [Real.pi_gt_three]
    have h8 := abs_le.mp h2
    have h9 := abs_le.mp h3
    have h10 := abs_le.mp (h4 i)
    have h11 := abs_le.mp (h4 k)
    change ω i + c i < ω k + c k
    linarith [h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]
  · rw [add_sub_cancel_left]
    exact hbound k

end IsCompactResolvent

end ManyBody

end
