/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxSpectrum
import LGTLean.Net.SchriefferWolff.UnboundedOperator

/-!
# The quadratic form of an operator with a gap

Let `A` be a self-adjoint operator whose lowest eigenvalue `E` is simple, with the rest of the
spectrum in `[E + Δ, ∞)` (`ManyBody.IsGappedOperator`), and let `v_k` be an orthonormal basis of
eigenvectors of `A`. For the unit ground vector `Ω` and `y = A x`,

  `E ‖x‖² + Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, y⟩`   (`ManyBody.IsGappedOperator.gap_le_inner`).

Only the coefficients `⟨v_k, y⟩ = m_k ⟨v_k, x⟩` of `y` are used, so that `x` may also be a vector in
the domain of an extension of `A` to a larger Hilbert space, and `y` the projection of its image.

The gap of an operator on an invariant subspace is used in this form for the operator on the whole
space (`ManyBody.IsCompactResolvent.gap_le_inner_of_symmetric`).

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E} {e Δ : ℝ}

omit [CompleteSpace E] in
/-- An eigenvalue belongs to the spectrum. -/
theorem mem_spectrumSet_of_mem_graph {z : ℂ} {x : E} (hx : x ≠ 0) (h : (x, z • x) ∈ A.graph) :
    z ∈ spectrumSet A := fun hb ↦ by
  obtain ⟨w, hw, hw'⟩ := (LinearPMap.mem_graph_iff A).1 h
  have h1 : w = 0 := hb.1 (by
    dsimp only
    rw [hw', hw, sub_self, LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero])
  exact hx (hw.symm.trans (by rw [h1, ZeroMemClass.coe_zero]))

/-- An eigenvalue of an operator with a gap is the lowest one or lies above the gap. -/
theorem IsGappedOperator.eq_or_le_of_mem_graph (h : IsGappedOperator A e Δ) {m : ℝ} {x : E}
    (hx : x ≠ 0) (hm : (x, (m : ℂ) • x) ∈ A.graph) : m = e ∨ e + Δ ≤ m := by
  by_cases h1 : (m : ℂ) = e
  · exact .inl (Complex.ofReal_injective h1)
  · obtain ⟨t, ht, hle⟩ := h.exists_le _ (mem_spectrumSet_of_mem_graph hx hm) h1
    exact .inr (Complex.ofReal_injective ht ▸ hle)

/-- **The quadratic form of an operator with a gap**, for a vector `x` and a vector `y` with the
coefficients of `A x` in an orthonormal basis of eigenvectors. -/
theorem IsGappedOperator.gap_le_inner (h : IsGappedOperator A e Δ) {η : Type*}
    (v : HilbertBasis η ℂ E) {m : η → ℝ} (hv : ∀ k, (v k, (m k : ℂ) • v k) ∈ A.graph) {Ω : E}
    (hΩ : ‖Ω‖ = 1) (h0 : (Ω, (e : ℂ) • Ω) ∈ A.graph) {x y : E}
    (hxy : ∀ k, ⟪v k, y⟫_ℂ = m k * ⟪v k, x⟫_ℂ) :
    e * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  classical
  have hvn : ∀ k, v k ≠ 0 := fun k hk ↦ by
    have := v.orthonormal.1 k
    rw [hk, norm_zero] at this
    exact zero_ne_one this
  -- the eigenvectors of the lowest eigenvalue
  have h1 : ∀ k, m k = e → ‖⟪v k, x⟫_ℂ‖ = ‖⟪Ω, x⟫_ℂ‖ ∧ ⟪v k, Ω⟫_ℂ ≠ 0 := fun k hk ↦ by
    obtain ⟨w, -, hw⟩ := h.exists_ground
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((hw _).1 (hk ▸ hv k))
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((hw _).1 h0)
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [← hs, h, zero_smul, norm_zero] at hΩ
      exact zero_ne_one hΩ
    have h2 : v k = (r * s⁻¹) • Ω := by rw [← hs, smul_smul, inv_mul_cancel_right₀ hs0, hr]
    have h3 : ‖r * s⁻¹‖ = 1 := by
      have h4 := congrArg norm h2
      rwa [v.orthonormal.1, norm_smul, hΩ, mul_one, eq_comm] at h4
    constructor
    · rw [h2, inner_smul_left, norm_mul, RCLike.norm_conj, h3, one_mul]
    · rw [h2, inner_smul_left, inner_self_eq_norm_sq_to_K, hΩ]
      intro h4
      rw [RCLike.ofReal_one, one_pow, mul_one, map_eq_zero] at h4
      rw [h4, norm_zero] at h3
      exact zero_ne_one h3
  have h2 : ∀ k l, m k = e → m l = e → k = l := fun k l hk hl ↦ by
    by_contra hne
    obtain ⟨w, -, hw⟩ := h.exists_ground
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((hw _).1 (hk ▸ hv k))
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((hw _).1 (hl ▸ hv l))
    have h3 : ⟪v k, v l⟫_ℂ = 0 := v.orthonormal.2 hne
    rw [← hr, ← hs, inner_smul_left, inner_smul_right, mul_eq_zero, mul_eq_zero, map_eq_zero,
      inner_self_eq_zero] at h3
    rcases h3 with h3 | h3 | h3
    · exact hvn k (by rw [← hr, h3, zero_smul])
    · exact hvn l (by rw [← hs, h3, zero_smul])
    · exact hvn k (by rw [← hr, h3, smul_zero])
  -- the sums over the basis
  have h3 : HasSum (fun k ↦ m k * ‖⟪v k, x⟫_ℂ‖ ^ 2) (⟪x, y⟫_ℂ).re := by
    convert Complex.hasSum_re (v.hasSum_inner_mul_inner x y) using 1
    funext k
    rw [hxy, ← inner_conj_symm x (v k), mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have h4 : HasSum (fun k ↦ ‖⟪v k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h5 := Complex.hasSum_re (v.hasSum_inner_mul_inner x x)
    rw [show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h5
    convert h5 using 1
    funext k
    rw [← inner_conj_symm x (v k), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨S, hS, hSle⟩ : ∃ S, HasSum (fun k ↦ if m k = e then ‖⟪v k, x⟫_ℂ‖ ^ 2 else 0) S ∧
      S ≤ ‖⟪Ω, x⟫_ℂ‖ ^ 2 := by
    by_cases hex : ∃ k, m k = e
    · obtain ⟨k, hk⟩ := hex
      refine ⟨_, hasSum_single k fun l hl ↦ ite_eq_right fun h5 ↦ hl (h2 l k h5 hk), ?_⟩
      rw [ite_eq_left hk, (h1 k hk).1]
    · push Not at hex
      simp only [ite_eq_right (hex _)]
      exact ⟨0, hasSum_zero, by positivity⟩
  have h5 := hasSum_le (fun k ↦ ?_) ((h4.mul_left (e + Δ)).sub (hS.mul_left Δ)) h3
  · have h6 := mul_le_mul_of_nonneg_left hSle h.gap_pos.le
    linarith
  · split_ifs with hk
    · rw [hk]
      linarith
    · have h6 := (h.eq_or_le_of_mem_graph (hvn k) (hv k)).resolve_left hk
      rw [mul_zero, sub_zero]
      gcongr

/-- **The gap of an operator on an invariant subspace, for the operator on the whole space.** Let
`x ↦ J x`, `J x ↦ J T x` have the closure `A` on a closed subspace `K` of a Hilbert space `L`, with
a compact resolvent, a lowest simple eigenvalue `e` and the gap `Δ`. Let `I` embed a space `F` in
`L` isometrically, and let `S` be a relation on `F`, such as the graph of a self-adjoint operator
`H`, that is symmetric with respect to `T`. If `S` contains a unit vector `Ω` with `H Ω = E₀ Ω` in
`K`, for a lower bound `E₀` of the quadratic form of `T`, then `E₀ = e`, and

  `E₀ ‖x‖² + Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, y⟩`   for `(x, y) ∈ S` with `x` in `K`. -/
theorem IsCompactResolvent.gap_le_inner_of_symmetric {L F M : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup M]
    [Module ℂ M] {K : Submodule ℂ L} [CompleteSpace K] {J : M →ₗ[ℂ] K} {T : Module.End ℂ M} {s : ℝ}
    {R : K →L[ℂ] K} (h : IsCompactResolvent J T s R) (hJ : Function.Injective J)
    (hgap : IsGappedOperator (operatorOn J T).closure e Δ) {I : F →ₗᵢ[ℂ] L} {S : Set (F × F)}
    (hS : ∀ p ∈ S, ∀ m, ⟪(J (T m) : L), I p.1⟫_ℂ = ⟪(J m : L), I p.2⟫_ℂ) {E₀ : ℝ}
    (hlow : ∀ m, E₀ * ‖J m‖ ^ 2 ≤ (⟪J m, J (T m)⟫_ℂ).re) {Ω : F} (hΩ : ‖Ω‖ = 1)
    (hΩS : (Ω, (E₀ : ℂ) • Ω) ∈ S) (hΩK : I Ω ∈ K) {x y : F} (hxy : (x, y) ∈ S) (hx : I x ∈ K) :
    E₀ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  obtain ⟨u, hu, -⟩ := h.exists_hilbertBasis_ritzValue hJ
  set A := (operatorOn J T).closure with hA
  have hgraph : ∀ {t : Set (K × K)}, IsClosed t → (∀ m, (J m, J (T m)) ∈ t) →
      ∀ p ∈ A.graph, p ∈ t := fun ht hm p hp ↦ by
    rw [hA, ← h.isClosable.graph_closure_eq_closure_graph, h.graph_operatorOn] at hp
    exact closure_minimal (by rintro _ ⟨m, rfl⟩; exact hm m) ht hp
  have hsymm : ∀ p ∈ A.graph, ∀ q ∈ S, ⟪(p.2 : L), I q.1⟫_ℂ = ⟪(p.1 : L), I q.2⟫_ℂ :=
    fun p hp q hq ↦ hgraph (t := {p : K × K | ⟪(p.2 : L), I q.1⟫_ℂ = ⟪(p.1 : L), I q.2⟫_ℂ})
      (isClosed_eq (by fun_prop) (by fun_prop)) (hS q hq) p hp
  set Ω' : K := ⟨I Ω, hΩK⟩ with hΩ'
  have hΩA : (Ω', (E₀ : ℂ) • Ω') ∈ A.graph :=
    hgap.isSelfAdjoint.mem_graph_iff_inner.2 fun p q hpq ↦ by
      have h1 := hsymm _ hpq _ hΩS
      dsimp only at h1
      rwa [map_smul] at h1
  have hΩn : ‖Ω'‖ = 1 := (I.norm_map Ω).trans hΩ
  have hlow' : ∀ p ∈ A.graph, E₀ * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re :=
    hgraph (t := {p : K × K | E₀ * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re})
      (isClosed_le (by fun_prop) (by fun_prop)) hlow
  have hE : E₀ = e := by
    have hne : Ω' ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hΩn
      exact zero_ne_one hΩn
    refine (hgap.eq_or_le_of_mem_graph hne hΩA).resolve_right fun h1 ↦ ?_
    obtain ⟨w, hw1, hw⟩ := hgap.exists_ground
    have h2 := hlow' _ ((hw w).2 (Submodule.mem_span_singleton_self w))
    dsimp only at h2
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw1] at h2
    norm_num at h2
    linarith [hgap.gap_pos]
  -- the projection of `H x`
  have key := hgap.gap_le_inner u hu hΩn (hE ▸ hΩA) (x := ⟨I x, hx⟩)
    (y := K.orthogonalProjectionOnto (I y)) fun j ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      have h1 := hsymm _ (hu j) _ hxy
      dsimp only at h1
      rw [Submodule.coe_smul, inner_smul_left, Complex.conj_ofReal] at h1
      exact h1.symm
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← hE] at key
  change E₀ * ‖I x‖ ^ 2 + _ * (‖I x‖ ^ 2 - ‖⟪I Ω, I x⟫_ℂ‖ ^ 2) ≤ (⟪I x, I y⟫_ℂ).re at key
  rwa [I.norm_map, I.inner_map_map, I.inner_map_map] at key

end ManyBody

end
