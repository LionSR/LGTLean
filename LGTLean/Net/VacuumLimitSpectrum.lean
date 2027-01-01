/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantSector
import LGTLean.Net.SpectrumDistance

/-!
# The spectrum of a limit of vacua

Let the state `ω` be a limit of vacua `Ω_i` of finite systems with the Hamiltonians `K_i`,
`K_i Ω_i = 0`, and with converging dynamics (`ManyBody.IsVacuumLimit`), and let `H` be the generator
of the limit dynamics in the Hilbert space of `ω`. The gap above `Ω` passes to the limit
(`LGTLean/Net/VacuumLimit.lean`). This file treats the rest of the spectrum. Let `M` be a closed
subspace that the dynamics preserves, and `λ` a real number.

* **Exclusion** (`ManyBody.IsVacuumLimit.notMem_spectrumSet_restrict`). Let `M` be spanned by
  vectors `X Ω` for which there are `x_i` with `x_i - X Ω_i → 0` in subspaces `F_i` of the finite
  systems on which `‖(K_i - λ) w‖ ≥ s ‖w‖`, `s > 0`. Then `λ` is not in the spectrum of `H` on `M`.
* **Existence** (`ManyBody.IsVacuumLimit.exists_mem_spectrumSet_restrict`). Let `X Ω ≠ 0` be in `M`,
  and let `X Ω_i = v_i + r_i` with `v_i` in a subspace `B_i` that the dynamics preserves, `r_i`
  orthogonal to it, `‖(K_i - λ) v_i‖ ≤ s ‖v_i‖` and `‖v_i‖ ≥ c ‖X Ω_i‖`. Then for every `s' > s / c`
  there is a point of the spectrum of `H` on `M` at a distance of at most `s'` from `λ`.

*Proof.* The norm of the resolvent `R_z x = ∫_0^∞ e^{-zt} e^{-itH} x dt`, `z = η - i λ`, satisfies
`η ‖R_z x‖² = Re ⟨x, R_z x⟩`, so it is given by the correlation functions, which converge. Both
statements are bounds of this norm. No essential self-adjointness on the local vectors is needed.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : UnitaryFlow E}

/-! ### The norm of the resolvent -/

/-- `Re z ‖R_z y‖² = Re ⟨y, R_z y⟩`. -/
theorem re_mul_norm_laplace_sq {z : ℂ} (hz : 0 < z.re) (y : E) :
    z.re * ‖V.laplace z y‖ ^ 2 = (⟪y, V.laplace z y⟫_ℂ).re := by
  set x := V.laplace z y with hx
  have h1 := im_inner_eq_zero (laplace_mem_graph (V := V) hz y)
  rw [← hx, inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have h2 : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h3 : (Complex.I * (z * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, y⟫_ℂ)).im = 0 := by
    rw [← h1]
    push_cast
    rfl
  rw [Complex.I_mul_im, Complex.sub_re, Complex.re_mul_ofReal] at h3
  linarith

omit [CompleteSpace E] in
/-- `‖(η - i λ) x + i A x‖² = η² ‖x‖² + ‖A x - λ x‖²`. -/
theorem norm_smul_add_I_smul_sq {x y : E} (hxy : (x, y) ∈ V.generator.graph) (η lam : ℝ) :
    ‖(η - Complex.I * lam) • x + Complex.I • y‖ ^ 2 =
      η ^ 2 * ‖x‖ ^ 2 + ‖y - (lam : ℂ) • x‖ ^ 2 := by
  have h1 : (η - Complex.I * lam : ℂ) • x + Complex.I • y =
      (η : ℂ) • x + Complex.I • (y - (lam : ℂ) • x) := by module
  have h2 : (⟪(η : ℂ) • x, Complex.I • (y - (lam : ℂ) • x)⟫_ℂ).re = 0 := by
    have h3 : ((lam : ℂ) * ⟪x, x⟫_ℂ).im = 0 := by
      rw [Complex.im_ofReal_mul, show (⟪x, x⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) x, mul_zero]
    rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.I_mul_re, Complex.sub_im, im_inner_eq_zero hxy, h3, sub_zero,
      neg_zero, mul_zero]
  have h3 := norm_add_sq (𝕜 := ℂ) ((η : ℂ) • x) (Complex.I • (y - (lam : ℂ) • x))
  rw [show RCLike.re ⟪(η : ℂ) • x, Complex.I • (y - (lam : ℂ) • x)⟫_ℂ = 0 from h2, norm_smul,
    norm_smul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at h3
  rw [h1, h3]
  ring

theorem re_sub_I_mul (η lam : ℝ) : (η - Complex.I * lam : ℂ).re = η := by simp

/-- The vector `x = R_z y` with `z = η - i λ` is in the domain, `y = (η - i λ) x + i A x`. -/
theorem exists_mem_graph_laplace {η : ℝ} (hη : 0 < η) (lam : ℝ) (y : E) :
    ∃ w, (V.laplace (η - Complex.I * lam) y, w) ∈ V.generator.graph ∧
      w = Complex.I • ((η - Complex.I * lam : ℂ) • V.laplace (η - Complex.I * lam) y - y) ∧
      ‖y‖ ^ 2 = η ^ 2 * ‖V.laplace (η - Complex.I * lam) y‖ ^ 2 +
        ‖w - (lam : ℂ) • V.laplace (η - Complex.I * lam) y‖ ^ 2 := by
  have hz : 0 < (η - Complex.I * lam : ℂ).re := by rwa [re_sub_I_mul]
  refine ⟨_, laplace_mem_graph hz y, rfl, ?_⟩
  rw [← norm_smul_add_I_smul_sq (laplace_mem_graph hz y), smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_sub, add_sub_cancel]

/-- The resolvent of a vector orthogonal to a preserved subspace is orthogonal to it. -/
theorem Preserves.inner_laplace_eq_zero {K : Submodule ℂ E} (hK : V.Preserves K) {z : ℂ}
    (hz : 0 < z.re) {b r : E} (hb : b ∈ K) (hr : ∀ k ∈ K, ⟪k, r⟫_ℂ = 0) :
    ⟪b, V.laplace z r⟫_ℂ = 0 := by
  rw [inner_laplace hz]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  have h1 : ⟪b, V t r⟫_ℂ = ⟪V (-t) b, r⟫_ℂ := by rw [V.inner_apply_left, neg_neg]
  change Complex.exp (-(z * t)) * ⟪b, V t r⟫_ℂ = 0
  rw [h1, hr _ (hK _ _ hb), mul_zero]

/-- The resolvent preserves a closed subspace that the group preserves. -/
theorem Preserves.laplace_mem {K : Submodule ℂ E} (hK : V.Preserves K) (hc : IsClosed (K : Set E))
    {z : ℂ} (hz : 0 < z.re) {x : E} (hx : x ∈ K) : V.laplace z x ∈ K := by
  have : CompleteSpace K := hc.completeSpace_coe
  rw [← K.orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal _ _).2 fun b hb ↦ ?_
  rw [inner_laplace hz]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  change Complex.exp (-(z * t)) * ⟪b, V t x⟫_ℂ = 0
  rw [Submodule.inner_left_of_mem_orthogonal (hK _ _ hx) hb, mul_zero]

/-- **An upper bound of the resolvent**: if `‖A w - λ w‖ ≥ s ‖w‖` on a closed preserved subspace,
`(s² + η²) ‖R_z x‖² ≤ ‖x‖²` there, for `z = η - i λ`. -/
theorem Preserves.mul_norm_laplace_sq_le {K : Submodule ℂ E} (hK : V.Preserves K)
    (hc : IsClosed (K : Set E)) {lam s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (h : ∀ u w, (u, w) ∈ V.generator.graph → u ∈ K → s * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖) {x : E}
    (hx : x ∈ K) : (s ^ 2 + η ^ 2) * ‖V.laplace (η - Complex.I * lam) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨w, hw, -, hn⟩ := exists_mem_graph_laplace (V := V) hη lam x
  have h1 := h _ _ hw (hK.laplace_mem hc (by rwa [re_sub_I_mul]) hx)
  have h2 : (s * ‖V.laplace (η - Complex.I * lam) x‖) ^ 2 ≤
      ‖w - (lam : ℂ) • V.laplace (η - Complex.I * lam) x‖ ^ 2 := by gcongr
  rw [mul_pow] at h2
  linarith

/-- **A lower bound of the resolvent**: if `‖A v - λ v‖ ≤ s ‖v‖` for a vector `v` of a preserved
subspace and `r` is orthogonal to it, then `‖v‖² ≤ (s² + η²) ‖R_z (v + r)‖²`, for
`z = η - i λ`. -/
theorem Preserves.norm_sq_le_mul_norm_laplace_sq {K : Submodule ℂ E} (hK : V.Preserves K)
    (hc : IsClosed (K : Set E)) {lam s η : ℝ} (hη : 0 < η) {v w r : E}
    (hvw : (v, w) ∈ V.generator.graph) (hv : v ∈ K) (h : ‖w - (lam : ℂ) • v‖ ≤ s * ‖v‖)
    (hr : ∀ k ∈ K, ⟪k, r⟫_ℂ = 0) :
    ‖v‖ ^ 2 ≤ (s ^ 2 + η ^ 2) * ‖V.laplace (η - Complex.I * lam) (v + r)‖ ^ 2 := by
  have hz : 0 < (η - Complex.I * lam : ℂ).re := by rwa [re_sub_I_mul]
  set u := V.laplace (η - Complex.I * lam) v with hu
  -- the part of `r`
  have h1 : ‖u‖ ^ 2 ≤ ‖V.laplace (η - Complex.I * lam) (v + r)‖ ^ 2 := by
    have h2 : V.laplace (η - Complex.I * lam) (v + r) =
        u + V.laplace (η - Complex.I * lam) r := by
      have h3 := laplace_sub (V := V) hz (v + r) r
      rw [add_sub_cancel_right] at h3
      rw [hu, h3, sub_add_cancel]
    have h3 := norm_add_sq (𝕜 := ℂ) u (V.laplace (η - Complex.I * lam) r)
    rw [hK.inner_laplace_eq_zero hz (hK.laplace_mem hc hz hv) hr] at h3
    rw [h2, h3]
    simp only [map_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  -- the part of `v`
  have h2 : (‖v‖ ^ 2) ^ 2 ≤ (s ^ 2 + η ^ 2) * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    obtain ⟨w', hw'⟩ : ∃ w', (u, w') ∈ V.generator.graph ∧
        (η - Complex.I * lam : ℂ) • u + Complex.I • w' = v :=
      ⟨_, laplace_mem_graph hz v, by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, add_sub_cancel]⟩
    have h3 : ⟪v, v⟫_ℂ = ⟪(η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v), u⟫_ℂ := by
      have h4 := inner_comm_of_mem_graph hw'.1 hvw
      conv_lhs => rw [← hw'.2]
      rw [hw'.2]
      nth_rewrite 2 [← hw'.2]
      simp only [inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.conj_I, h4]
      ring
    have h4 : ‖(η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)‖ ^ 2 ≤
        (s ^ 2 + η ^ 2) * ‖v‖ ^ 2 := by
      have h5 := norm_smul_add_I_smul_sq (V := V) hvw (-η) lam
      have h6 : ((-η : ℝ) - Complex.I * lam : ℂ) • v + Complex.I • w =
          -((η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)) := by
        push_cast
        module
      rw [h6, norm_neg] at h5
      rw [h5]
      have h7 : ‖w - (lam : ℂ) • v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 := by gcongr
      rw [mul_pow] at h7
      linarith [neg_sq η, h7]
    have h5 : ‖v‖ ^ 2 ≤ ‖(η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)‖ * ‖u‖ := by
      have h6 := norm_inner_le_norm (𝕜 := ℂ) ((η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)) u
      rw [← h3, inner_self_eq_norm_sq_to_K] at h6
      simpa using h6
    calc (‖v‖ ^ 2) ^ 2 ≤ (‖(η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)‖ * ‖u‖) ^ 2 := by gcongr
      _ = ‖(η : ℂ) • v - Complex.I • (w - (lam : ℂ) • v)‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ (s ^ 2 + η ^ 2) * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by gcongr
      _ = _ := by ring
  rcases (sq_nonneg ‖v‖).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · have h4 : ‖v‖ ^ 2 ≤ (s ^ 2 + η ^ 2) * ‖u‖ ^ 2 :=
      le_of_mul_le_mul_right (by rwa [← sq]) h3
    exact h4.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end UnitaryFlow

namespace IsVacuumLimit

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {I : Type*}
  {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {ω : A →ₚ[ℂ] ℂ}
  {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N)
  {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
  (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)

include h in
omit [l.NeBot] [l.IsCountablyGenerated] in
/-- The norms of the local vectors converge. -/
theorem tendsto_norm_apply (X : A) :
    Tendsto (fun i ↦ ‖π X (Ω i)‖) l (𝓝 ‖gnsVector ω X‖) := by
  have h1 : Tendsto (fun i ↦ ‖π X (Ω i)‖ ^ 2) l (𝓝 (‖gnsVector ω X‖ ^ 2)) := by
    have h2 := (Complex.continuous_re.tendsto _).comp (h.tendsto_inner 0 X X)
    rw [neg_zero, h.zero, ← inner_gnsVector, inner_self_eq_norm_sq_to_K] at h2
    refine (h2.congr fun i ↦ ?_).trans (le_of_eq (congrArg _ ?_))
    · change (⟪π X (Ω i), N i 0 (π X (Ω i))⟫_ℂ).re = _
      rw [UnitaryFlow.map_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    · norm_cast
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt

/-- **The resolvents converge**: the norms of `R_z x_i` tend to that of `R_z X Ω`, if
`x_i - X Ω_i → 0`. -/
theorem tendsto_norm_laplace {z : ℂ} (hz : 0 < z.re) {X : A} {x : I → E}
    (hx : Tendsto (fun i ↦ x i - π X (Ω i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖(N i).laplace z (x i)‖) l
      (𝓝 ‖(h.isStateFlow hδ hOC).unitaryFlow.laplace z (gnsVector ω X)‖) := by
  set V := (h.isStateFlow hδ hOC).unitaryFlow with hV
  have hVt : ∀ t, ⟪gnsVector ω X, V t (gnsVector ω X)⟫_ℂ = ω (star X * τ (-t) X) := fun t ↦ by
    rw [hV, IsStateFlow.unitaryFlow_gnsVector, inner_gnsVector]
    rfl
  -- the local vectors
  have h1 : Tendsto (fun i ↦ ⟪π X (Ω i), (N i).laplace z (π X (Ω i))⟫_ℂ) l
      (𝓝 ⟪gnsVector ω X, V.laplace z (gnsVector ω X)⟫_ℂ) := by
    simp only [UnitaryFlow.inner_laplace hz, hVt]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.exp (-z.re * t) * (‖π X‖ * ‖π X‖)) (.of_forall fun i ↦ ?_)
      (.of_forall fun i ↦ .of_forall fun t ↦ ?_) ?_ (.of_forall fun t ↦ ?_)
    · exact Continuous.aestronglyMeasurable (.mul (by fun_prop)
        (continuous_const.inner ((N i).continuous _)))
    · rw [norm_mul, Complex.norm_exp]
      have h2 : (-(z * t) : ℂ).re = -z.re * t := by simp
      rw [h2]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_nonneg _)
      rw [LinearIsometry.norm_map]
      have h3 := (π X).le_opNorm (Ω i)
      rw [h.norm_eq_one, mul_one] at h3
      gcongr
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0).mul_const _
    · exact (h.tendsto_inner t X X).const_mul _
  have h2 : Tendsto (fun i ↦ ‖(N i).laplace z (π X (Ω i))‖) l
      (𝓝 ‖V.laplace z (gnsVector ω X)‖) := by
    have h3 := ((Complex.continuous_re.tendsto _).comp h1).const_mul z.re⁻¹
    have h4 : ∀ (W : UnitaryFlow E) (y : E),
        z.re⁻¹ * (⟪y, W.laplace z y⟫_ℂ).re = ‖W.laplace z y‖ ^ 2 := fun W y ↦ by
      rw [← UnitaryFlow.re_mul_norm_laplace_sq hz, inv_mul_cancel_left₀ hz.ne']
    have h5 : z.re⁻¹ * (⟪gnsVector ω X, V.laplace z (gnsVector ω X)⟫_ℂ).re =
        ‖V.laplace z (gnsVector ω X)‖ ^ 2 := by
      rw [← UnitaryFlow.re_mul_norm_laplace_sq hz, inv_mul_cancel_left₀ hz.ne']
    simp only [Function.comp_def, h4, h5] at h3
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h3.sqrt
  -- the approximating vectors
  have h3 : Tendsto (fun i ↦ z.re⁻¹ * ‖x i - π X (Ω i)‖) l (𝓝 0) := by
    simpa using hx.norm.const_mul z.re⁻¹
  have h4 : Tendsto (fun i ↦ ‖(N i).laplace z (x i)‖ - ‖(N i).laplace z (π X (Ω i))‖) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_) h3
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← UnitaryFlow.laplace_sub hz, inv_mul_eq_div, le_div_iff₀ hz, mul_comm]
    exact UnitaryFlow.norm_laplace_le hz _
  simpa using h4.add h2

/-- **A gap in the spectrum passes to the limit.** Let `M` be a closed subspace of the Hilbert space
of the limit that is preserved by the dynamics and spanned by vectors `X Ω`, `X ∈ S`. Let there be
for `X ∈ S` vectors `x_i` with `x_i - X Ω_i → 0` in closed subspaces `F_i` that the dynamics of the
finite systems preserve and on which `‖(K_i - λ) w‖ ≥ s ‖w‖`, with `s > 0`. Then `λ` is not in the
spectrum of the generator on `M`. -/
theorem notMem_spectrumSet_restrict {M : Submodule ℂ ω.GNS} [CompleteSpace M]
    (hVM : (h.isStateFlow hδ hOC).unitaryFlow.Preserves M) {S : Set A}
    (hS : (M : Set ω.GNS) ⊆ closure (gnsVector ω '' S)) {lam s : ℝ} (hs : 0 < s)
    {F : I → Submodule ℂ E} (hF : ∀ᶠ i in l, (N i).Preserves (F i) ∧ IsClosed (F i : Set E) ∧
      ∀ u w, (u, w) ∈ (N i).generator.graph → u ∈ F i → s * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖)
    (hx : ∀ X ∈ S, ∃ x : I → E, Tendsto (fun i ↦ x i - π X (Ω i)) l (𝓝 0) ∧ ∀ᶠ i in l, x i ∈ F i) :
    (lam : ℂ) ∉ spectrumSet (UnitaryFlow.restrict hVM).generator := by
  set V := (h.isStateFlow hδ hOC).unitaryFlow with hV
  have hz : 0 < ((1 : ℝ) - Complex.I * lam : ℂ).re := by
    rw [UnitaryFlow.re_sub_I_mul]
    exact one_pos
  -- the bound of the resolvent in the limit
  have h1 : ∀ y ∈ M, (s ^ 2 + 1 ^ 2) * ‖V.laplace ((1 : ℝ) - Complex.I * lam) y‖ ^ 2 ≤
      ‖y‖ ^ 2 := by
    have hc : IsClosed {y : ω.GNS | (s ^ 2 + 1 ^ 2) *
        ‖V.laplace ((1 : ℝ) - Complex.I * lam) y‖ ^ 2 ≤ ‖y‖ ^ 2} :=
      isClosed_le (continuous_const.mul ((UnitaryFlow.continuous_laplace (V := V) hz).norm.pow 2))
        (continuous_norm.pow 2)
    refine fun y hy ↦ closure_minimal ?_ hc (hS hy)
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := hx X hX
    have h2 := h.tendsto_norm_laplace hδ hOC hz hx1
    have h3 : Tendsto (fun i ↦ ‖x i‖) l (𝓝 ‖gnsVector ω X‖) := by
      have h4 : Tendsto (fun i ↦ ‖x i‖ - ‖π X (Ω i)‖) l (𝓝 0) :=
        squeeze_zero_norm (fun i ↦ abs_norm_sub_norm_le _ _) (by simpa using hx1.norm)
      simpa using h4.add (h.tendsto_norm_apply X)
    refine le_of_tendsto_of_tendsto ((h2.pow 2).const_mul _) (h3.pow 2) ?_
    filter_upwards [hF, hx2] with i hi hi'
    exact hi.1.mul_norm_laplace_sq_le hi.2.1 hs.le one_pos hi.2.2 hi'
  -- the bound of the generator
  have key : ∀ x y, (x, y) ∈ (UnitaryFlow.restrict hVM).generator.graph →
      s * ‖x‖ ≤ ‖y - (lam : ℂ) • x‖ := fun x y hxy ↦ by
    have h2 := (UnitaryFlow.mem_generator_graph_restrict hVM).1 hxy
    have h3 := UnitaryFlow.laplace_apply_of_mem_graph hz h2
    have h4 := h1 (((1 : ℝ) - Complex.I * lam : ℂ) • (x : ω.GNS) + Complex.I • (y : ω.GNS))
      (M.add_mem (M.smul_mem _ x.property) (M.smul_mem _ y.property))
    rw [h3, UnitaryFlow.norm_smul_add_I_smul_sq h2] at h4
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    change (s * ‖(x : ω.GNS)‖) ^ 2 ≤ ‖(y : ω.GNS) - (lam : ℂ) • (x : ω.GNS)‖ ^ 2
    rw [mul_pow]
    linarith
  exact notMem_spectrumSet_of_le (UnitaryFlow.restrict hVM).isSelfAdjoint_generator hs key
    (by simpa only [Complex.conj_ofReal] using key)

/-- **A point of the spectrum in the limit.** Let `M` be a closed subspace of the Hilbert space of
the limit that is preserved by the dynamics, and let `X Ω ≠ 0` be in `M`. In the finite systems let
`X Ω_i = v_i + r_i` with `v_i` in a closed subspace `B_i` that the dynamics preserves and `r_i`
orthogonal to `B_i`, let `‖(K_i - λ) v_i‖ ≤ s ‖v_i‖` and `c ‖X Ω_i‖ ≤ ‖v_i‖`. Then for every
`s' > s / c` the spectrum of the generator on `M` has a point `e` with `|e - λ| ≤ s'`. -/
theorem exists_mem_spectrumSet_restrict {M : Submodule ℂ ω.GNS} [CompleteSpace M]
    (hVM : (h.isStateFlow hδ hOC).unitaryFlow.Preserves M) {X : A} (hX : gnsVector ω X ∈ M)
    (hX0 : gnsVector ω X ≠ 0) {lam s c s' : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hs' : s / c < s')
    (hb : ∀ᶠ i in l, ∃ (B : Submodule ℂ E) (v w : E), (N i).Preserves B ∧ IsClosed (B : Set E) ∧
      (v, w) ∈ (N i).generator.graph ∧ v ∈ B ∧ (∀ k ∈ B, ⟪k, π X (Ω i) - v⟫_ℂ = 0) ∧
      ‖w - (lam : ℂ) • v‖ ≤ s * ‖v‖ ∧ c * ‖π X (Ω i)‖ ≤ ‖v‖) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrumSet (UnitaryFlow.restrict hVM).generator ∧ |e - lam| ≤ s' := by
  set V := (h.isStateFlow hδ hOC).unitaryFlow with hV
  have hs0 : 0 < s' := (by positivity : 0 ≤ s / c).trans_lt hs'
  have h0 : s < c * s' := by rwa [div_lt_iff₀ hc, mul_comm] at hs'
  have h1 : 0 < (c * s') ^ 2 - s ^ 2 := by
    rw [sub_pos]
    gcongr
  set η := √((c * s') ^ 2 - s ^ 2) with hη
  have hη0 : 0 < η := Real.sqrt_pos.2 h1
  have hη2 : s ^ 2 + η ^ 2 = (c * s') ^ 2 := by rw [hη, Real.sq_sqrt h1.le]; ring
  have hz : 0 < (η - Complex.I * lam : ℂ).re := by rwa [UnitaryFlow.re_sub_I_mul]
  -- the resolvent in the limit
  set u := V.laplace (η - Complex.I * lam) (gnsVector ω X) with hu
  have h2 : ‖gnsVector ω X‖ ^ 2 ≤ s' ^ 2 * ‖u‖ ^ 2 := by
    have h3 := h.tendsto_norm_laplace hδ hOC hz (X := X) (x := fun i ↦ π X (Ω i))
      (by simp only [sub_self]; exact tendsto_const_nhds)
    refine le_of_tendsto_of_tendsto ((h.tendsto_norm_apply X).pow 2) ((h3.pow 2).const_mul _) ?_
    filter_upwards [hb] with i ⟨B, v, w, hB, hBc, hvw, hv, hr, hvs, hcv⟩
    have h4 := hB.norm_sq_le_mul_norm_laplace_sq hBc hη0 hvw hv hvs hr
    rw [add_sub_cancel, hη2, mul_pow, mul_assoc] at h4
    have h5 : (c * ‖π X (Ω i)‖) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
    rw [mul_pow] at h5
    exact le_of_mul_le_mul_left (h5.trans h4) (by positivity : 0 < c ^ 2)
  have hu0 : u ≠ 0 := fun h3 ↦ by
    rw [h3, norm_zero] at h2
    have h4 := norm_pos_iff.2 hX0
    nlinarith
  obtain ⟨w, hw, hw', hn⟩ := UnitaryFlow.exists_mem_graph_laplace (V := V) hη0 lam (gnsVector ω X)
  have huM : u ∈ M := hVM.laplace_mem
    (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed hz hX
  have hwM : w ∈ M := by
    rw [hw']
    exact M.smul_mem _ (M.sub_mem (M.smul_mem _ huM) hX)
  refine (UnitaryFlow.restrict hVM).exists_mem_spectrumSet_abs_sub_le
    (x := ⟨u, huM⟩) (y := ⟨w, hwM⟩) ((UnitaryFlow.mem_generator_graph_restrict hVM).2 hw)
    (fun h3 ↦ hu0 (congrArg Subtype.val h3)) ?_
  change ‖w - (lam : ℂ) • u‖ ≤ s' * ‖u‖
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow]
  linarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖u‖)]

end IsVacuumLimit

end ManyBody

end
