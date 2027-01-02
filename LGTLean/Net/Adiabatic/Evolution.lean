/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adiabatic.SpectralProjection
import LGTLean.Net.Leakage.DysonSum
import LGTLean.Net.Leakage.StrongLimit
import LGTLean.Net.SchriefferWolff.UnboundedOperator
import LGTLean.Net.StoneTheorem
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The adiabatic theorem with explicit constants

Let `T` be a self-adjoint operator, in general unbounded, and

  `H(t) = a(t) (T + B(t))`, `0 ≤ t ≤ τ`,

with `a(t) > 0` differentiable and bounded self-adjoint `B(t)`, twice differentiable in norm. All
`H(t)` have the domain of `T`. Let `P(t)` be the spectral projection of `T + B(t)` for an interval
`[c - r, c + r]` that has distance at least `Δ(t)` from the rest of the spectrum, with `c`, `r`, `Δ`
continuous. If `ψ` solves `i ψ' = H(t) ψ`, then for `0 ≤ t ≤ τ`

  `‖(1 - P(t)) ψ(t)‖ ≤ ‖(1 - P(0)) ψ(0)‖ + (b(0) + b(t) + ∫₀ᵗ κ) ‖ψ(0)‖`, `b = ‖B'‖ / (a Δ²)`,
  `κ ≥ (‖B''‖ / Δ² + 7 ‖B'‖² / Δ³) / a + |a'| ‖B'‖ / (a² Δ²)`

(`ManyBody.IsGappedPath.norm_sub_projection_le`). For `a = 1` and `B(t) = B₁(t / τ)` the bound is
`1 / τ` times a constant. The interval may contain spectrum of any kind and multiplicity.

This is a bound for the state. In a lattice system `‖B'‖` and `‖B''‖` are in general proportional to
the volume, hence the bound grows with the volume, and it does not say that local expectation values
follow the ground state uniformly in the volume.

*The equation.* Let `V(t) = e^{-itT}` and `θ' = a`. The curve `V(-θ(t)) ψ(t)` of the interaction
picture is differentiable for every initial vector, whether it lies in the domain of `T` or not,
and `ψ` is a solution if its derivative is `-i V(-θ) a B ψ` (`ManyBody.IsInteractionSolution`).
Solutions exist for every initial vector (`ManyBody.exists_isInteractionSolution`).

*The proof* integrates by parts with the element `Z` of `ManyBody.IsGappedPath.exists_corrector`:
the norm of `w = (1 - P) ψ - (i / a) Z ψ` satisfies `d‖w‖ / dt ≤ κ ‖ψ‖`. No adiabatic propagator
is needed.

This file mentions no gauge theory and belongs in QICLean.

Source: Jansen, Ruskai and Seiler, arXiv:quant-ph/0603175v3, `theorem-gap1`, for `a = 1` and
bounded `H`, `H'`, `H''`, with a band of `m` eigenvalues: there the terms of the bound carry the
factors `m` and `7 m √m`, and `P(t)` is also compared with the evolved projection. The bound here
has no factor `m`, and `T` may be unbounded; the proof is not that of the source.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Spectral projections of a path of operators with a gap -/

section Separation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E}

omit [CompleteSpace E] in
/-- The commutator with `B + T` is the commutator with `T` plus `[B, ·]`. -/
theorem mem_graph_operatorDerivation_vadd (hd : Dense (T.domain : Set E)) {B X Y : E →L[ℂ] E} :
    (X, Y) ∈ (operatorDerivation ((B : E →ₗ[ℂ] E) +ᵥ T)).graph ↔
      (X, Y - ⁅B, X⁆) ∈ (operatorDerivation T).graph := by
  have hd' : Dense (((B : E →ₗ[ℂ] E) +ᵥ T).domain : Set E) := hd
  rw [mem_graph_operatorDerivation hd, mem_graph_operatorDerivation hd']
  have e : ∀ x y, X y + (Y - ⁅B, X⁆) x = X (y + B x) + Y x - B (X x) := fun x y ↦ by
    rw [Ring.lie_def, sub_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_add]
    abel
  constructor
  · intro h x y hxy
    have h1 := h x (y + B x) (by
      rwa [LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe, add_sub_cancel_right])
    rw [e]
    exact LinearPMap.mem_graph_vadd_iff.mp h1
  · intro h x y hxy
    rw [LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe]
    have h1 := h _ _ (LinearPMap.mem_graph_vadd_iff.mp hxy)
    rwa [e, ContinuousLinearMap.coe_coe, sub_add_cancel] at h1

variable {B₁ B₂ p₁ p₂ : E →L[ℂ] E} {c₁ c₂ r₁ r₂ Δ₁ Δ₂ : ℝ}

/-- **Neighbouring spectral projections**: the part of the range of `p₂` in the kernel of `p₁`. -/
theorem IsSpectralSeparation.norm_one_sub_mul_le (hT : IsSelfAdjoint T) (hB₂ : IsSelfAdjoint B₂)
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (h₁ : IsSpectralSeparation ((B₁ : E →ₗ[ℂ] E) +ᵥ T) p₁ c₁ r₁ Δ₁)
    (h₂ : IsSpectralSeparation ((B₂ : E →ₗ[ℂ] E) +ᵥ T) p₂ c₂ r₂ Δ₂) (hr₂ : 0 ≤ r₂)
    (hR : 0 < r₁ + Δ₁) :
    ‖(1 - p₁) * p₂‖ ≤ (r₂ + ‖B₁ - B₂‖ + |c₁ - c₂|) / (r₁ + Δ₁) := by
  obtain ⟨a, ha, haT⟩ := h₂.exists_inner (hT.vadd hB₂) hp₂ hr₂
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hpp : ∀ x, p₁ (p₁ x) = p₁ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp₁.isIdempotentElem
  set y := p₂ x
  have hy : ‖y‖ ≤ ‖x‖ := (p₂.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp₂.norm_le)
  -- the vector `y` in the domain of `B₁ + T`
  set z := a x + (c₂ : ℂ) • y + (B₁ - B₂) y with hz
  have h1 : (y, z) ∈ ((B₁ : E →ₗ[ℂ] E) +ᵥ T).graph := by
    rw [LinearPMap.mem_graph_vadd_iff]
    convert LinearPMap.mem_graph_vadd_iff.mp (haT x) using 2
    simp only [hz, sub_apply, ContinuousLinearMap.coe_coe]
    abel
  have h2 := (((B₁ : E →ₗ[ℂ] E) +ᵥ T).graph).sub_mem h1 (h₁.map_mem h1)
  rw [Prod.mk_sub_mk] at h2
  have h3 := h₁.le_norm_sub h2 (by rw [map_sub, hpp, sub_self])
  have h4 : z - p₁ z - (c₁ : ℂ) • (y - p₁ y) = (1 - p₁) (z - (c₁ : ℂ) • y) := by
    simp only [sub_apply, one_apply_eq_self, map_sub, map_smul, smul_sub]
  have h5 : ‖z - (c₁ : ℂ) • y‖ ≤ (r₂ + ‖B₁ - B₂‖ + |c₁ - c₂|) * ‖x‖ := by
    have h6 : z - (c₁ : ℂ) • y = a x + (B₁ - B₂) y - ((c₁ - c₂ : ℝ) : ℂ) • y := by
      rw [hz, Complex.ofReal_sub, sub_smul]
      abel
    have h7 : ‖((c₁ - c₂ : ℝ) : ℂ) • y‖ ≤ |c₁ - c₂| * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    have h8 : ‖(B₁ - B₂) y‖ ≤ ‖B₁ - B₂‖ * ‖x‖ := ((B₁ - B₂).le_opNorm y).trans (by gcongr)
    have h9 : ‖a x‖ ≤ r₂ * ‖x‖ := a.le_of_opNorm_le ha x
    rw [h6]
    refine (_root_.norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add h9 h8)) h7).trans_eq (by ring))
  have h6 : ‖(1 - p₁) (z - (c₁ : ℂ) • y)‖ ≤ ‖z - (c₁ : ℂ) • y‖ := ((1 - p₁).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp₁.one_sub.norm_le)
  rw [h4] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm]
  exact h3.trans (h6.trans h5)

/-- **The path of the commutators with `T + B(s)`**, for spectral projections of `T + B(s)` with a
gap whose data depend continuously on `s`. -/
theorem exists_isGappedPath (hT : IsSelfAdjoint T) {B P : ℝ → E →L[ℂ] E} {c r Δ : ℝ → ℝ} {S : Set ℝ}
    (hB : ∀ s ∈ S, IsSelfAdjoint (B s)) (hP : ∀ s ∈ S, IsStarProjection (P s))
    (h : ∀ s ∈ S, IsSpectralSeparation ((B s : E →ₗ[ℂ] E) +ᵥ T) (P s) (c s) (r s) (Δ s))
    (hr : ∀ s ∈ S, 0 ≤ r s) (hΔ : ∀ s ∈ S, 0 < Δ s) (hBc : ContinuousOn B S)
    (hc : ContinuousOn c S) (hrc : ContinuousOn r S) (hΔc : ContinuousOn Δ S) :
    ∃ L, IsGappedPath (operatorDerivation T)
      (fun s ↦ operatorDerivation ((B s : E →ₗ[ℂ] E) +ᵥ T)) B P L Δ S := by
  have h1 : ∀ s, ∃ L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E), s ∈ S →
      IsDerivationInverse (P s) (operatorDerivation ((B s : E →ₗ[ℂ] E) +ᵥ T)) (Δ s)⁻¹ L :=
    fun s ↦ by
      by_cases hs : s ∈ S
      · obtain ⟨L, hL⟩ := (h s hs).exists_derivationInverse (hT.vadd (hB s hs)) (hP s hs)
          (hr s hs) (hΔ s hs)
        exact ⟨L, fun _ ↦ hL⟩
      · exact ⟨0, fun h ↦ absurd h hs⟩
  choose L hL using h1
  refine ⟨L, fun _ ↦ mem_graph_operatorDerivation_vadd hT.dense_domain, fun {s} hs ↦ ?_,
    fun {s} hs ↦ hP s hs, fun {s} hs ↦ ?_, fun {s} hs ↦ hΔ s hs, fun {s} hs ↦ hL s hs,
    fun {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · have h2 := hT.vadd (hB s hs)
    exact isClosedDerivation_operatorDerivation h2.dense_domain h2.isClosed
  · rw [mem_graph_operatorDerivation (hT.vadd (hB s hs)).dense_domain]
    intro x y hxy
    simpa using (h s hs).map_mem hxy
  · exact ⟨Δ t / 2, half_pos (hΔ t ht),
      ((hΔc t ht).eventually_const_lt (half_lt_self (hΔ t ht))).mono fun _ ↦ le_of_lt⟩
  · have hR : 0 < r t + Δ t := add_pos_of_nonneg_of_pos (hr t ht) (hΔ t ht)
    obtain ⟨ρ, hρ0, hρ1⟩ := exists_between
      ((div_lt_one hR).mpr (lt_add_of_pos_right (r t) (hΔ t ht)))
    have hBz : Tendsto (fun s ↦ ‖B t - B s‖) (𝓝[S] t) (𝓝 0) := by
      simpa using (Tendsto.const_sub (B t) (hBc t ht)).norm
    have hBz' : Tendsto (fun s ↦ ‖B s - B t‖) (𝓝[S] t) (𝓝 0) := by
      simpa using (Tendsto.sub_const (hBc t ht) (B t)).norm
    have hcz : Tendsto (fun s ↦ |c t - c s|) (𝓝[S] t) (𝓝 0) := by
      simpa using (Tendsto.const_sub (c t) (hc t ht)).abs
    have hcz' : Tendsto (fun s ↦ |c s - c t|) (𝓝[S] t) (𝓝 0) := by
      simpa using (Tendsto.sub_const (hc t ht) (c t)).abs
    have h2 : Tendsto (fun s ↦ (r s + ‖B t - B s‖ + |c t - c s|) / (r t + Δ t)) (𝓝[S] t)
        (𝓝 (r t / (r t + Δ t))) := by
      simpa using (((hrc t ht).tendsto.add hBz).add hcz).div_const (r t + Δ t)
    have h3 : Tendsto (fun s ↦ (r t + ‖B s - B t‖ + |c s - c t|) / (r s + Δ s)) (𝓝[S] t)
        (𝓝 (r t / (r t + Δ t))) := by
      simpa [Pi.div_def] using ((hBz'.const_add (r t)).add hcz').div
        ((hrc t ht).tendsto.add (hΔc t ht).tendsto) hR.ne'
    refine ⟨ρ, hρ1, ?_⟩
    filter_upwards [h2.eventually_lt_const hρ0, h3.eventually_lt_const hρ0,
      self_mem_nhdsWithin] with s h4 h5 hs
    exact ⟨((h t ht).norm_one_sub_mul_le hT (hB s hs) (hP t ht) (hP s hs) (h s hs) (hr s hs)
        hR).trans h4.le,
      ((h s hs).norm_one_sub_mul_le hT (hB t ht) (hP s hs) (hP t ht) (h t ht) (hr t ht)
        (add_pos_of_nonneg_of_pos (hr s hs) (hΔ s hs))).trans h5.le⟩

end Separation

/-! ### Solutions in the interaction picture -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}
  {θ : ℝ → ℝ} {C : ℝ → E →L[ℂ] E} {S : Set ℝ} {ψ : ℝ → E}

variable (V θ C S ψ) in
/-- **Solutions of `i ψ' = (θ'(t) T + C(t)) ψ`** on a set `S` of times, for `V(t) = e^{-itT}` and
bounded `C(t)`, in the interaction picture: the curve `V(-θ(t)) ψ(t)` has the derivative
`-i V(-θ(t)) C(t) ψ(t)`. The vectors `ψ(t)` need not lie in the domain of `T`. -/
def IsInteractionSolution : Prop :=
  ∀ t ∈ S, HasDerivWithinAt (fun s ↦ V (-θ s) (ψ s)) (-Complex.I • V (-θ t) (C t (ψ t))) S t

theorem IsInteractionSolution.mono {S' : Set ℝ} (h : IsInteractionSolution V θ C S ψ)
    (hS : S' ⊆ S) : IsInteractionSolution V θ C S' ψ := fun t ht ↦ (h t (hS ht)).mono hS

theorem re_inner_neg_I_smul {A : E →L[ℂ] E} (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (x : E) :
    (⟪x, -Complex.I • A x⟫_ℂ).re = 0 := by
  have h1 : (⟪x, A x⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, inner_conj_symm]
    exact hA x x
  rw [inner_smul_right, Complex.mul_re, h1]
  simp

theorem hasDerivWithinAt_norm_sq {u : ℝ → E} {u' : E} {t : ℝ} (h : HasDerivWithinAt u u' S t) :
    HasDerivWithinAt (fun s ↦ ‖u s‖ ^ 2) (2 * (⟪u t, u'⟫_ℂ).re) S t :=
  letI := InnerProductSpace.complexToReal (G := E)
  HasDerivWithinAt.norm_sq h

/-- **A solution keeps its norm.** -/
theorem IsInteractionSolution.norm_eq {τ : ℝ} (h : IsInteractionSolution V θ C (Icc 0 τ) ψ)
    (hC : ∀ t ∈ Icc 0 τ, ((C t : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric) {t : ℝ}
    (ht : t ∈ Icc 0 τ) : ‖ψ t‖ = ‖ψ 0‖ := by
  have h1 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ ‖V (-θ s) (ψ s)‖ ^ 2) 0 (Icc 0 τ) s :=
    fun s hs ↦ by
      refine (hasDerivWithinAt_norm_sq (h s hs)).congr_deriv ?_
      rw [← map_smul, (V _).inner_map_map, re_inner_neg_I_smul (hC s hs), mul_zero]
  have h2 := constant_of_has_deriv_right_zero (fun s hs ↦ (h1 s hs).continuousWithinAt)
    (fun s hs ↦ (h1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) t ht
  simp only [(V _).norm_map] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Existence of the solution** for every initial vector, for continuous `θ` and `C`: the Dyson
series in the interaction picture. -/
theorem exists_isInteractionSolution [CompleteSpace E] (V : UnitaryFlow E) {θ : ℝ → ℝ}
    {C : ℝ → E →L[ℂ] E} {τ : ℝ} (hτ : 0 ≤ τ) (hθ : ContinuousOn θ (Icc 0 τ))
    (hC : ContinuousOn C (Icc 0 τ)) (hCs : ∀ t ∈ Icc 0 τ, IsSelfAdjoint (C t)) (x : E) :
    ∃ ψ, ψ 0 = x ∧ IsInteractionSolution V θ C (Icc 0 τ) ψ := by
  -- constant continuation of the data
  set θ' : ℝ → ℝ := fun t ↦ θ (projIcc 0 τ hτ t) with hθ'
  set C' : ℝ → E →L[ℂ] E := fun t ↦ C (projIcc 0 τ hτ t) with hC'
  have hθc : Continuous θ' := (continuousOn_iff_continuous_domRestrict.mp hθ).comp
    continuous_projIcc
  have hCc : Continuous C' := (continuousOn_iff_continuous_domRestrict.mp hC).comp
    continuous_projIcc
  obtain ⟨β, hβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have hβ' : ∀ t, ‖C' t‖ ≤ β := fun t ↦ hβ _ (projIcc 0 τ hτ t).property
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ' 0)
  have hC's : ∀ t y z, ⟪C' t y, z⟫_ℂ = ⟪y, C' t z⟫_ℂ := fun t ↦
    (hCs _ (projIcc 0 τ hτ t).property).isSymmetric
  -- the generator in the interaction picture
  let G : ℝ → E →ₗ[ℂ] E := fun s ↦ (-Complex.I) • (V (-θ' s)).toLinearMap ∘ₗ
    (C' s : E →ₗ[ℂ] E) ∘ₗ (V (θ' s)).toLinearMap
  have hG : ∀ s z, G s z = -Complex.I • V (-θ' s) (C' s (V (θ' s) z)) := fun _ _ ↦ rfl
  let F : ℕ → Submodule ℂ E := fun _ ↦ ⊤
  have hGc : ∀ {z : ℝ → E}, Continuous z → Continuous fun s ↦ G s (z s) := fun {z} hz ↦
    (V.continuous_comp hθc.neg (hCc.clm_apply (V.continuous_comp hθc hz))).const_smul _
  have hGn : ∀ s z, ‖G s z‖ ≤ β * ‖z‖ := fun s z ↦ by
    rw [hG, norm_smul, norm_neg, Complex.norm_I, one_mul, (V _).norm_map]
    exact ((C' s).le_of_opNorm_le (hβ' s) _).trans_eq (by rw [(V _).norm_map])
  have hstep : Leakage.IsStep F (fun _ ↦ β) G :=
    ⟨fun _ _ _ _ ↦ trivial, fun s _ z _ ↦ hGn s z, fun _ z _ ↦ hGc continuous_const⟩
  have hskew : Leakage.IsFormalAdjoint F G fun s z ↦ -G s z := fun s _ _ y z _ _ ↦ by
    change ⟪-G s y, z⟫_ℂ = ⟪y, G s z⟫_ℂ
    rw [hG, hG, inner_neg_left, inner_smul_left, inner_smul_right, V.inner_apply_left, neg_neg,
      hC's, ← V.inner_apply_left, map_neg, Complex.conj_I]
    ring
  have hsum : ∀ t, Summable (Leakage.stepBound (fun _ : ℕ ↦ β) t) := fun t ↦
    Leakage.summable_stepBound (c := fun _ ↦ β) (fun _ ↦ hβ0)
      (tendsto_const_div_atTop_nhds_zero_nat β |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n ↦ by simp) 0 t
  set x₀ := V (-θ' 0) x
  set χ := Leakage.dysonSum G x₀
  have hχc : Continuous χ := hstep.continuous_dysonSum (fun _ ↦ hβ0) trivial hsum
  have hsol := hstep.isWeakSolution_dysonSum (x := x₀) (fun _ ↦ hβ0) trivial hsum hskew
    fun _ z _ ↦ (hGc continuous_const).neg
  have hgc : Continuous fun s ↦ G s (χ s) := hGc hχc
  have hint : ∀ t, χ t = x₀ + ∫ s in (0 : ℝ)..t, G s (χ s) := fun t ↦ by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [hsol.inner_eq 0 y trivial t, inner_add_right]
    have h1 := (innerSL ℂ y).intervalIntegral_comp_comm (hgc.intervalIntegrable (μ := volume) 0 t)
    simp only [innerSL_apply_apply] at h1
    rw [← h1]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ hskew s 0 0 _ _ trivial trivial
  have hd : ∀ t, HasDerivAt χ (G t (χ t)) t := fun t ↦ by
    have h1 := ((hgc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add x₀
    rwa [← funext hint] at h1
  have h0 : ∀ t ∈ Icc 0 τ, θ' t = θ t ∧ C' t = C t := fun t ht ↦ by
    simp only [hθ', hC', projIcc_of_mem hτ ht, and_self]
  refine ⟨fun t ↦ V (θ' t) (χ t), ?_, fun t ht ↦ ?_⟩
  · change V (θ' 0) (χ 0) = x
    rw [hint 0, intervalIntegral.integral_same, add_zero, V.apply_neg_apply]
  · refine ((hd t).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) ht).congr_deriv ?_
    · change V (-θ s) (V (θ' s) (χ s)) = χ s
      rw [← (h0 s hs).1, V.neg_apply_apply]
    · change _ = -Complex.I • V (-θ t) (C t (V (θ' t) (χ t)))
      rw [hG, (h0 t ht).1, (h0 t ht).2]

/-! ### The Leibniz rule -/

/-- A unitary group at differentiable times, applied to a curve through zero. -/
private theorem hasDerivWithinAt_flow_apply (V : UnitaryFlow E) {ϑ : ℝ → ℝ} {f : ℝ → E} {f' : E}
    {t : ℝ} (hϑ : ContinuousWithinAt ϑ S t) (hf : HasDerivWithinAt f f' S t) (h0 : f t = 0) :
    HasDerivWithinAt (fun s ↦ V (ϑ s) (f s)) (V (ϑ t) f') S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  have h1 := UnitaryFlow.tendsto_isometry_apply (l := 𝓝[S \ {t}] t) (A := V (ϑ t))
    (An := fun s ↦ V (ϑ s)) (fun x ↦ ((V.continuous x).tendsto _).comp
      (hϑ.mono_left (nhdsWithin_mono _ sdiff_subset))) hf
  refine h1.congr fun s ↦ ?_
  simp only [slope_def_module, h0, map_zero, sub_zero]
  exact (V (ϑ s)).toLinearMap.map_smul_of_tower _ _

/-- **The derivative of `V(-u) X V(u) y`** is `i V(-u) [T, X] V(u) y` for every vector `y`, if the
commutator is bounded. -/
theorem hasDerivAt_conj [CompleteSpace E] {X K : E →L[ℂ] E}
    (hK : (X, K) ∈ (operatorDerivation V.generator).graph) (y : E) (u : ℝ) :
    HasDerivAt (fun u ↦ V (-u) (X (V u y))) (Complex.I • V (-u) (K (V u y))) u := by
  have hK' := (mem_graph_operatorDerivation V.dense_domain_generator).mp hK
  have hne : (𝓝[(V.generator.domain : Set E)] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (V.dense_domain_generator y)
  refine hasDerivAt_of_tendstoUniformly (l := 𝓝[(V.generator.domain : Set E)] y)
    (f := fun y u ↦ V (-u) (X (V u y))) (f' := fun y u ↦ Complex.I • V (-u) (K (V u y)))
    (g' := fun u ↦ Complex.I • V (-u) (K (V u y))) ?_ ?_ (fun u ↦ ?_) u
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 : Tendsto (fun z ↦ ‖K‖ * ‖y - z‖) (𝓝[(V.generator.domain : Set E)] y) (𝓝 0) := by
      have h2 : Continuous fun z ↦ ‖K‖ * ‖y - z‖ := by fun_prop
      simpa using (h2.tendsto y).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_lt_const hε] with z hz u
    rw [dist_eq_norm, ← smul_sub, ← map_sub, ← map_sub, ← map_sub, norm_smul, Complex.norm_I,
      one_mul, (V _).norm_map]
    exact ((K.le_opNorm _).trans_eq (by rw [(V _).norm_map])).trans_lt hz
  · filter_upwards [self_mem_nhdsWithin] with z hz s
    obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.mp hz
    have h1 := UnitaryFlow.apply_mem_generatorGraph (V.mem_graph_generator.mp hw) s
    simp only [map_smul] at h1
    have h2 := V.mem_graph_generator.mp (hK' _ _ (V.mem_graph_generator.mpr h1))
    have h3 := (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (UnitaryFlow.hasDerivAt_of_mem (V.mem_graph_generator.mp hw) s)
    have h4 := UnitaryFlow.hasDerivAt_apply_comp h3 h2 (-1)
    simp only [neg_one_mul, Function.comp_def] at h4
    refine h4.congr_deriv ?_
    rw [← map_smul]
    congr 1
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, map_neg, smul_add, neg_smul,
      one_smul, neg_neg]
    abel
  · have h2 : Continuous fun z ↦ V (-u) (X (V u z)) := by fun_prop
    exact (h2.tendsto y).mono_left nhdsWithin_le_nhds

/-- **The Leibniz rule in the interaction picture**: if `[T, X(t)] = K` is bounded, then
`V(-θ) X ψ` has the derivative `V(-θ) (X' ψ + i θ' K ψ - i X C ψ)`. -/
theorem IsInteractionSolution.hasDerivWithinAt_apply [CompleteSpace E]
    (h : IsInteractionSolution V θ C S ψ) {t : ℝ} (ht : t ∈ S) {a : ℝ}
    (hθ : HasDerivWithinAt θ a S t) {X : ℝ → E →L[ℂ] E} {X' K : E →L[ℂ] E}
    (hX : HasDerivWithinAt X X' S t)
    (hK : (X t, K) ∈ (operatorDerivation V.generator).graph) :
    HasDerivWithinAt (fun s ↦ V (-θ s) (X s (ψ s))) (V (-θ t) (X' (ψ t) +
      (Complex.I * a) • K (ψ t) - Complex.I • X t (C t (ψ t)))) S t := by
  set u : ℝ → E := fun s ↦ V (-θ s) (ψ s) with hu
  have hψu : ∀ s, ψ s = V (θ s) (u s) := fun s ↦ (V.apply_neg_apply _ _).symm
  have hθc := hθ.continuousWithinAt
  have hψc : Tendsto ψ (𝓝[S] t) (𝓝 (ψ t)) := by
    rw [hψu t]
    refine (UnitaryFlow.tendsto_isometry_apply (A := V (θ t)) (An := fun s ↦ V (θ s))
      (fun x ↦ ((V.continuous x).tendsto _).comp hθc) (h t ht).continuousWithinAt).congr
        fun s ↦ (hψu s).symm
  -- the difference of `X`
  have h1 : HasDerivWithinAt (fun s ↦ (X s - X t) (ψ s)) (X' (ψ t)) S t := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hX ⊢
    have h2 := ((isBoundedBilinearMap_apply (𝕜 := ℂ)).continuous.tendsto (X', ψ t)).comp
      (hX.prodMk_nhds (hψc.mono_left (nhdsWithin_mono _ sdiff_subset)))
    refine h2.congr fun s ↦ ?_
    simp [slope_def_module]
  have h2 := hasDerivWithinAt_flow_apply V hθc.neg h1 (by rw [sub_self, zero_apply])
  -- the difference of the solution
  have h3 := ((X t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_flow_apply V hθc ((h t ht).sub_const (u t)) (sub_self _))
  have h4 := hasDerivWithinAt_flow_apply V hθc.neg h3 (by simp [hu])
  -- the free evolution
  have h5 := HasDerivAt.scomp_hasDerivWithinAt t (hasDerivAt_conj hK (u t) (θ t)) hθ
  refine (((h2.add h4).add h5).congr_of_mem (fun s _ ↦ ?_) ht).congr_deriv ?_
  · simp only [Pi.add_apply, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      sub_apply, map_sub]
    rw [← hψu s]
    change _ = _ - _ + (_ - V (-θ s) (X t (V (θ s) (u t)))) + V (-θ s) (X t (V (θ s) (u t)))
    abel
  · simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, V.apply_neg_apply, map_add,
      map_sub, Pi.neg_apply]
    rw [← hψu t, ← Complex.coe_smul, smul_smul, neg_smul, mul_comm (a : ℂ)]
    abel

/-! ### The adiabatic theorem -/

/-- A curve with `Re ⟨w, w'⟩ ≤ κ ‖w‖` grows at most by the integral of `κ`. -/
theorem norm_le_add_integral {w w' : ℝ → E} {κ : ℝ → ℝ} {τ : ℝ} (hκ : Continuous κ)
    (hκ0 : ∀ t ∈ Icc 0 τ, 0 ≤ κ t) (hw : ∀ t ∈ Icc 0 τ, HasDerivWithinAt w (w' t) (Icc 0 τ) t)
    (h : ∀ t ∈ Icc 0 τ, (⟪w t, w' t⟫_ℂ).re ≤ κ t * ‖w t‖) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖w t‖ ≤ ‖w 0‖ + ∫ s in (0 : ℝ)..t, κ s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a smooth substitute for the norm
  set f : ℝ → ℝ := fun s ↦ √(‖w s‖ ^ 2 + ε ^ 2) with hf
  have hpos : ∀ s, 0 < ‖w s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
  have hwf : ∀ s, ‖w s‖ ≤ f s := fun s ↦ Real.le_sqrt_of_sq_le (by
    linarith [sq_nonneg ε])
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt f ((⟪w s, w' s⟫_ℂ).re / f s) (Icc 0 τ) s :=
    fun s hs ↦ by
      refine (((hasDerivWithinAt_norm_sq (hw s hs)).add_const _).sqrt (hpos s).ne').congr_deriv ?_
      rw [mul_div_mul_left _ _ two_ne_zero]
  have hI : ∀ s, HasDerivAt (fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, κ s) (κ s) s := fun s ↦
    ((hκ.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  have h1 := image_le_of_deriv_right_le_deriv_boundary (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (B := fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, κ s) (by simp)
    (fun s _ ↦ (hI s).continuousAt.continuousWithinAt) (fun s _ ↦ (hI s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (hpos s))]
      exact (h s hs').trans (mul_le_mul_of_nonneg_left (hwf s) (hκ0 s hs'))) ht
  have h2 : f 0 ≤ ‖w 0‖ + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [norm_nonneg (w 0)]⟩
  linarith [hwf t]

variable [CompleteSpace E] {B P : ℝ → E →L[ℂ] E} {L : ℝ → (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)}
  {Δ : ℝ → ℝ} {τ : ℝ}

/-- **The adiabatic theorem.** See the header of the file for the constants. The projections `P(t)`
belong to `T + B(t)`, where `T` is the generator of `V`, and the Hamiltonian is
`a(t) (T + B(t))` with `a = θ'`. The bound is one for the norm of the state and grows with the
volume in a lattice system. -/
theorem IsGappedPath.norm_sub_projection_le
    (h : IsGappedPath (operatorDerivation V.generator)
      (fun s ↦ operatorDerivation ((B s : E →ₗ[ℂ] E) +ᵥ V.generator)) B P L Δ (Icc 0 τ))
    (hBs : ∀ t ∈ Icc 0 τ, IsSelfAdjoint (B t)) {B' B'' : ℝ → E →L[ℂ] E}
    (hB : ∀ t ∈ Icc 0 τ, HasDerivWithinAt B (B' t) (Icc 0 τ) t)
    (hB' : ∀ t ∈ Icc 0 τ, HasDerivWithinAt B' (B'' t) (Icc 0 τ) t) {θ a a' : ℝ → ℝ}
    (hθ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt θ (a t) (Icc 0 τ) t)
    (ha : ∀ t ∈ Icc 0 τ, HasDerivWithinAt a (a' t) (Icc 0 τ) t) (ha0 : ∀ t ∈ Icc 0 τ, 0 < a t)
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκb : ∀ t ∈ Icc 0 τ, (‖B'' t‖ / Δ t ^ 2 + 7 * ‖B' t‖ ^ 2 / Δ t ^ 3) / a t +
      |a' t| * ‖B' t‖ / (a t ^ 2 * Δ t ^ 2) ≤ κ t)
    {ψ : ℝ → E} (hψ : IsInteractionSolution V θ (fun t ↦ (a t : ℂ) • B t) (Icc 0 τ) ψ) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    ‖ψ t - P t (ψ t)‖ ≤ ‖ψ 0 - P 0 (ψ 0)‖ + (‖B' 0‖ / (a 0 * Δ 0 ^ 2) +
      ‖B' t‖ / (a t * Δ t ^ 2) + ∫ s in (0 : ℝ)..t, κ s) * ‖ψ 0‖ := by
  obtain ⟨P', Z, Z', hZ⟩ := h.exists_corrector hB hB'
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hδ := isClosedDerivation_operatorDerivation V.dense_domain_generator V.isClosed_generator
  have hBsym : ∀ t ∈ Icc 0 τ, (B t : E →ₗ[ℂ] E).IsSymmetric := fun t ht ↦ (hBs t ht).isSymmetric
  have hnorm : ∀ t ∈ Icc 0 τ, ‖ψ t‖ = ‖ψ 0‖ := fun t ht ↦ hψ.norm_eq (fun s hs x y ↦ by
    have h1 : ⟪B s x, y⟫_ℂ = ⟪x, B s y⟫_ℂ := hBsym s hs x y
    change ⟪(a s : ℂ) • B s x, y⟫_ℂ = ⟪x, (a s : ℂ) • B s y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal]) ht
  set b : ℝ → ℂ := fun s ↦ Complex.I * ((a s)⁻¹ : ℝ) with hb
  set X : ℝ → E →L[ℂ] E := fun s ↦ 1 - P s - b s • Z s with hX
  have hbn : ∀ t ∈ Icc 0 τ, ‖b t‖ = (a t)⁻¹ := fun t ht ↦ by
    rw [hb, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
      (inv_pos.mpr (ha0 t ht)).le]
  have hbd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt b (Complex.I * (-a' t / a t ^ 2 : ℝ)) (Icc 0 τ) t :=
    fun t ht ↦ (((ha t ht).fun_inv (ha0 t ht).ne').ofReal_comp).const_mul Complex.I
  -- the term that remains after the integration by parts
  set R : ℝ → E := fun t ↦ b t • Z' t (ψ t) + (Complex.I * (-a' t / a t ^ 2 : ℝ)) • Z t (ψ t)
  have hder : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ V (-θ s) (X s (ψ s)))
      (V (-θ t) (-Complex.I • ((a t : ℂ) • B t) (X t (ψ t)) - P t (P' t (ψ t)) - R t))
      (Icc 0 τ) t := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hZ t ht
    have hp := h.isStarProjection ht
    have hK1 : (1 - P t, ⁅B t, P t⁆) ∈ (operatorDerivation V.generator).graph := by
      have h6 := (operatorDerivation V.generator).graph.sub_mem hδ.one_mem
        ((h.mem_graph_iff ht).mp (h.projection_mem ht))
      simpa using h6
    have hK : (X t, ⁅B t, P t⁆ - b t • ((1 - P t) * P' t * P t - ⁅B t, Z t⁆)) ∈
        (operatorDerivation V.generator).graph := (operatorDerivation V.generator).graph.sub_mem hK1
      ((operatorDerivation V.generator).graph.smul_mem (b t) ((h.mem_graph_iff ht).mp h3))
    have hXd : HasDerivWithinAt X (-P' t - (b t • Z' t +
        (Complex.I * (-a' t / a t ^ 2 : ℝ)) • Z t)) (Icc 0 τ) t :=
      (h1.const_sub 1).sub ((hbd t ht).smul h2)
    refine (hψ.hasDerivWithinAt_apply ht (hθ t ht) hXd hK).congr_deriv ?_
    congr 1
    have hab : (a t : ℂ) * b t = Complex.I := by
      have h6 : (a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha0 t ht).ne'
      rw [hb]
      push_cast
      field_simp
    have hPP : (1 - P t) * P' t * P t = P' t - P t * P' t := by
      have h6 := ((isOffDiag_iff hp.isIdempotentElem).mp h5).1
      rw [sub_mul, sub_mul, one_mul, h6, sub_zero, eq_sub_iff_add_eq, add_comm]
      exact h5
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    clear_value b
    rw [hPP]
    simp only [hX, sub_apply, add_apply, smul_apply, one_apply_eq_self, neg_apply, Ring.lie_def,
      mul_apply_eq_comp, map_sub, map_smul, R]
    linear_combination (norm := module)
      (-Complex.I * hab - hII) • (P' t (ψ t) - P t (P' t (ψ t)))
  -- the growth of the norm
  have hest : ∀ t ∈ Icc 0 τ, (⟪V (-θ t) (X t (ψ t)), V (-θ t) (-Complex.I •
      ((a t : ℂ) • B t) (X t (ψ t)) - P t (P' t (ψ t)) - R t)⟫_ℂ).re ≤
        κ t * ‖ψ 0‖ * ‖V (-θ t) (X t (ψ t))‖ := fun t ht ↦ by
    obtain ⟨-, -, -, h4, -, -, h7, h8⟩ := hZ t ht
    have hp := h.isStarProjection ht
    have hΔ := h.gap_pos ht
    have hat := ha0 t ht
    have hpp : ∀ x, P t (P t x) = P t x := fun x ↦
      congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
    have hpZ : ∀ x, P t (Z t x) = 0 := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) h4
    have hps : ∀ x y, ⟪P t x, y⟫_ℂ = ⟪x, P t y⟫_ℂ := hp.isSelfAdjoint.isSymmetric
    rw [(V _).inner_map_map, (V _).norm_map]
    set v := X t (ψ t) with hv
    have hPv : P t v = 0 := by
      simp only [hv, hX, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hpp, hpZ,
        sub_self, smul_zero]
    have e1 : (⟪v, -Complex.I • ((a t : ℂ) • B t) v⟫_ℂ).re = 0 :=
      re_inner_neg_I_smul (fun x y ↦ by
        have h1 : ⟪B t x, y⟫_ℂ = ⟪x, B t y⟫_ℂ := hBsym t ht x y
        change ⟪(a t : ℂ) • B t x, y⟫_ℂ = ⟪x, (a t : ℂ) • B t y⟫_ℂ
        rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal]) v
    have e2 : ⟪v, P t (P' t (ψ t))⟫_ℂ = 0 := by rw [← hps, hPv, inner_zero_left]
    have e3 : ⟪v, Z' t (ψ t)⟫_ℂ = ⟪v, ((1 - P t) * Z' t) (ψ t)⟫_ℂ := by
      have h1 : ((1 - P t) * Z' t) (ψ t) = Z' t (ψ t) - P t (Z' t (ψ t)) := rfl
      rw [h1, inner_sub_right, ← hps, hPv, inner_zero_left, sub_zero]
    have e4 : ‖⟪v, R t⟫_ℂ‖ ≤ κ t * ‖ψ 0‖ * ‖v‖ := by
      have h1 : ⟪v, R t⟫_ℂ = ⟪v, b t • ((1 - P t) * Z' t) (ψ t) +
          (Complex.I * (-a' t / a t ^ 2 : ℝ)) • Z t (ψ t)⟫_ℂ := by
        simp only [R]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right _ _ (b t), e3]
      have h2 : ‖(Complex.I * (-a' t / a t ^ 2 : ℝ) : ℂ)‖ = |a' t| / a t ^ 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_neg, abs_of_pos (pow_pos hat 2)]
      have h3 : ‖b t • ((1 - P t) * Z' t) (ψ t) +
          (Complex.I * (-a' t / a t ^ 2 : ℝ)) • Z t (ψ t)‖ ≤ κ t * ‖ψ 0‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, hbn t ht, h2, ← hnorm t ht]
        have h5 := ((1 - P t) * Z' t).le_of_opNorm_le h8 (ψ t)
        have h6 := (Z t).le_of_opNorm_le h7 (ψ t)
        have h9 : 0 ≤ |a' t| / a t ^ 2 := by positivity
        refine ((add_le_add (mul_le_mul_of_nonneg_left h5 (inv_pos.mpr hat).le)
          (mul_le_mul_of_nonneg_left h6 h9)).trans_eq ?_).trans
            (mul_le_mul_of_nonneg_right (hκb t ht) (norm_nonneg _))
        field_simp
      rw [h1]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    rw [inner_sub_right, inner_sub_right, e2, sub_zero, Complex.sub_re, e1, zero_sub]
    exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans e4
  have hκ0 : ∀ t ∈ Icc 0 τ, 0 ≤ κ t := fun t ht ↦ by
    have h1 := h.gap_pos ht
    have h2 := ha0 t ht
    exact le_trans (by positivity) (hκb t ht)
  have key := norm_le_add_integral (hκ.mul_const ‖ψ 0‖)
    (fun s hs ↦ mul_nonneg (hκ0 s hs) (norm_nonneg _)) hder hest ht
  rw [(V _).norm_map, (V _).norm_map, intervalIntegral.integral_mul_const] at key
  -- the corrector at the two ends
  have hcorr : ∀ s ∈ Icc 0 τ, ‖b s • Z s (ψ s)‖ ≤ ‖B' s‖ / (a s * Δ s ^ 2) * ‖ψ 0‖ :=
    fun s hs ↦ by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := hZ s hs
      rw [norm_smul, hbn s hs, ← hnorm s hs]
      refine (mul_le_mul_of_nonneg_left ((Z s).le_of_opNorm_le h7 (ψ s))
        (inv_pos.mpr (ha0 s hs)).le).trans_eq ?_
      field_simp
  have hXv : ∀ s, X s (ψ s) = ψ s - P s (ψ s) - b s • Z s (ψ s) := fun _ ↦ rfl
  have h1 : ‖ψ t - P t (ψ t)‖ ≤ ‖X t (ψ t)‖ + ‖b t • Z t (ψ t)‖ := by
    rw [hXv]
    exact norm_le_norm_sub_add _ _
  have h2 : ‖X 0 (ψ 0)‖ ≤ ‖ψ 0 - P 0 (ψ 0)‖ + ‖b 0 • Z 0 (ψ 0)‖ := by
    rw [hXv]
    exact norm_sub_le _ _
  linarith [hcorr t ht, hcorr 0 h0]

end ManyBody

end
