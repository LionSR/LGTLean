/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LaplaceResolvent
import LGTLean.Net.GNSHamiltonian
import LGTLean.Net.MinMaxSpectrum

/-!
# The gap of a self-adjoint operator and its unitary group

Let `A` be a self-adjoint operator and `Ω` a unit vector with `A Ω = 0`.

* If `Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, A x⟩` on the domain of `A`, with `Δ > 0`, then `0` is a simple
  eigenvalue and the rest of the spectrum of `A` is in `[Δ, ∞)`
  (`ManyBody.isGappedOperator_of_gap`).
* Let `V t = e^{-itA}`. The inequality holds on the domain of `A` if and only if

  `Im ∫_0^∞ e^{-t + iΔt} ⟨y, V t y⟩ dt ≤ 0`

  for the vectors `y = x - ⟨Ω, x⟩ Ω`, and it suffices to know this for a dense set of vectors `x`
  (`ManyBody.UnitaryFlow.gap_of_im_nonpos`, `ManyBody.UnitaryFlow.im_nonpos_of_gap`).

The second criterion is about the correlation functions `⟨y, V t y⟩` only. It is therefore
preserved by limits in which these functions converge for every `t`, such as the limit of infinite
volume, in which the operators and their domains cannot be compared. No core of `A` is needed.

*Proof of the criterion.* The integral is `⟨y, x⟩` with `x = (1 + i(A - Δ))⁻¹ y`, and
`Im ⟨y, x⟩ = Δ ‖x‖² - ⟨x, A x⟩`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The spectrum of a self-adjoint operator -/

/-- **A point outside the spectrum**: if `c ‖x‖ ≤ ‖A x - z x‖` and `c ‖x‖ ≤ ‖A x - z̄ x‖` with
`c > 0` for a self-adjoint `A`, then `z` is not in the spectrum of `A`. -/
theorem notMem_spectrumSet_of_le [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {z : ℂ}
    {c : ℝ} (hc : 0 < c) (h1 : ∀ x y, (x, y) ∈ A.graph → c * ‖x‖ ≤ ‖y - z • x‖)
    (h2 : ∀ x y, (x, y) ∈ A.graph → c * ‖x‖ ≤ ‖y - (starRingEnd ℂ) z • x‖) : z ∉ spectrumSet A := by
  rw [spectrumSet, Set.mem_ofPred_eq, not_not]
  set F : A.graph →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E -
    z • ContinuousLinearMap.fst ℂ E E) ∘L A.graph.subtypeL with hF
  have hFz : ∀ w : A.graph, F w = w.val.2 - z • w.val.1 := fun _ ↦ rfl
  have hgc : CompleteSpace A.graph := hA.isClosed.completeSpace_coe
  have hanti : AntilipschitzWith (Real.toNNReal (max c⁻¹ (1 + ‖z‖ * c⁻¹))) F := by
    refine AddMonoidHomClass.antilipschitz_of_bound F fun w ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h3 : ‖w.val.1‖ ≤ c⁻¹ * ‖F w‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h1 _ _ w.property
    refine max_le (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h4 : w.val.2 = F w + z • w.val.1 := by rw [hFz, sub_add_cancel]
    calc ‖w.val.2‖ ≤ ‖F w‖ + ‖z‖ * ‖w.val.1‖ := by
          rw [h4]
          exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ ‖F w‖ + ‖z‖ * (c⁻¹ * ‖F w‖) := by gcongr
      _ = _ := by ring
  have hcl : IsClosed (F.range : Set E) := hanti.isClosed_range F.uniformContinuous
  have hr : F.range = ⊤ := by
    have : CompleteSpace F.range := hcl.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h3 : (w, (starRingEnd ℂ) z • w) ∈ A.graph := by
      rw [hA.mem_graph_iff_inner]
      intro a b hab
      have h4 := (Submodule.mem_orthogonal _ _).mp hw _ ⟨⟨(a, b), hab⟩, rfl⟩
      change ⟪b - z • a, w⟫_ℂ = 0 at h4
      rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h4
      rw [h4, inner_smul_right]
    have h4 := h2 _ _ h3
    rw [sub_self, norm_zero] at h4
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hc) (norm_nonneg _))
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · have h3 : F ⟨_, A.mem_graph x⟩ = F ⟨_, A.mem_graph y⟩ := hxy
    exact Subtype.ext (congrArg (fun w : A.graph ↦ w.val.1) (hanti.injective h3))
  · obtain ⟨p, hp⟩ : w ∈ F.range := hr ▸ Submodule.mem_top
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 p.property
    refine ⟨x, ?_⟩
    change A x - z • (x : E) = w
    rw [hx1, hx2]
    exact hp

/-- **An operator with a gap above an eigenvector.** Let `A` be self-adjoint, `A Ω = 0` for a unit
vector `Ω`, and `Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, A x⟩` on the domain, with `Δ > 0`. Then `0` is a
simple eigenvalue of `A` and the rest of the spectrum is in `[Δ, ∞)`. -/
theorem isGappedOperator_of_gap [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {Ω : E}
    (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ A.graph) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x y, (x, y) ∈ A.graph → Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re) :
    IsGappedOperator A 0 Δ := by
  have hsym : ∀ {x y : E}, (x, y) ∈ A.graph → ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := fun h ↦
    hA.mem_graph_iff_inner.mp h _ _ h
  have him : ∀ {x y : E}, (x, y) ∈ A.graph → (⟪x, y⟫_ℂ).im = 0 := fun {x y} h ↦ by
    have h1 := congrArg Complex.im (hsym h)
    rw [← inner_conj_symm, Complex.conj_im] at h1
    linarith
  refine ⟨hA, ?_, ⟨Ω, hΩ, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩, hΔ, fun z hz hz0 ↦ ?_⟩
  · intro hbij
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 h0
    have h1 := hbij.1 (a₁ := x) (a₂ := 0) (by simp [hx2])
    rw [show Ω = (x : E) from hx1.symm, h1, ZeroMemClass.coe_zero, norm_zero] at hΩ
    exact zero_ne_one hΩ
  · rw [Complex.ofReal_zero, zero_smul] at hx
    exact mem_span_of_gap hΩ hΔ (hgap _ _ hx) rfl
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 := A.graph.smul_mem r h0
    simpa using h1
  · rw [Complex.ofReal_zero] at hz0
    by_contra hcon
    push Not at hcon
    refine absurd hz ?_
    by_cases hzi : z.im = 0
    · -- a real number below the gap
      have hzr : z = (z.re : ℂ) := Complex.ext rfl hzi
      set t := z.re with ht
      have ht1 : t < Δ := by simpa using hcon t hzr
      have ht0 : t ≠ 0 := fun h ↦ hz0 (by rw [hzr, h, Complex.ofReal_zero])
      rw [hzr]
      have key : ∀ x y, (x, y) ∈ A.graph →
          ((Δ - t)⁻¹ + |t|⁻¹)⁻¹ * ‖x‖ ≤ ‖y - (t : ℂ) • x‖ := fun x y h ↦ by
        have hd : 0 < Δ - t := sub_pos.2 ht1
        have ht' : 0 < |t| := abs_pos.2 ht0
        rw [inv_mul_le_iff₀ (by positivity)]
        set u := y - (t : ℂ) • x with hu
        set r := ⟪Ω, x⟫_ℂ with hr
        have h1 : ⟪Ω, y⟫_ℂ = 0 := by
          have := hA.mem_graph_iff_inner.mp h _ _ h0
          rw [← this, inner_zero_left]
        have h2 : |t| * ‖r‖ ≤ ‖u‖ := by
          have h3 : ⟪Ω, u⟫_ℂ = -(t * r) := by rw [hu, inner_sub_right, h1, inner_smul_right]; ring
          have h4 := norm_inner_le_norm (𝕜 := ℂ) Ω u
          rwa [h3, hΩ, one_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
        set x' := x - r • Ω with hx'
        have h3 : ‖x'‖ ^ 2 = ‖x‖ ^ 2 - ‖r‖ ^ 2 := by
          rw [hx', @norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, mul_one, ← inner_conj_symm x Ω,
            Complex.mul_conj', ← Complex.ofReal_pow]
          change ‖x‖ ^ 2 - 2 * ‖r‖ ^ 2 + ‖r‖ ^ 2 = _
          ring
        have h4 : (Δ - t) * ‖x'‖ ^ 2 ≤ (⟪x', u⟫_ℂ).re := by
          have h5 : ⟪x', u⟫_ℂ = ⟪x, y⟫_ℂ - (t * (‖x'‖ ^ 2 : ℝ) : ℝ) := by
            have h6 : ⟪x', x⟫_ℂ = ((‖x'‖ ^ 2 : ℝ) : ℂ) := by
              rw [h3, hx', inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, ← hr,
                Complex.conj_mul']
              push_cast
              rfl
            have h7 : ⟪x', y⟫_ℂ = ⟪x, y⟫_ℂ := by
              rw [hx', inner_sub_left, inner_smul_left, h1, mul_zero, sub_zero]
            rw [hu, inner_sub_right, inner_smul_right, h6, h7]
            push_cast
            rfl
          rw [h5, Complex.sub_re, Complex.ofReal_re]
          have h6 := hgap _ _ h
          rw [← h3] at h6
          linarith
        have h5 : (Δ - t) * ‖x'‖ ≤ ‖u‖ := by
          have h6 : (⟪x', u⟫_ℂ).re ≤ ‖x'‖ * ‖u‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
          rcases (norm_nonneg x').eq_or_lt with h0 | h0
          · rw [← h0, mul_zero]
            exact norm_nonneg u
          · refine le_of_mul_le_mul_left ?_ h0
            linarith [show ‖x'‖ * ((Δ - t) * ‖x'‖) = (Δ - t) * ‖x'‖ ^ 2 by ring]
        have h6 : ‖x‖ ≤ ‖x'‖ + ‖r‖ := by
          have h7 : x = x' + r • Ω := by rw [hx', sub_add_cancel]
          calc ‖x‖ = ‖x' + r • Ω‖ := by rw [← h7]
            _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_smul, hΩ, mul_one])
        refine h6.trans ?_
        rw [add_mul, inv_mul_eq_div, inv_mul_eq_div]
        exact add_le_add ((le_div_iff₀ hd).2 (by linarith)) ((le_div_iff₀ ht').2 (by linarith))
      refine notMem_spectrumSet_of_le hA (c := ((Δ - t)⁻¹ + |t|⁻¹)⁻¹) ?_ key ?_
      · have hd : 0 < Δ - t := sub_pos.2 ht1
        have ht' : 0 < |t| := abs_pos.2 ht0
        positivity
      · simpa only [Complex.conj_ofReal] using key
    · -- a number that is not real
      have key : ∀ w : ℂ, |w.im| = |z.im| → ∀ x y, (x, y) ∈ A.graph →
          |z.im| * ‖x‖ ≤ ‖y - w • x‖ := fun w hw x y h ↦ by
        have h1 : (⟪x, y - w • x⟫_ℂ).im = -(w.im * ‖x‖ ^ 2) := by
          rw [inner_sub_right, Complex.sub_im, him h, inner_smul_right, inner_self_eq_norm_sq_to_K]
          change 0 - (w * ((‖x‖ : ℝ) : ℂ) ^ 2).im = _
          rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
          ring
        have h2 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (y - w • x))
        rw [h1, abs_neg, abs_mul, hw, abs_of_nonneg (sq_nonneg ‖x‖)] at h2
        rcases (norm_nonneg x).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]
          exact norm_nonneg _
        · refine le_of_mul_le_mul_left ?_ h0
          linarith [show ‖x‖ * (|z.im| * ‖x‖) = |z.im| * ‖x‖ ^ 2 by ring]
      exact notMem_spectrumSet_of_le hA (abs_pos.2 hzi) (key z rfl)
        (key _ (by rw [Complex.conj_im, abs_neg]))

/-- **The ground vector of an operator with a gap**: a unit vector `Ω` with `A Ω = 0` spans the
kernel. -/
theorem IsGappedOperator.mem_graph_zero_iff [CompleteSpace E] {A : E →ₗ.[ℂ] E} {Δ : ℝ}
    (h : IsGappedOperator A 0 Δ) {Ω : E} (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ A.graph) {x : E} :
    (x, 0) ∈ A.graph ↔ x ∈ Submodule.span ℂ {Ω} := by
  constructor
  · intro hx
    obtain ⟨v, -, hv⟩ := h.exists_ground
    have h2 := hv x
    have h3 := hv Ω
    rw [Complex.ofReal_zero, zero_smul] at h2 h3
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h2.1 hx)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (h3.1 h0)
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [← hs, h, zero_smul, norm_zero] at hΩ
      exact zero_ne_one hΩ
    refine Submodule.mem_span_singleton.2 ⟨r * s⁻¹, ?_⟩
    rw [← hs, smul_smul, inv_mul_cancel_right₀ hs0, hr]
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simpa using A.graph.smul_mem r h0

/-! ### The gap in terms of the unitary group -/

namespace UnitaryFlow

variable [CompleteSpace E] {V : UnitaryFlow E} {Ω : E} {Δ : ℝ}

variable (V Δ) in
/-- The integral `∫_0^∞ e^{-t + iΔt} ⟨y, V t y⟩ dt`. -/
def gapIntegral (y : E) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-((1 - Complex.I * Δ) * t)) * ⟪y, V t y⟫_ℂ

omit [CompleteSpace E] in
private theorem re_pos : 0 < (1 - Complex.I * (Δ : ℂ)).re := by simp

theorem gapIntegral_eq (y : E) :
    V.gapIntegral Δ y = ⟪y, V.laplace (1 - Complex.I * Δ) y⟫_ℂ := (inner_laplace re_pos y y).symm

theorem im_gapIntegral {x y : E} (h : (x, y) ∈ V.generator.graph) :
    (V.gapIntegral Δ ((1 - Complex.I * Δ) • x + Complex.I • y)).im =
      Δ * ‖x‖ ^ 2 - (⟪x, y⟫_ℂ).re := by
  rw [gapIntegral_eq, laplace_apply_of_mem_graph re_pos h, inner_add_left, inner_smul_left,
    inner_smul_left, inner_self_eq_norm_sq_to_K, inner_comm_of_mem_graph h h]
  change (_ * ((‖x‖ : ℝ) : ℂ) ^ 2 + _).im = _
  rw [← Complex.ofReal_pow, Complex.add_im, Complex.im_mul_ofReal]
  simp [sub_eq_add_neg]

theorem continuous_gapIntegral : Continuous (V.gapIntegral Δ) := by
  simp only [funext gapIntegral_eq]
  exact continuous_id.inner (continuous_laplace re_pos)

omit [CompleteSpace E] in
private theorem norm_sub_inner_smul_sq (hΩ : ‖Ω‖ = 1) (x : E) :
    ‖x - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, mul_one, ← inner_conj_symm x Ω,
    Complex.mul_conj', ← Complex.ofReal_pow]
  change ‖x‖ ^ 2 - 2 * ‖⟪Ω, x⟫_ℂ‖ ^ 2 + ‖⟪Ω, x⟫_ℂ‖ ^ 2 = _
  ring

/-- **The gap from the correlation functions.** Let `V t = e^{-itA}` with `A Ω = 0`, `‖Ω‖ = 1`. If
`Im ∫_0^∞ e^{-t + iΔt} ⟨y, V t y⟩ dt ≤ 0` for `y = x - ⟨Ω, x⟩ Ω` with `x` in a dense set, then
`Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, A x⟩` for every `x` in the domain of `A`. -/
theorem gap_of_im_nonpos (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ V.generator.graph) {S : Set E}
    (hS : Dense S) (h : ∀ x ∈ S, (V.gapIntegral Δ (x - ⟪Ω, x⟫_ℂ • Ω)).im ≤ 0) {x y : E}
    (hxy : (x, y) ∈ V.generator.graph) :
    Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  have hall : ∀ w, (V.gapIntegral Δ (w - ⟪Ω, w⟫_ℂ • Ω)).im ≤ 0 := fun w ↦ by
    refine closure_minimal (t := {w | (V.gapIntegral Δ (w - ⟪Ω, w⟫_ℂ • Ω)).im ≤ 0}) h
      (isClosed_le ?_ continuous_const) (hS w)
    exact Complex.continuous_im.comp (continuous_gapIntegral.comp (by fun_prop))
  set r := ⟪Ω, x⟫_ℂ with hr
  have hy : ⟪Ω, y⟫_ℂ = 0 := by rw [← inner_comm_of_mem_graph hxy h0, inner_zero_left]
  have h1 : (x - r • Ω, y) ∈ V.generator.graph := by
    simpa using V.generator.graph.sub_mem hxy (V.generator.graph.smul_mem r h0)
  have hx' : ⟪Ω, x - r • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ, ← hr]
    simp
  have h2 := hall ((1 - Complex.I * Δ) • (x - r • Ω) + Complex.I • y)
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy, mul_zero, mul_zero, add_zero,
    zero_smul, sub_zero, im_gapIntegral h1, norm_sub_inner_smul_sq hΩ, inner_sub_left,
    inner_smul_left, hy, mul_zero, sub_zero] at h2
  linarith

/-- **The correlation functions of an operator with a gap.** -/
theorem im_nonpos_of_gap (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ V.generator.graph)
    (hgap : ∀ x y, (x, y) ∈ V.generator.graph → Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re)
    (x : E) : (V.gapIntegral Δ (x - ⟪Ω, x⟫_ℂ • Ω)).im ≤ 0 := by
  set w := x - ⟪Ω, x⟫_ℂ • Ω with hw
  have hw0 : ⟪Ω, w⟫_ℂ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  set z : ℂ := 1 - Complex.I * Δ with hz
  have hzp : 0 < z.re := re_pos
  have h1 := laplace_mem_graph (V := V) hzp w
  set v := V.laplace z w with hv
  have h2 : ⟪Ω, v⟫_ℂ = 0 := by
    have h3 := inner_comm_of_mem_graph h1 h0
    rw [inner_zero_left, inner_smul_right, inner_sub_right, inner_smul_right, hw0, sub_zero] at h3
    have h4 : z ≠ 0 := fun h ↦ by rw [h] at hzp; exact lt_irrefl _ hzp
    simpa [h4] using h3.symm
  have h3 := im_gapIntegral (Δ := Δ) h1
  have h4 : (1 - Complex.I * Δ) • v + Complex.I • Complex.I • (z • v - w) = w := by
    rw [smul_smul, Complex.I_mul_I, ← hz]
    module
  have h5 := hgap _ _ h1
  rw [h4] at h3
  rw [h2, norm_zero] at h5
  rw [h3]
  linarith

/-- **A unitary group with a gap.** The generator of a unitary group that fixes the unit vector `Ω`
has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`, if
`Im ∫_0^∞ e^{-t + iΔt} ⟨y, V t y⟩ dt ≤ 0` for `y = x - ⟨Ω, x⟩ Ω` with `x` in a dense set. -/
theorem isGappedOperator_generator (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ V.generator.graph) (hΔ : 0 < Δ)
    {S : Set E} (hS : Dense S) (h : ∀ x ∈ S, (V.gapIntegral Δ (x - ⟪Ω, x⟫_ℂ • Ω)).im ≤ 0) :
    IsGappedOperator V.generator 0 Δ :=
  isGappedOperator_of_gap V.isSelfAdjoint_generator hΩ h0 hΔ fun _ _ hxy ↦
    gap_of_im_nonpos hΩ h0 hS h hxy

end UnitaryFlow

end ManyBody

end
