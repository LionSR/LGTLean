/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseReflection
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An infrared bound for kernels of heat type

Let `K` be a kernel of heat type for a phase `χ`, with the constant `Λ ≥ 1` (`LGT.IsPhaseKernel`),
and `W(g) = Π_{(x, y)} K(g_x, g_y)` on a finite graph with finitely many reflections such that every
link is cut by one of them.

* **The infrared bound** (`LGT.IsPhaseKernel.infrared_bound`): for every real function `h` of the
  vertices `⟨|Σ_{(x, y)} (h_x - h_y)(χ(g_x) - χ(g_y))|²⟩ ≤ (Λ - 1) Σ_{(x, y)} (h_x - h_y)²`.
* The same for every function `f` of the links in the place of the gradient of `h`
  (`LGT.IsPhaseKernel.integral_sq_flow_le`), since only the gradient part of `f` contributes
  (`LGT.exists_gradient`). If `f` is a flow from `x` to `y` this bounds `⟨|χ(g_x) - χ(g_y)|²⟩`.

*Proof.* If the bound holds with a constant `λ ≥ Λ - 1` for all `h`, then one reflection
(`LGT.IsPhaseKernel.integral_sq_gradSum_le`) gives it with `λ` on the links that are not cut and
`Λ - 1` on the cut links. The mean over the `N` reflections improves `λ` to
`λ - (λ - (Λ - 1))/N` (`LGT.le_of_forall_improve`). No maximizer is needed.

For the heat kernel of `U(1)` at the time `s` it is `Λ - 1 = e^{2s} - 1`, which is `2s` to first
order, as in the Gaussian approximation. Infrared bounds from reflection positivity are due to
J. Fröhlich, B. Simon and T. Spencer, Commun. Math. Phys. 50, 79 (1976), which was not read; the
proof here is not taken from it.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Filter
open scoped ComplexConjugate Topology

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT

section Energy

variable {V E : Type*} [Fintype E] (src dst : E → V)

/-- The energy `Σ_e (h_x - h_y)²` of a function on the vertices. -/
def gradEnergy (h : V → ℝ) : ℝ := ∑ e, (h (src e) - h (dst e)) ^ 2

variable {src dst} {R : Equiv.Perm V} {ρ : Equiv.Perm E} {H : V → Prop}

open scoped Classical in
/-- The energy of the two folded functions and of the cut links. -/
theorem IsLinkReflection.gradEnergy_fold (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ) :
    gradEnergy src dst (foldFun R H h) + gradEnergy src dst (foldFun R H (h ∘ R)) +
      2 * ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2 =
        2 * gradEnergy src dst h := by
  set f : (V → ℝ) → ℝ := fun h ↦
    ∑ e, if H (src e) ∧ H (dst e) then (h (src e) - h (dst e)) ^ 2 else 0 with hf
  have h1 : ∀ h : V → ℝ, f (h ∘ R) =
      ∑ e, if ¬ H (src e) ∧ ¬ H (dst e) then (h (src e) - h (dst e)) ^ 2 else 0 := fun h ↦ by
    rw [hf]
    dsimp only
    rw [← Equiv.sum_comp ρ]
    refine sum_congr rfl fun e _ ↦ ?_
    rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, hR.exchange, Function.comp_apply, hR.involutive]
    · simp only [h1, h2, hR.exchange, Function.comp_apply, hR.involutive,
        and_comm (a := ¬ H (dst e))]
      exact if_congr Iff.rfl (by ring) rfl
  have h2 : ∀ h : V → ℝ, gradEnergy src dst h = f h + f (h ∘ R) +
      ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2 := fun h ↦ by
    have h3 : ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2 =
        ∑ e with ¬ (H (src e) ↔ H (dst e)), (h (src e) - h (dst e)) ^ 2 := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [cutGrad]
      rcases hR.cut_ends (mem_filter.1 he).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [← h4, ← h3]
      · rw [← h4, ← h3]
        ring
    rw [h3, h1, hf, gradEnergy, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases hs : H (src e) <;> by_cases hd : H (dst e) <;> simp [hs, hd]
  have h4 : ∀ h : V → ℝ, f (foldFun R H h) = f h := fun h ↦ by
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases hs : H (src e) <;> by_cases hd : H (dst e) <;> simp [foldFun, hs, hd]
  have h5 : ∀ h : V → ℝ, ∑ e with ¬ (H (src e) ↔ H (dst e)),
      cutGrad src dst R H (foldFun R H h) e ^ 2 = 0 := fun h ↦ sum_eq_zero fun e _ ↦ by
    have h6 := congrFun (hR.foldFun_comp h) (cutEnd src dst H e)
    rw [Function.comp_apply] at h6
    rw [cutGrad, h6, sub_self]
    norm_num
  have h6 : (h ∘ R) ∘ R = h := funext fun x ↦ congrArg h (hR.involutive x)
  rw [h2 (foldFun R H h), h2 (foldFun R H (h ∘ R)), h2 h, hR.foldFun_comp, hR.foldFun_comp, h4, h4,
    h5, h5]
  ring

open scoped Classical in
theorem IsLinkReflection.sum_cutGrad (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ) :
    ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2 =
      ∑ e with ¬ (H (src e) ↔ H (dst e)), (h (src e) - h (dst e)) ^ 2 := by
  refine sum_congr rfl fun e he ↦ ?_
  rw [cutGrad]
  rcases hR.cut_ends (mem_filter.1 he).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [← h4, ← h3]
  · rw [← h4, ← h3]
    ring

end Energy

/-- An inequality that improves itself. -/
theorem le_of_forall_improve {A B b : ℝ} {N : ℕ} (hN : 0 < N)
    (P : ℝ → Prop) (hP : ∀ lam, P lam → A ≤ lam * B)
    (h : ∀ lam, b ≤ lam → P lam → P (lam - (lam - b) / N)) {l₀ : ℝ} (hl : b ≤ l₀) (h0 : P l₀) :
    A ≤ b * B := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  set q : ℝ := 1 - 1 / N with hq
  have hq0 : 0 ≤ q := sub_nonneg.2 ((div_le_one (by linarith)).2 hN1)
  have hq1 : q < 1 := sub_lt_self _ (by positivity)
  have h1 : ∀ n : ℕ, P (b + (l₀ - b) * q ^ n) := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h2 := h _ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hl) (pow_nonneg hq0 n))) ih
      convert h2 using 1
      rw [hq]
      ring
  have h2 : Tendsto (fun n : ℕ ↦ (b + (l₀ - b) * q ^ n) * B) atTop
      (𝓝 ((b + (l₀ - b) * 0) * B)) :=
    (tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _)).mul_const _
  rw [mul_zero, add_zero] at h2
  exact ge_of_tendsto' h2 fun n ↦ hP _ (h1 n)

variable {X V E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ} {χ ζ : X → ℂ} {Λ : ℝ} [Fintype V] [Fintype E] {src dst : E → V}

namespace IsPhaseKernel

variable (hK : IsPhaseKernel μ K κ χ ζ Λ)

include hK

/-- **The infrared bound.** On a finite graph in which every link is cut by one of finitely many
reflections, `∫ W |Σ_e (h_x - h_y)(χ(g_x) - χ(g_y))|² ≤ (Λ - 1) Σ_e (h_x - h_y)² ∫ W`. -/
theorem infrared_bound (hΛ : 1 ≤ Λ) {ι : Type*} [Fintype ι] {R : ι → Equiv.Perm V}
    {ρ : ι → Equiv.Perm E} {H : ι → V → Prop}
    (hR : ∀ p, IsLinkReflection src dst (R p) (ρ p) (H p))
    (hcut : ∀ e, ∃ p, ¬ (H p (src e) ↔ H p (dst e))) (h : V → ℝ) :
    ∫ g, kernelWeight K src dst g * ‖gradSum χ src dst h g‖ ^ 2 ∂Measure.pi (fun _ : V ↦ μ) ≤
      (Λ - 1) * (∫ g, kernelWeight K src dst g ∂Measure.pi fun _ : V ↦ μ) *
        gradEnergy src dst h := by
  classical
  set Z := ∫ g, kernelWeight K src dst g ∂Measure.pi (fun _ : V ↦ μ) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun g ↦ hK.kernelWeight_nonneg src dst g
  set I : (V → ℝ) → ℝ := fun h ↦ ∫ g, kernelWeight K src dst g * ‖gradSum χ src dst h g‖ ^ 2
    ∂Measure.pi (fun _ : V ↦ μ) with hI
  set b := (Λ - 1) * Z with hb
  have hE0 : ∀ h : V → ℝ, 0 ≤ gradEnergy src dst h := fun h ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases isEmpty_or_nonempty E with hE | hE
  · have h1 : ∀ g, gradSum χ src dst h g = 0 := fun g ↦ by simp [gradSum]
    simp [h1, gradEnergy]
  have hι : 0 < Fintype.card ι := by
    obtain ⟨p, -⟩ := hcut (Classical.arbitrary E)
    exact Fintype.card_pos_iff.2 ⟨p⟩
  -- a first bound
  have hW := hK.isBddMeas_kernelWeight src dst
  have hfirst : ∀ h, I h ≤ 4 * Fintype.card E * Z * gradEnergy src dst h := fun h ↦ by
    have h1 : ∀ g : V → X, ‖gradSum χ src dst h g‖ ^ 2 ≤
        4 * Fintype.card E * gradEnergy src dst h := fun g ↦ by
      have h2 : ‖gradSum χ src dst h g‖ ≤ ∑ e, 2 * |h (src e) - h (dst e)| := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
        rw [hK.norm_phase, hK.norm_phase]
        norm_num
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E))
        (f := fun e ↦ 2 * |h (src e) - h (dst e)|)
      refine h3.trans (le_of_eq ?_)
      simp only [mul_pow, sq_abs]
      rw [← mul_sum, card_univ, gradEnergy]
      ring
    have h2 : I h ≤ ∫ g, kernelWeight K src dst g * (4 * Fintype.card E * gradEnergy src dst h)
        ∂Measure.pi (fun _ : V ↦ μ) :=
      integral_mono ((hK.isBddMeas_gradSum h).integrable_sq hW _)
        ((hW.integrable _).re.mul_const _) fun g ↦
          mul_le_mul_of_nonneg_left (h1 g) (hK.kernelWeight_nonneg src dst g)
    rw [integral_mul_const] at h2
    exact h2.trans (le_of_eq (by ring))
  refine le_of_forall_improve (N := Fintype.card ι) (b := b)
    (l₀ := max b (4 * Fintype.card E * Z)) hι
    (fun lam ↦ ∀ h, I h ≤ lam * gradEnergy src dst h) (fun lam hl ↦ hl h) (fun lam hbl hl h ↦ ?_)
    (le_max_left _ _) fun h ↦ (hfirst h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hE0 h))
  have h1 : ∀ p, I h ≤ lam * gradEnergy src dst h - (lam - b) *
      ∑ e with ¬ (H p (src e) ↔ H p (dst e)), (h (src e) - h (dst e)) ^ 2 := fun p ↦ by
    have h2 := hK.integral_sq_gradSum_le (hR p) hΛ h
    have h3 := (hR p).gradEnergy_fold h
    rw [(hR p).sum_cutGrad] at h2 h3
    have h4 := hl (foldFun (R p) (H p) h)
    have h5 := hl (foldFun (R p) (H p) (h ∘ R p))
    rw [← hZ] at h2
    change 2 * I h ≤ I _ + I _ + _ at h2
    set S := ∑ e with ¬ (H p (src e) ↔ H p (dst e)), (h (src e) - h (dst e)) ^ 2
    have h6 : 2 * ((Λ - 1) * S) * Z = 2 * (b * S) := by rw [hb]; ring
    have h7 : lam * gradEnergy src dst (foldFun (R p) (H p) h) +
        lam * gradEnergy src dst (foldFun (R p) (H p) (h ∘ R p)) + 2 * (lam * S) =
          2 * (lam * gradEnergy src dst h) := by
      linear_combination lam * h3
    rw [h6] at h2
    linarith
  have h2 : gradEnergy src dst h ≤ ∑ p, ∑ e with ¬ (H p (src e) ↔ H p (dst e)),
      (h (src e) - h (dst e)) ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun e _ ↦ ?_
    obtain ⟨p, hp⟩ := hcut e
    refine le_trans (le_of_eq ?_) (single_le_sum (fun q _ ↦ ?_) (mem_univ p))
    · rw [ite_eq_left hp]
    · split_ifs <;> positivity
  have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset ι)) ↦ h1 p
  rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at h3
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hι
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hbl)
  refine le_of_mul_le_mul_left ?_ hN
  have h5 : (Fintype.card ι : ℝ) * ((lam - (lam - b) / Fintype.card ι) * gradEnergy src dst h) =
      Fintype.card ι * (lam * gradEnergy src dst h) - (lam - b) * gradEnergy src dst h := by
    field_simp
  rw [h5]
  linarith

omit hK [Fintype V] [IsProbabilityMeasure μ] in
/-- **Only the gradient part of a flow matters.** For every function `f` of the links there is `h`
on the vertices with `Σ_e (h_x - h_y)² ≤ Σ_e f_e²` such that the sums with `f` and with the gradient
of `h` agree for all functions of the vertices. -/
theorem _root_.LGT.exists_gradient [Finite V] (src dst : E → V) (f : E → ℝ) :
    ∃ h : V → ℝ, gradEnergy src dst h ≤ ∑ e, f e ^ 2 ∧ ∀ s : V → ℂ,
      ∑ e, (f e : ℂ) * (s (src e) - s (dst e)) =
        ∑ e, ((h (src e) - h (dst e) : ℝ) : ℂ) * (s (src e) - s (dst e)) := by
  have := Fintype.ofFinite V
  set d : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun h ↦ WithLp.toLp 2 fun e ↦ h (src e) - h (dst e)
      map_add' := fun h h' ↦ by ext e; simp; ring
      map_smul' := fun c h ↦ by ext e; simp; ring } with hd
  set f' : EuclideanSpace ℝ E := WithLp.toLp 2 f with hf'
  set S := LinearMap.range d with hS
  obtain ⟨h, hh⟩ : (S.starProjection f') ∈ S := Submodule.starProjection_apply_mem _ _
  have horth : ∀ k : V → ℝ, ∑ e, (f e - (h (src e) - h (dst e))) * (k (src e) - k (dst e)) = 0 :=
    fun k ↦ by
      have h1 := Submodule.sub_starProjection_mem_orthogonal (K := S) f'
      have h2 := (Submodule.mem_orthogonal _ _).1 h1 (d k) ⟨k, rfl⟩
      rw [← hh, PiLp.inner_apply] at h2
      simpa [hd, hf'] using h2
  refine ⟨h, ?_, fun s ↦ ?_⟩
  · have h1 := horth h
    have h2 : ∑ e, f e ^ 2 = gradEnergy src dst h + ∑ e, (f e - (h (src e) - h (dst e))) ^ 2 +
        2 * ∑ e, (f e - (h (src e) - h (dst e))) * (h (src e) - h (dst e)) := by
      rw [gradEnergy, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h2, h1]
    have h3 : 0 ≤ ∑ e, (f e - (h (src e) - h (dst e))) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  · rw [← sub_eq_zero, ← sum_sub_distrib]
    have hr := horth fun v ↦ (s v).re
    have hi := horth fun v ↦ (s v).im
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← hr]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re]
      ring
    · rw [Complex.im_sum, Complex.zero_im, ← hi]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_im]
      ring

/-- **The infrared bound for flows.** -/
theorem integral_sq_flow_le (hΛ : 1 ≤ Λ) {ι : Type*} [Fintype ι] {R : ι → Equiv.Perm V}
    {ρ : ι → Equiv.Perm E} {H : ι → V → Prop}
    (hR : ∀ p, IsLinkReflection src dst (R p) (ρ p) (H p))
    (hcut : ∀ e, ∃ p, ¬ (H p (src e) ↔ H p (dst e))) (f : E → ℝ) :
    ∫ g, kernelWeight K src dst g * ‖∑ e, (f e : ℂ) * (χ (g (src e)) - χ (g (dst e)))‖ ^ 2
        ∂Measure.pi (fun _ : V ↦ μ) ≤
      (Λ - 1) * (∫ g, kernelWeight K src dst g ∂Measure.pi fun _ : V ↦ μ) * ∑ e, f e ^ 2 := by
  obtain ⟨h, h1, h2⟩ := exists_gradient src dst f
  have h3 := hK.infrared_bound hΛ hR hcut h
  have hZ0 : 0 ≤ ∫ g, kernelWeight K src dst g ∂Measure.pi (fun _ : V ↦ μ) :=
    integral_nonneg fun g ↦ hK.kernelWeight_nonneg src dst g
  refine le_trans (le_of_eq ?_) (h3.trans
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hΛ) hZ0)))
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [h2 fun v ↦ χ (g v), gradSum]

end IsPhaseKernel

end LGT

end
