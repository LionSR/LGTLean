/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelReflection

/-!
# Reflection positivity and the gradients of a phase, for kernels of heat type

Let `K(x, y) = ∫ κ(x, u) κ(y, u) dμ(u)` be a kernel as in `LGTLean/Net/KernelReflection.lean`, and
`χ` a phase, `|χ(x)| = 1`. The kernel is **of heat type** (`LGT.IsPhaseKernel`) if there is a
function `ζ` with `|ζ|² = Λ` constant and

`∫ κ(x, u) κ(y, u) ζ(u) dμ(u) = χ(x) χ(y) K(x, y)`.

For the heat kernel `K(x, y) = p_s(x ȳ)` of `U(1)` this holds with `χ(x) = x`, `ζ(u) = e^s u²` and
`Λ = e^{2s}` (`LGTLean/Net/CircleHeatKernel.lean`).

On a finite graph let `W(g) = Π_{(x, y)} K(g_x, g_y)`, and for a real function `h` of the vertices
let `A_h = Σ_{(x, y)} (h_x - h_y) (χ(g_x) - χ(g_y))` (`LGT.gradSum`). Let a reflection exchange `H`
and its complement, and let `h₁`, `h₂` be the two functions that are invariant under it and agree
with `h` on `H` and on the complement (`LGT.foldFun`). Then
(`LGT.IsPhaseKernel.integral_sq_gradSum_le`)

`2 ∫ W |A_h|² ≤ ∫ W |A_{h₁}|² + ∫ W |A_{h₂}|² + 2 (Λ - 1) Σ_{cut links} (h_x - h_y)² ∫ W`.

*Proof.* Let `P`, `Q` be the sums of `h` and of its reflection over the links in `H`, `D = P - Q`,
and `δ_e` the gradient of `h` on a cut link, with the end `t_e` in `H` and the variable `u_e` of the
square root `κ`. For `F = D + Σ_e δ_e (χ(g_{t_e}) - ζ(u_e) χ(g_{t_e})‾)` the integral of
`F(g, u) F(g ∘ R, u)‾` is nonnegative, before the integration over `u`
(`LGT.IsLinkKernel.reflection_square`). The integration over `u` replaces `ζ(u_e) χ(g_{t_e})‾` by
`χ` at the other end of the link, up to the term with `Λ - 1`
(`LGT.IsPhaseKernel.integral_cut_linear`).

The Gaussian domination of Fröhlich, Simon and Spencer uses a factor `e^{J Re χ(x) χ(y)‾}` of the
kernel. The heat kernel of `U(1)` is not such a factor times a kernel of positive type, since its
Fourier coefficients decrease faster than those of `e^{J cos θ}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset
open scoped ComplexConjugate

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT

/-- **A kernel of heat type for a phase** `χ : X → U(1)`: a kernel with a square root, and a
function `ζ` with `|ζ|² = Λ` whose mean between `x` and `y` is `χ(x) χ(y)`. -/
structure IsPhaseKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) (K κ : X → X → ℝ)
    (χ ζ : X → ℂ) (Λ : ℝ) : Prop extends IsLinkKernel μ K κ where
  measurable_phase : Measurable χ
  norm_phase : ∀ x, ‖χ x‖ = 1
  measurable_mid : Measurable ζ
  norm_mid : ∀ u, ‖ζ u‖ ^ 2 = Λ
  mean_mid : ∀ x y, ∫ u, ((κ x u * κ y u : ℝ) : ℂ) * ζ u ∂μ = χ x * χ y * K x y

variable {X V E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ} {χ ζ : X → ℂ} {Λ : ℝ} [Fintype V] [Fintype E]

namespace IsPhaseKernel

variable (hK : IsPhaseKernel μ K κ χ ζ Λ)

include hK

omit hK [Fintype V] in
/-- The integral of a product of functions of the variables of the cut links. -/
theorem _root_.LGT.integral_cut_prod (src dst : E → V) (H : V → Prop) [DecidablePred H]
    [DecidableEq E] (g g' : V → X) {φ : E → X → ℂ} {m : E → ℂ}
    (h0 : ∀ e, (H (src e) ↔ H (dst e)) → φ e = 1 ∧ m e = 1)
    (h1 : ∀ e, ¬ (H (src e) ↔ H (dst e)) → ∫ u, ((κ (g (cutEnd src dst H e)) u *
      κ (g' (cutEnd src dst H e)) u : ℝ) : ℂ) * φ e u ∂μ =
        m e * K (g (cutEnd src dst H e)) (g' (cutEnd src dst H e))) :
    ∫ u, ((cutRoot κ src dst H g u * cutRoot κ src dst H g' u : ℝ) : ℂ) * ∏ e, φ e (u e)
        ∂Measure.pi (fun _ : E ↦ μ) =
      (∏ e, m e) * ((∏ e, if ¬ (H (src e) ↔ H (dst e)) then
        K (g (cutEnd src dst H e)) (g' (cutEnd src dst H e)) else 1 : ℝ) : ℂ) := by
  classical
  have h2 : ∀ u : E → X, ((cutRoot κ src dst H g u * cutRoot κ src dst H g' u : ℝ) : ℂ) *
      ∏ e, φ e (u e) = ∏ e, ((if ¬ (H (src e) ↔ H (dst e)) then
        κ (g (cutEnd src dst H e)) (u e) * κ (g' (cutEnd src dst H e)) (u e) else 1 : ℝ) : ℂ) *
          φ e (u e) := fun u ↦ by
    rw [cutRoot, cutRoot, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : H (src e) ↔ H (dst e) <;> simp [he]
  simp only [h2]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : E ↦ μ) fun e x ↦
    ((if ¬ (H (src e) ↔ H (dst e)) then κ (g (cutEnd src dst H e)) x *
      κ (g' (cutEnd src dst H e)) x else 1 : ℝ) : ℂ) * φ e x, Complex.ofReal_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : H (src e) ↔ H (dst e)
  · obtain ⟨h3, h4⟩ := h0 e he
    simp [he, h3, h4]
  · simp only [he, not_false_eq_true, ite_true]
    exact h1 e he

omit [Fintype V] in
/-- **The integral over the variables of the cut links** of a product of two linear functions of
`ζ` and `ζ̄`. -/
theorem integral_cut_linear (src dst : E → V) (H : V → Prop) [DecidablePred H] [DecidableEq E]
    (g g' : V → X) (P Q : ℂ) (α β : E → ℂ) :
    ∫ u, ((cutRoot κ src dst H g u * cutRoot κ src dst H g' u : ℝ) : ℂ) *
      ((P + ∑ e with ¬ (H (src e) ↔ H (dst e)), α e * ζ (u e)) *
        (Q + ∑ e with ¬ (H (src e) ↔ H (dst e)), β e * conj (ζ (u e))))
        ∂Measure.pi (fun _ : E ↦ μ) =
      ((P + ∑ e with ¬ (H (src e) ↔ H (dst e)), α e * (χ (g (cutEnd src dst H e)) *
          χ (g' (cutEnd src dst H e)))) *
        (Q + ∑ e with ¬ (H (src e) ↔ H (dst e)), β e * conj (χ (g (cutEnd src dst H e)) *
          χ (g' (cutEnd src dst H e)))) +
        (Λ - 1) * ∑ e with ¬ (H (src e) ↔ H (dst e)), α e * β e) *
      ((∏ e, if ¬ (H (src e) ↔ H (dst e)) then
        K (g (cutEnd src dst H e)) (g' (cutEnd src dst H e)) else 1 : ℝ) : ℂ) := by
  set C : Finset E := univ.filter fun e ↦ ¬ (H (src e) ↔ H (dst e)) with hC
  set t := cutEnd src dst H with ht
  set N : ℝ := ∏ e, if ¬ (H (src e) ↔ H (dst e)) then K (g (t e)) (g' (t e)) else 1 with hN
  set c : (E → X) → ℂ := fun u ↦
    ((cutRoot κ src dst H g u * cutRoot κ src dst H g' u : ℝ) : ℂ) with hc
  set z : E → ℂ := fun e ↦ χ (g (t e)) * χ (g' (t e)) with hz
  have hmem : ∀ e, e ∈ C ↔ ¬ (H (src e) ↔ H (dst e)) := fun e ↦ by simp [hC]
  have hz1 : ∀ e, z e * conj (z e) = 1 := fun e ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp [hK.norm_phase]
  have hζ1 : ∀ x, ζ x * conj (ζ x) = Λ := fun x ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hK.norm_mid]
  have hK1 : ∀ x y, ∫ u, ((κ x u * κ y u : ℝ) : ℂ) ∂μ = K x y := fun x y ↦ by
    rw [integral_complex_ofReal, hK.factor]
  have hK2 : ∀ x y, ∫ u, ((κ x u * κ y u : ℝ) : ℂ) * conj (ζ u) ∂μ =
      conj (χ x * χ y) * K x y := fun x y ↦ by
    have h1 := congrArg conj (hK.mean_mid x y)
    rw [← integral_conj] at h1
    simpa only [map_mul, Complex.conj_ofReal] using h1
  -- the moments
  have m0 : ∫ u, c u ∂Measure.pi (fun _ : E ↦ μ) = N := by
    have h := integral_cut_prod (μ := μ) (K := K) (κ := κ) src dst H g g' (φ := fun _ ↦ 1)
      (m := fun _ ↦ 1)
      (fun _ _ ↦ ⟨rfl, rfl⟩) fun e _ ↦ by simp only [Pi.one_apply, mul_one, one_mul]; exact hK1 _ _
    simp only [Pi.one_apply, prod_const_one, mul_one, one_mul] at h
    exact h
  have m1 : ∀ v ∈ C, ∫ u, c u * ζ (u v) ∂Measure.pi (fun _ : E ↦ μ) = z v * N := fun v hv ↦ by
    have h := integral_cut_prod (μ := μ) (K := K) (κ := κ) src dst H g g'
      (φ := fun e x ↦ if e = v then ζ x else 1) (m := fun e ↦ if e = v then z e else 1)
      (fun e he ↦ by
        have hev : e ≠ v := fun h ↦ (hmem v).1 hv (h ▸ he)
        simp only [hev, ite_false, and_true]
        rfl) fun e _ ↦ by
          split_ifs
          · exact hK.mean_mid _ _
          · simp only [mul_one, one_mul]; exact hK1 _ _
    simp only [prod_ite_eq', mem_univ, ite_true] at h
    exact h
  have m2 : ∀ v ∈ C, ∫ u, c u * conj (ζ (u v)) ∂Measure.pi (fun _ : E ↦ μ) = conj (z v) * N :=
    fun v hv ↦ by
      have h1 := congrArg conj (m1 v hv)
      rw [← integral_conj] at h1
      simpa only [hc, map_mul, Complex.conj_ofReal] using h1
  have m3 : ∀ v ∈ C, ∀ w ∈ C, ∫ u, c u * (ζ (u v) * conj (ζ (u w)))
      ∂Measure.pi (fun _ : E ↦ μ) = (z v * conj (z w) + if v = w then (Λ - 1 : ℂ) else 0) * N :=
    fun v hv w hw ↦ by
      by_cases hvw : v = w
      · subst hvw
        simp only [hζ1, hz1, ite_true]
        rw [integral_mul_const, m0]
        ring
      · have h := integral_cut_prod (μ := μ) (K := K) (κ := κ) src dst H g g'
          (φ := fun e x ↦ (if e = v then ζ x else 1) * if e = w then conj (ζ x) else 1)
          (m := fun e ↦ (if e = v then z e else 1) * if e = w then conj (z e) else 1)
          (fun e he ↦ by
            have hev : e ≠ v := fun h ↦ (hmem v).1 hv (h ▸ he)
            have hew : e ≠ w := fun h ↦ (hmem w).1 hw (h ▸ he)
            simp only [hev, hew, ite_false, mul_one, and_true]
            rfl) fun e _ ↦ by
              by_cases h1 : e = v
              · have h2 : e ≠ w := fun h ↦ hvw (h1.symm.trans h)
                simp only [h1, hvw, ite_true, ite_false, mul_one]
                exact hK.mean_mid _ _
              · by_cases h2 : e = w
                · simp only [h2, Ne.symm hvw, ite_true, ite_false, one_mul]
                  exact hK2 _ _
                · simp only [h1, h2, ite_false, mul_one, one_mul]
                  exact hK1 _ _
        simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
        simp only [hvw, ite_false, add_zero]
        exact h
  -- integrability
  have hcm : Measurable c := by
    have h1 := hK.measurable_cutRoot src dst H
    exact Complex.measurable_ofReal.comp ((h1.comp (measurable_const.prodMk measurable_id)).mul
      (h1.comp (measurable_const.prodMk measurable_id)))
  obtain ⟨B, hB0, hB⟩ := hK.bounded_cutRoot src dst H
  have hint : ∀ {f : (E → X) → ℂ} {A : ℝ}, Measurable f → (∀ u, ‖f u‖ ≤ A) →
      Integrable (fun u ↦ c u * f u) (Measure.pi fun _ : E ↦ μ) := fun {f A} hf hA ↦ by
    refine Integrable.of_bound (C := B * B * A) (hcm.mul hf).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [norm_mul, hc, Complex.norm_real, norm_mul]
    exact mul_le_mul (mul_le_mul (hB _ _) (hB _ _) (norm_nonneg _) hB0) (hA u) (norm_nonneg _)
      (by positivity)
  have hζm : ∀ e, Measurable fun u : E → X ↦ ζ (u e) := fun e ↦
    hK.measurable_mid.comp (measurable_pi_apply e)
  have hζcm : ∀ e, Measurable fun u : E → X ↦ conj (ζ (u e)) := fun e ↦
    Complex.continuous_conj.measurable.comp (hζm e)
  have hζb : ∀ x, ‖ζ x‖ ≤ √Λ := fun x ↦ Real.le_sqrt_of_sq_le (hK.norm_mid x).le
  have hexp : ∀ u, c u * ((P + ∑ e ∈ C, α e * ζ (u e)) * (Q + ∑ e ∈ C, β e * conj (ζ (u e)))) =
      P * Q * c u + ∑ v ∈ C, α v * Q * (c u * ζ (u v)) +
        ∑ w ∈ C, P * β w * (c u * conj (ζ (u w))) +
        ∑ v ∈ C, ∑ w ∈ C, α v * β w * (c u * (ζ (u v) * conj (ζ (u w)))) := fun u ↦ by
    have e1 : ∑ v ∈ C, α v * Q * (c u * ζ (u v)) = c u * Q * ∑ v ∈ C, α v * ζ (u v) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    have e2 : ∑ w ∈ C, P * β w * (c u * conj (ζ (u w))) =
        c u * P * ∑ w ∈ C, β w * conj (ζ (u w)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    have e3 : ∑ v ∈ C, ∑ w ∈ C, α v * β w * (c u * (ζ (u v) * conj (ζ (u w)))) =
        c u * ((∑ v ∈ C, α v * ζ (u v)) * ∑ w ∈ C, β w * conj (ζ (u w))) := by
      rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [e1, e2, e3]
    ring
  have i0 : Integrable (fun u ↦ P * Q * c u) (Measure.pi fun _ : E ↦ μ) := by
    have h := (hint (f := fun _ ↦ 1) (A := 1) measurable_const fun _ ↦ by simp).const_mul (P * Q)
    simpa only [mul_one] using h
  have i1 : ∀ v ∈ C, Integrable (fun u ↦ α v * Q * (c u * ζ (u v)))
      (Measure.pi fun _ : E ↦ μ) := fun v _ ↦ (hint (hζm v) fun u ↦ hζb _).const_mul _
  have i2 : ∀ v ∈ C, Integrable (fun u ↦ P * β v * (c u * conj (ζ (u v))))
      (Measure.pi fun _ : E ↦ μ) := fun v _ ↦
    (hint (hζcm v) fun u ↦ (RCLike.norm_conj _).trans_le (hζb _)).const_mul _
  have i3 : ∀ v ∈ C, ∀ w ∈ C, Integrable (fun u ↦ α v * β w * (c u * (ζ (u v) * conj (ζ (u w)))))
      (Measure.pi fun _ : E ↦ μ) := fun v _ w _ ↦
    (hint (A := √Λ * √Λ) ((hζm v).mul (hζcm w)) fun u ↦ by
      change ‖ζ (u v) * conj (ζ (u w))‖ ≤ _
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hζb _) (hζb _) (norm_nonneg _) (Real.sqrt_nonneg _)).const_mul _
  change ∫ u, c u * ((P + ∑ e ∈ C, α e * ζ (u e)) * (Q + ∑ e ∈ C, β e * conj (ζ (u e))))
    ∂Measure.pi (fun _ : E ↦ μ) = ((P + ∑ e ∈ C, α e * z e) * (Q + ∑ e ∈ C, β e * conj (z e)) +
      (Λ - 1) * ∑ e ∈ C, α e * β e) * (N : ℂ)
  simp only [hexp]
  have i01 : Integrable (fun u ↦ P * Q * c u + ∑ v ∈ C, α v * Q * (c u * ζ (u v)))
      (Measure.pi fun _ : E ↦ μ) := i0.add (integrable_finsetSum _ i1)
  have i02 : Integrable (fun u ↦ P * Q * c u + ∑ v ∈ C, α v * Q * (c u * ζ (u v)) +
      ∑ w ∈ C, P * β w * (c u * conj (ζ (u w)))) (Measure.pi fun _ : E ↦ μ) :=
    i01.add (integrable_finsetSum _ i2)
  rw [integral_add i02 (integrable_finsetSum _ fun v hv ↦ integrable_finsetSum _ (i3 v hv)),
    integral_add i01 (integrable_finsetSum _ i2),
    integral_add i0 (integrable_finsetSum _ i1), integral_finsetSum _ i1, integral_finsetSum _ i2,
    integral_finsetSum _ fun v hv ↦ integrable_finsetSum _ (i3 v hv), integral_const_mul, m0]
  have e1 : ∑ v ∈ C, ∫ u, α v * Q * (c u * ζ (u v)) ∂Measure.pi (fun _ : E ↦ μ) =
      Q * (∑ v ∈ C, α v * z v) * N := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun v hv ↦ by rw [integral_const_mul, m1 v hv]; ring
  have e2 : ∑ v ∈ C, ∫ u, P * β v * (c u * conj (ζ (u v))) ∂Measure.pi (fun _ : E ↦ μ) =
      P * (∑ v ∈ C, β v * conj (z v)) * N := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun v hv ↦ by rw [integral_const_mul, m2 v hv]; ring
  have e3 : ∑ v ∈ C, ∫ u, ∑ w ∈ C, α v * β w * (c u * (ζ (u v) * conj (ζ (u w))))
      ∂Measure.pi (fun _ : E ↦ μ) =
      ((∑ v ∈ C, α v * z v) * (∑ v ∈ C, β v * conj (z v)) +
        (Λ - 1) * ∑ v ∈ C, α v * β v) * N := by
    rw [sum_mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun v hv ↦ ?_
    rw [integral_finsetSum _ (i3 v hv)]
    have h4 : ∀ w ∈ C, ∫ u, α v * β w * (c u * (ζ (u v) * conj (ζ (u w))))
        ∂Measure.pi (fun _ : E ↦ μ) = α v * z v * (β w * conj (z w)) * N +
          if v = w then (Λ - 1 : ℂ) * (α v * β w) * N else 0 := fun w hw ↦ by
      rw [integral_const_mul, m3 v hv w hw]
      split_ifs <;> ring
    rw [sum_congr rfl h4, sum_add_distrib, sum_ite_eq, ite_eq_left hv, ← sum_mul]
    ring
  rw [e1, e2, e3]
  ring

end IsPhaseKernel

/-! ### The gradients -/

section Gradient

variable (χ) (src dst : E → V) (R : Equiv.Perm V) (H : V → Prop)

/-- `Σ_e (h_x - h_y) (χ(g_x) - χ(g_y))` over the links. -/
def gradSum (h : V → ℝ) (g : V → X) : ℂ :=
  ∑ e, ((h (src e) - h (dst e) : ℝ) : ℂ) * (χ (g (src e)) - χ (g (dst e)))

open scoped Classical in
/-- The part of the links in `H`. -/
def gradHalf (h : V → ℝ) (g : V → X) : ℂ :=
  ∑ e with H (src e) ∧ H (dst e), ((h (src e) - h (dst e) : ℝ) : ℂ) *
    (χ (g (src e)) - χ (g (dst e)))

/-- The gradient on a cut link. -/
def cutGrad (h : V → ℝ) (e : E) : ℝ := h (cutEnd src dst H e) - h (R (cutEnd src dst H e))

open scoped Classical in
/-- The part of the cut links. -/
def gradCut (h : V → ℝ) (g : V → X) : ℂ :=
  ∑ e with ¬ (H (src e) ↔ H (dst e)), (cutGrad src dst R H h e : ℂ) *
    (χ (g (cutEnd src dst H e)) - χ (g (R (cutEnd src dst H e))))

variable {χ src dst R H} {ρ : Equiv.Perm E}

omit [Fintype V] [Fintype E] in
theorem IsLinkReflection.cut_ends (hR : IsLinkReflection src dst R ρ H) {e : E}
    (he : ¬ (H (src e) ↔ H (dst e))) :
    (src e = cutEnd src dst H e ∧ dst e = R (cutEnd src dst H e)) ∨
      (dst e = cutEnd src dst H e ∧ src e = R (cutEnd src dst H e)) := by
  have h1 := hR.cross e he
  rw [cutEnd]
  split_ifs
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr ⟨rfl, by rw [h1, hR.involutive]⟩

open scoped Classical in
omit [Fintype V] [MeasurableSpace X] in
theorem IsLinkReflection.gradSum_eq (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ)
    (g : V → X) : gradSum χ src dst h g = gradHalf χ src dst H h g +
      gradHalf χ src dst H (h ∘ R) (g ∘ R) + gradCut χ src dst R H h g := by
  have h1 : gradHalf χ src dst H (h ∘ R) (g ∘ R) = ∑ e with ¬ H (src e) ∧ ¬ H (dst e),
      ((h (src e) - h (dst e) : ℝ) : ℂ) * (χ (g (src e)) - χ (g (dst e))) := by
    rw [gradHalf, sum_filter, sum_filter, ← Equiv.sum_comp ρ]
    refine sum_congr rfl fun e _ ↦ ?_
    rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, hR.exchange, Function.comp_apply, hR.involutive]
    · simp only [h1, h2, hR.exchange, Function.comp_apply, hR.involutive,
        and_comm (a := ¬ H (dst e))]
      refine if_congr Iff.rfl ?_ rfl
      push_cast
      ring
  have h2 : gradCut χ src dst R H h g = ∑ e with ¬ (H (src e) ↔ H (dst e)),
      ((h (src e) - h (dst e) : ℝ) : ℂ) * (χ (g (src e)) - χ (g (dst e))) := by
    refine sum_congr rfl fun e he ↦ ?_
    rw [cutGrad]
    rcases hR.cut_ends (mem_filter.1 he).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h4, ← h3]
    · rw [← h4, ← h3]
      push_cast
      ring
  rw [h1, h2, gradHalf, gradSum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hs : H (src e) <;> by_cases hd : H (dst e) <;> simp [hs, hd]

omit [Fintype V] [MeasurableSpace X] in
theorem IsLinkReflection.gradCut_comp (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ)
    (g : V → X) : gradCut χ src dst R H h (g ∘ R) = -gradCut χ src dst R H h g := by
  rw [gradCut, gradCut, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, hR.involutive]
  ring

end Gradient

open scoped Classical in
/-- **The function that agrees with `h` on `H`** and is invariant under the reflection. -/
def foldFun (R : Equiv.Perm V) (H : V → Prop) (h : V → ℝ) (v : V) : ℝ :=
  if H v then h v else h (R v)

section Fold

variable {src dst : E → V} {R : Equiv.Perm V} {H : V → Prop} {ρ : Equiv.Perm E}

omit [Fintype V] [Fintype E] in
theorem IsLinkReflection.foldFun_comp (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ) :
    foldFun R H h ∘ R = foldFun R H h := by
  funext v
  by_cases hv : H v
  · have h1 : ¬ H (R v) := fun h2 ↦ (hR.exchange v).1 h2 hv
    simp [foldFun, hv, h1, hR.involutive]
  · have h1 : H (R v) := (hR.exchange v).2 hv
    simp [foldFun, hv, h1]

open scoped Classical in
omit [Fintype V] [MeasurableSpace X] in
theorem gradHalf_foldFun (h : V → ℝ) (g : V → X) :
    gradHalf χ src dst H (foldFun R H h) g = gradHalf χ src dst H h g := by
  refine sum_congr rfl fun e he ↦ ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
  simp [foldFun, h1, h2]

omit [Fintype V] [MeasurableSpace X] in
theorem IsLinkReflection.gradSum_foldFun (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ)
    (g : V → X) : gradSum χ src dst (foldFun R H h) g =
      gradHalf χ src dst H h g + gradHalf χ src dst H h (g ∘ R) := by
  have h1 : gradCut χ src dst R H (foldFun R H h) g = 0 := by
    refine sum_eq_zero fun e _ ↦ ?_
    have h2 := congrFun (hR.foldFun_comp h) (cutEnd src dst H e)
    rw [Function.comp_apply] at h2
    rw [cutGrad, h2, sub_self, Complex.ofReal_zero, zero_mul]
  rw [hR.gradSum_eq, h1, add_zero, hR.foldFun_comp, gradHalf_foldFun, gradHalf_foldFun]

/-- **The identity for the square completed on the cut links.** -/
theorem sq_norm_identity (P P' Q Q' C : ℂ) :
    ‖P + P'‖ ^ 2 + ‖Q + Q'‖ ^ 2 - 2 * ‖P + Q' + C‖ ^ 2 +
      (‖P' + P‖ ^ 2 + ‖Q' + Q‖ ^ 2 - 2 * ‖P' + Q + -C‖ ^ 2) =
      4 * ((P - Q + C) * conj (P' - Q' - C)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im]
  ring

end Fold

/-! ### Bounded measurable functions -/

/-- A bounded measurable function. -/
structure IsBddMeas {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop where
  measurable : Measurable f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C

namespace IsBddMeas

variable {α : Type*} [MeasurableSpace α] {f f' : α → ℂ}

theorem const (c : ℂ) : IsBddMeas fun _ : α ↦ c := ⟨measurable_const, ‖c‖, fun _ ↦ le_rfl⟩

theorem add (hf : IsBddMeas f) (hf' : IsBddMeas f') : IsBddMeas fun x ↦ f x + f' x := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨C', hC'⟩ := hf'.bounded
  exact ⟨hf.measurable.add hf'.measurable, C + C', fun x ↦
    (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem mul (hf : IsBddMeas f) (hf' : IsBddMeas f') : IsBddMeas fun x ↦ f x * f' x := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨C', hC'⟩ := hf'.bounded
  exact ⟨hf.measurable.mul hf'.measurable, C * C', fun x ↦ (norm_mul _ _).trans_le
    (mul_le_mul (hC x) (hC' x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩

theorem neg (hf : IsBddMeas f) : IsBddMeas fun x ↦ -f x := by
  have h := (const (-1)).mul hf
  simpa only [neg_one_mul] using h

theorem sub (hf : IsBddMeas f) (hf' : IsBddMeas f') : IsBddMeas fun x ↦ f x - f' x := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

theorem star (hf : IsBddMeas f) : IsBddMeas fun x ↦ starRingEnd ℂ (f x) := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact ⟨Complex.continuous_conj.measurable.comp hf.measurable, C, fun x ↦
    (RCLike.norm_conj _).trans_le (hC x)⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i, IsBddMeas (f i)) :
    IsBddMeas fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

theorem comp (hf : IsBddMeas f) {γ : Type*} [MeasurableSpace γ] {φ : γ → α} (hφ : Measurable φ) :
    IsBddMeas fun x ↦ f (φ x) := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact ⟨hf.measurable.comp hφ, C, fun x ↦ hC _⟩

theorem integrable (hf : IsBddMeas f) (ν : Measure α) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (.of_forall hC)

/-- The real form of the squares. -/
theorem integrable_sq (hf : IsBddMeas f) {W : α → ℝ} (hW : IsBddMeas fun x ↦ (W x : ℂ))
    (ν : Measure α) [IsFiniteMeasure ν] : Integrable (fun x ↦ W x * ‖f x‖ ^ 2) ν := by
  have h := ((hW.mul (hf.mul hf.star)).integrable ν).re
  refine h.congr (.of_forall fun x ↦ ?_)
  change ((W x : ℂ) * (f x * starRingEnd ℂ (f x))).re = _
  rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end IsBddMeas

namespace IsPhaseKernel

variable (hK : IsPhaseKernel μ K κ χ ζ Λ) {src dst : E → V} {R : Equiv.Perm V}
  {ρ : Equiv.Perm E} {H : V → Prop}

include hK

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem isBddMeas_phase (v : V) : IsBddMeas fun g : V → X ↦ χ (g v) :=
  ⟨hK.measurable_phase.comp (measurable_pi_apply v), 1, fun _ ↦ (hK.norm_phase _).le⟩

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem isBddMeas_gradHalf (h : V → ℝ) : IsBddMeas (gradHalf χ src dst H h) :=
  .sum _ fun _ ↦ (IsBddMeas.const _).mul ((hK.isBddMeas_phase _).sub (hK.isBddMeas_phase _))

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem isBddMeas_gradSum (h : V → ℝ) : IsBddMeas (gradSum χ src dst h) :=
  .sum _ fun _ ↦ (IsBddMeas.const _).mul ((hK.isBddMeas_phase _).sub (hK.isBddMeas_phase _))

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem isBddMeas_gradCut (h : V → ℝ) : IsBddMeas (gradCut χ src dst R H h) :=
  .sum _ fun _ ↦ (IsBddMeas.const _).mul ((hK.isBddMeas_phase _).sub (hK.isBddMeas_phase _))

omit [Fintype V] in
theorem isBddMeas_kernelWeight (src dst : E → V) :
    IsBddMeas fun g : V → X ↦ (kernelWeight K src dst g : ℂ) := by
  classical
  obtain ⟨C, hC⟩ := hK.bounded_kernel
  refine ⟨Complex.measurable_ofReal.comp (hK.measurable_kernelWeight src dst),
    ∏ _e : E, C, fun g ↦ ?_⟩
  rw [Complex.norm_real, kernelWeight, norm_prod]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ hC _ _

omit [IsProbabilityMeasure μ] [Fintype V] in
/-- The weight is invariant under the reflection. -/
theorem kernelWeight_comp (hR : IsLinkReflection src dst R ρ H) (g : V → X) :
    kernelWeight K src dst (g ∘ R) = kernelWeight K src dst g := by
  rw [kernelWeight, kernelWeight, ← Equiv.prod_comp ρ]
  refine prod_congr rfl fun e _ ↦ ?_
  rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, Function.comp_apply, Function.comp_apply, hR.involutive, hR.involutive]
  · rw [h1, h2, Function.comp_apply, Function.comp_apply, hR.involutive, hR.involutive, hK.symm]

open scoped Classical in
/-- **The square completed on the cut links.** -/
theorem integral_square_nonneg (hR : IsLinkReflection src dst R ρ H) (hΛ : 1 ≤ Λ) (h : V → ℝ) :
    0 ≤ ∫ g, kernelWeight K src dst g *
      (((gradHalf χ src dst H h g - gradHalf χ src dst H (h ∘ R) g + gradCut χ src dst R H h g) *
        conj (gradHalf χ src dst H h (g ∘ R) - gradHalf χ src dst H (h ∘ R) (g ∘ R) -
          gradCut χ src dst R H h g)).re +
        (Λ - 1) * ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2)
      ∂Measure.pi (fun _ : V ↦ μ) := by
  set P := gradHalf χ src dst H h with hP
  set Q := gradHalf χ src dst H (h ∘ R) with hQ
  set C : Finset E := univ.filter fun e ↦ ¬ (H (src e) ↔ H (dst e)) with hC
  set t := cutEnd src dst H with ht
  set δ := cutGrad src dst R H h with hδ
  have hmem : ∀ e ∈ C, H (t e) := fun e he ↦ by
    have he' := (mem_filter.1 he).2
    rw [ht, cutEnd]
    split_ifs with hs
    · exact hs
    · by_contra hd
      exact he' (by simp [hs, hd])
  have hRm : Measurable fun g : V → X ↦ g ∘ R :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (R x)
  set F : (E → X) → (V → X) → ℂ := fun u g ↦ (P g - Q g + ∑ e ∈ C, (δ e : ℂ) * χ (g (t e))) +
    ∑ e ∈ C, (-(δ e : ℂ) * conj (χ (g (t e)))) * ζ (u e) with hF
  have hζ : ∀ e, IsBddMeas fun u : E → X ↦ ζ (u e) := fun e ↦
    ⟨hK.measurable_mid.comp (measurable_pi_apply e), √Λ, fun u ↦
      Real.le_sqrt_of_sq_le (hK.norm_mid _).le⟩
  have hFb : IsBddMeas fun p : (V → X) × (E → X) ↦ F p.2 p.1 :=
    ((((hK.isBddMeas_gradHalf h).sub (hK.isBddMeas_gradHalf (h ∘ R))).add
      (.sum _ fun e ↦ (IsBddMeas.const _).mul (hK.isBddMeas_phase _))).comp measurable_fst).add
      (.sum _ fun e ↦ ((IsBddMeas.const _).mul
        ((hK.isBddMeas_phase _).star.comp measurable_fst)).mul ((hζ e).comp measurable_snd))
  have hloc : ∀ u g g', (∀ x, H x → g x = g' x) → F u g = F u g' := fun u g g' hg ↦ by
    have h1 : ∀ h : V → ℝ, gradHalf χ src dst H h g = gradHalf χ src dst H h g' := fun h ↦
      sum_congr rfl fun e he ↦ by
        obtain ⟨h2, h3⟩ := (mem_filter.1 he).2
        rw [hg _ h2, hg _ h3]
    simp only [hF, hP, hQ, h1]
    congr 1
    · congr 1
      exact sum_congr rfl fun e he ↦ by rw [hg _ (hmem e he)]
    · exact sum_congr rfl fun e he ↦ by rw [hg _ (hmem e he)]
  obtain ⟨B, hB⟩ := hFb.bounded
  obtain ⟨r, hr, hI⟩ := hK.reflection_square hR hFb.measurable ⟨B, fun u g ↦ hB (g, u)⟩ hloc
  -- the integral over the variables of the cut links
  set Θ : (V → X) → ℂ := fun g ↦ (P g - Q g + gradCut χ src dst R H h g) *
      conj (P (g ∘ R) - Q (g ∘ R) - gradCut χ src dst R H h g) +
    (Λ - 1) * ∑ e ∈ C, (δ e : ℂ) ^ 2 * (conj (χ (g (t e))) * χ (g (R (t e)))) with hΘ
  have hin : ∀ g, ∫ u, ((halfWeight K src dst H g * halfWeight K src dst H (g ∘ R) *
        (cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u) : ℝ) : ℂ) *
      (F u g * conj (F u (g ∘ R))) ∂Measure.pi (fun _ : E ↦ μ) =
      (kernelWeight K src dst g : ℂ) * Θ g := fun g ↦ by
    have h1 := hK.integral_cut_linear src dst H g (g ∘ R)
      (P g - Q g + ∑ e ∈ C, (δ e : ℂ) * χ (g (t e)))
      (conj (P (g ∘ R) - Q (g ∘ R)) + ∑ e ∈ C, (δ e : ℂ) * conj (χ (g (R (t e)))))
      (fun e ↦ -(δ e : ℂ) * conj (χ (g (t e)))) (fun e ↦ -(δ e : ℂ) * χ (g (R (t e))))
    have h2 : ∀ u, ((halfWeight K src dst H g * halfWeight K src dst H (g ∘ R) *
        (cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u) : ℝ) : ℂ) *
        (F u g * conj (F u (g ∘ R))) =
        ((halfWeight K src dst H g * halfWeight K src dst H (g ∘ R) : ℝ) : ℂ) *
        (((cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u : ℝ) : ℂ) *
          ((P g - Q g + ∑ e ∈ C, (δ e : ℂ) * χ (g (t e)) +
            ∑ e ∈ C, (-(δ e : ℂ) * conj (χ (g (t e)))) * ζ (u e)) *
          (conj (P (g ∘ R) - Q (g ∘ R)) + ∑ e ∈ C, (δ e : ℂ) * conj (χ (g (R (t e)))) +
            ∑ e ∈ C, (-(δ e : ℂ) * χ (g (R (t e)))) * conj (ζ (u e))))) := fun u ↦ by
      simp only [hF, map_add, map_sum, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj,
        Function.comp_apply]
      push_cast
      ring
    simp only [h2]
    rw [integral_const_mul]
    refine (congrArg _ h1).trans ?_
    have hz : ∀ v, χ (g v) * conj (χ (g v)) = 1 := fun v ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hK.norm_phase]
      simp
    have e1 : ∑ e ∈ C, -(δ e : ℂ) * conj (χ (g (t e))) * (χ (g (t e)) * χ ((g ∘ R) (t e))) =
        -∑ e ∈ C, (δ e : ℂ) * χ (g (R (t e))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Function.comp_apply]
      linear_combination (-(δ e : ℂ) * χ (g (R (t e)))) * hz (t e)
    have e2 : ∑ e ∈ C, -(δ e : ℂ) * χ (g (R (t e))) *
        conj (χ (g (t e)) * χ ((g ∘ R) (t e))) = -∑ e ∈ C, (δ e : ℂ) * conj (χ (g (t e))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Function.comp_apply, map_mul]
      linear_combination (-(δ e : ℂ) * conj (χ (g (t e)))) * hz (R (t e))
    have e3 : ∑ e ∈ C, -(δ e : ℂ) * conj (χ (g (t e))) * (-(δ e : ℂ) * χ (g (R (t e)))) =
        ∑ e ∈ C, (δ e : ℂ) ^ 2 * (conj (χ (g (t e))) * χ (g (R (t e)))) :=
      sum_congr rfl fun e _ ↦ by ring
    have e4 : gradCut χ src dst R H h g = ∑ e ∈ C, (δ e : ℂ) * χ (g (t e)) -
        ∑ e ∈ C, (δ e : ℂ) * χ (g (R (t e))) := by
      rw [gradCut, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ mul_sub _ _ _
    have e5 : conj (gradCut χ src dst R H h g) = ∑ e ∈ C, (δ e : ℂ) * conj (χ (g (t e))) -
        ∑ e ∈ C, (δ e : ℂ) * conj (χ (g (R (t e)))) := by
      rw [e4, map_sub, map_sum, map_sum]
      simp only [map_mul, Complex.conj_ofReal]
    have e6 : (kernelWeight K src dst g : ℂ) = ((halfWeight K src dst H g *
        halfWeight K src dst H (g ∘ R) : ℝ) : ℂ) * ((∏ e, if ¬ (H (src e) ↔ H (dst e)) then
          K (g (t e)) ((g ∘ R) (t e)) else 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hK.kernelWeight_eq hR]
      rfl
    rw [e6, hΘ]
    dsimp only
    rw [show conj (P (g ∘ R) - Q (g ∘ R) - gradCut χ src dst R H h g) =
      conj (P (g ∘ R) - Q (g ∘ R)) - conj (gradCut χ src dst R H h g) from map_sub _ _ _, e5, e4]
    change _ * (((_ + ∑ e ∈ C, _ * _) * (_ + ∑ e ∈ C, _ * _) + _ * ∑ e ∈ C, _ * _) * _) = _
    rw [e1, e2, e3]
    ring
  simp only [hin] at hI
  have hW := hK.isBddMeas_kernelWeight src dst
  have hg : IsBddMeas (gradCut χ src dst R H h) := hK.isBddMeas_gradCut h
  have hPQ := (hK.isBddMeas_gradHalf (src := src) (dst := dst) (H := H) h).sub
    (hK.isBddMeas_gradHalf (src := src) (dst := dst) (H := H) (h ∘ R))
  have hD : IsBddMeas fun g ↦ (P g - Q g + gradCut χ src dst R H h g) *
      conj (P (g ∘ R) - Q (g ∘ R) - gradCut χ src dst R H h g) :=
    (hPQ.add hg).mul ((hPQ.comp hRm).sub hg).star
  have hΘb : IsBddMeas Θ := hD.add ((IsBddMeas.const _).mul (.sum _ fun e ↦
    (IsBddMeas.const _).mul ((hK.isBddMeas_phase _).star.mul (hK.isBddMeas_phase _))))
  have h1 : ∫ g, ((kernelWeight K src dst g : ℂ) * Θ g).re ∂Measure.pi (fun _ : V ↦ μ) = r := by
    have h2 := integral_re ((hW.mul hΘb).integrable (Measure.pi fun _ : V ↦ μ))
    refine h2.trans ?_
    rw [hI]
    exact Complex.ofReal_re r
  rw [← h1] at hr
  refine hr.trans (integral_mono ((hW.mul hΘb).integrable _).re ?_ fun g ↦ ?_)
  · have h2 := ((hW.mul (hD.add
      (IsBddMeas.const (((Λ - 1) * ∑ e ∈ C, δ e ^ 2 : ℝ) : ℂ)))).integrable
      (Measure.pi fun _ : V ↦ μ)).re
    refine h2.congr (.of_forall fun g ↦ ?_)
    change ((kernelWeight K src dst g : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  · dsimp only
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hK.kernelWeight_nonneg src dst g)
    rw [hΘ]
    dsimp only
    rw [Complex.add_re]
    refine add_le_add_right ?_ _
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul, Complex.re_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ ?_) (sub_nonneg.2 hΛ)
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    refine mul_le_of_le_one_right (sq_nonneg _) ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj, hK.norm_phase, hK.norm_phase, one_mul]

open scoped Classical in
/-- **One reflection.** The mean square of the gradient sum of `h` is at most the mean of those of
the two functions that are folded, up to the cut links. -/
theorem integral_sq_gradSum_le (hR : IsLinkReflection src dst R ρ H) (hΛ : 1 ≤ Λ) (h : V → ℝ) :
    2 * ∫ g, kernelWeight K src dst g * ‖gradSum χ src dst h g‖ ^ 2
        ∂Measure.pi (fun _ : V ↦ μ) ≤
      ∫ g, kernelWeight K src dst g * ‖gradSum χ src dst (foldFun R H h) g‖ ^ 2
          ∂Measure.pi (fun _ : V ↦ μ) +
        ∫ g, kernelWeight K src dst g * ‖gradSum χ src dst (foldFun R H (h ∘ R)) g‖ ^ 2
          ∂Measure.pi (fun _ : V ↦ μ) +
        2 * ((Λ - 1) * ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2) *
          ∫ g, kernelWeight K src dst g ∂Measure.pi (fun _ : V ↦ μ) := by
  set π := Measure.pi fun _ : V ↦ μ with hπ
  set W := kernelWeight K src dst with hW0
  set A := gradSum χ src dst h
  set A₁ := gradSum χ src dst (foldFun R H h) with hA₁
  set A₂ := gradSum χ src dst (foldFun R H (h ∘ R)) with hA₂
  set S := (Λ - 1) * ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2 with hS
  have hW := hK.isBddMeas_kernelWeight src dst
  have i0 := (hK.isBddMeas_gradSum (src := src) (dst := dst) h).integrable_sq hW π
  have i1 := (hK.isBddMeas_gradSum (src := src) (dst := dst) (foldFun R H h)).integrable_sq hW π
  have i2 := (hK.isBddMeas_gradSum (src := src) (dst := dst)
    (foldFun R H (h ∘ R))).integrable_sq hW π
  have iW : Integrable W π := (hW.integrable π).re
  set Φ : (V → X) → ℝ := fun g ↦ ‖A₁ g‖ ^ 2 + ‖A₂ g‖ ^ 2 - 2 * ‖A g‖ ^ 2 with hΦ
  have hWΦ : ∀ g, W g * Φ g = W g * ‖A₁ g‖ ^ 2 + W g * ‖A₂ g‖ ^ 2 - 2 * (W g * ‖A g‖ ^ 2) :=
    fun g ↦ by rw [hΦ]; ring
  have iΦ : Integrable (fun g ↦ W g * Φ g) π := by
    simp only [hWΦ]
    exact (i1.add i2).sub (i0.const_mul 2)
  have h1 : ∫ g, W g * Φ g ∂π = ∫ g, W g * ‖A₁ g‖ ^ 2 ∂π + ∫ g, W g * ‖A₂ g‖ ^ 2 ∂π -
      2 * ∫ g, W g * ‖A g‖ ^ 2 ∂π := by
    have i12 : Integrable (fun g ↦ W g * ‖A₁ g‖ ^ 2 + W g * ‖A₂ g‖ ^ 2) π := i1.add i2
    simp only [hWΦ]
    rw [integral_sub i12 (i0.const_mul 2), integral_add i1 i2, integral_const_mul]
  -- the reflected integral
  have hRmp : MeasurePreserving (fun g : V → X ↦ g ∘ R) π π := by
    have h2 := measurePreserving_piCongrLeft (fun _ : V ↦ μ) R.symm
    have h3 : (fun g : V → X ↦ g ∘ R) = MeasurableEquiv.piCongrLeft (fun _ : V ↦ X) R.symm := by
      funext g x
      have h4 := Equiv.piCongrLeft_apply_apply (fun _ : V ↦ X) R.symm g (R x)
      rw [Equiv.symm_apply_apply] at h4
      exact h4.symm
    rw [h3]
    exact h2
  have iΦR : Integrable (fun g ↦ W g * Φ (g ∘ R)) π := by
    have h2 := hRmp.integrable_comp_of_integrable iΦ
    refine h2.congr (.of_forall fun g ↦ ?_)
    change W (g ∘ R) * Φ (g ∘ R) = _
    rw [hW0, hK.kernelWeight_comp hR]
  have h2 : ∫ g, W g * Φ (g ∘ R) ∂π = ∫ g, W g * Φ g ∂π := by
    have h3 := integral_comp_perm (μ := μ) R fun g : V → X ↦ ((W g * Φ g : ℝ) : ℂ)
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h3
    rw [← h3]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [hW0, hK.kernelWeight_comp hR]
  have h3 := hK.integral_square_nonneg hR hΛ h
  have h4 : ∀ g, W g * Φ g + W g * Φ (g ∘ R) + 4 * S * W g = 4 * (W g *
      (((gradHalf χ src dst H h g - gradHalf χ src dst H (h ∘ R) g + gradCut χ src dst R H h g) *
        conj (gradHalf χ src dst H h (g ∘ R) - gradHalf χ src dst H (h ∘ R) (g ∘ R) -
          gradCut χ src dst R H h g)).re + S)) := fun g ↦ by
    have hRR : (g ∘ R) ∘ R = g := funext fun x ↦ congrArg g (hR.involutive x)
    have h5 := sq_norm_identity (gradHalf χ src dst H h g) (gradHalf χ src dst H h (g ∘ R))
      (gradHalf χ src dst H (h ∘ R) g) (gradHalf χ src dst H (h ∘ R) (g ∘ R))
      (gradCut χ src dst R H h g)
    have h6 : Φ g + Φ (g ∘ R) = 4 * ((gradHalf χ src dst H h g -
        gradHalf χ src dst H (h ∘ R) g + gradCut χ src dst R H h g) *
        conj (gradHalf χ src dst H h (g ∘ R) - gradHalf χ src dst H (h ∘ R) (g ∘ R) -
          gradCut χ src dst R H h g)).re := by
      refine Eq.trans ?_ h5
      rw [hΦ]
      dsimp only
      rw [hA₁, hA₂, hR.gradSum_foldFun, hR.gradSum_foldFun, hR.gradSum_foldFun,
        hR.gradSum_foldFun, hRR, show A g = _ from hR.gradSum_eq h g,
        show A (g ∘ R) = _ from hR.gradSum_eq h (g ∘ R), hRR, hR.gradCut_comp]
    linear_combination W g * h6
  have h5 : ∫ g, (W g * Φ g + W g * Φ (g ∘ R) + 4 * S * W g) ∂π =
      ∫ g, W g * Φ g ∂π + ∫ g, W g * Φ g ∂π + 4 * S * ∫ g, W g ∂π := by
    have i12 : Integrable (fun g ↦ W g * Φ g + W g * Φ (g ∘ R)) π := iΦ.add iΦR
    rw [integral_add i12 (iW.const_mul _), integral_add iΦ iΦR, h2, integral_const_mul]
  simp only [h4] at h5
  rw [integral_const_mul] at h5
  linarith

end IsPhaseKernel

end LGT

end
