/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HeatPositivity
import LGTLean.Realization.CasimirPartition
import LGTLean.Realization.HeatKernelBounds

/-!
# The heat density of a compact gauge group

For a compact group `G` of matrices let `p_s(u) = K_s(1, u)` be the kernel of `e^{-s E²}`, `s > 0`,
at the identity (`LGT.YangMills.heatDensity`). It is a continuous probability density
(`LGT.YangMills.heatDensity_nonneg`, `LGT.YangMills.integral_heatDensity`), a class function,
invariant under `u ↦ u⁻¹`, largest at the identity, with the semigroup property
`p_{s+t}(x) = ∫ p_s(y) p_t(y⁻¹ x) dy` (`LGT.YangMills.heatDensity_add`), and

* `p_s(1) - p_s(u) ≤ C ‖D(u) - 1‖² / s · p_{s/2}(1)` for `s ≤ 1`
  (`LGT.YangMills.exists_heatDensity_sub_le`);
* `|∫ p_s f| ≤ C_f s` for a representative function `f` with `f(1) = 0`
  (`LGT.YangMills.exists_integral_heatDensity_mul_le`).
-/

open Matrix MeasureTheory ManyBody LGT.RepFunctions
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}

/-- **The heat density** `p_s(u) = K_s(1, u)`, the kernel of `e^{-s E²}` at the identity. -/
def heatDensity (b : Module.Basis κ ℂ (Space D)) (hfin : ∀ r, {k | ev k ≤ r}.Finite) (s : ℝ)
    (u : G) : ℝ :=
  (limitKernel b hfin (fun x ↦ Real.exp (-(s * x))) 1 u).re

theorem exp_weight_nonneg (s : ℝ) : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)
  (hfin : ∀ r, {k | ev k ≤ r}.Finite) (hev0 : ∀ k, 0 ≤ ev k)
  (hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k))) {s : ℝ}

include hb hev hT hsum

theorem continuous_heatDensity (hs : 0 < s) : Continuous (heatDensity b hfin s) := by
  have h1 := (continuous_limitKernel hb hev hT hfin (exp_weight_nonneg s) (hsum s hs)).comp
    ((continuous_const (y := (1 : G))).prodMk continuous_id)
  exact Complex.continuous_re.comp h1

theorem heatDensity_one (hs : 0 < s) :
    heatDensity b hfin s 1 = ∑' k, Real.exp (-(s * ev k)) := by
  rw [heatDensity, limitKernel_self hb hev hT hfin (exp_weight_nonneg s) (hsum s hs),
    Complex.ofReal_re]

theorem heatDensity_le_one (hs : 0 < s) (u : G) :
    heatDensity b hfin s u ≤ heatDensity b hfin s 1 := by
  rw [heatDensity_one hb hev hT hfin hsum hs]
  exact (Complex.re_le_norm _).trans
    (norm_limitKernel_le hb hev hT hfin (exp_weight_nonneg s) (hsum s hs) 1 u)

theorem heatDensity_conj (hs : 0 < s) (g u : G) :
    heatDensity b hfin s (g * u * g⁻¹) = heatDensity b hfin s u := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le
  have h1 := limitKernel_mul_right hb hev hT hfin hw (hsum s hs) g⁻¹ (g * 1) (g * u)
  rw [limitKernel_mul_left hb hev hT hfin hw (hsum s hs), mul_one, mul_inv_cancel] at h1
  rw [heatDensity, h1, heatDensity]

theorem heatDensity_inv (hs : 0 < s) (u : G) :
    heatDensity b hfin s u⁻¹ = heatDensity b hfin s u := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le
  have h1 := limitKernel_mul_left hb hev hT hfin hw (hsum s hs) u 1 u⁻¹
  rw [mul_one, mul_inv_cancel, ← star_limitKernel hb hev hT hfin hw (hsum s hs)] at h1
  rw [heatDensity, ← h1, heatDensity]
  rfl

include hev0 in
/-- The value at the identity decreases with the time. -/
theorem heatDensity_one_anti {t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    heatDensity b hfin t 1 ≤ heatDensity b hfin s 1 := by
  have ht := hs.trans_le hst
  rw [heatDensity_one hb hev hT hfin hsum hs, heatDensity_one hb hev hT hfin hsum ht]
  refine (hsum t ht).tsum_le_tsum (fun k ↦ Real.exp_le_exp.2 ?_) (hsum s hs)
  exact neg_le_neg (mul_le_mul_of_nonneg_right hst (hev0 k))

section Positive

variable [μ.IsOpenPosMeasure] (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)

include hTh hinj hev0

theorem kernel_nonneg (hs : 0 < s) (u v : G) :
    0 ≤ limitKernel b hfin (fun x ↦ Real.exp (-(s * x))) u v :=
  heatKernel_nonneg μ hD hU hTh hinj hT hb hev hev0 hfin hs.le (hsum s hs) u v

/-- **The heat density is nonnegative.** -/
theorem heatDensity_nonneg (hs : 0 < s) (u : G) : 0 ≤ heatDensity b hfin s u :=
  (Complex.nonneg_iff.1 (kernel_nonneg hb hev hT hfin hev0 hsum hTh hinj hs 1 u)).1

theorem kernel_eq (hs : 0 < s) (u v : G) :
    limitKernel b hfin (fun x ↦ Real.exp (-(s * x))) u v = heatDensity b hfin s (u⁻¹ * v) := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le
  have h1 := limitKernel_mul_left hb hev hT hfin hw (hsum s hs) u⁻¹ u v
  rw [inv_mul_cancel] at h1
  have h2 := Complex.nonneg_iff.1 (kernel_nonneg hb hev hT hfin hev0 hsum hTh hinj hs 1 (u⁻¹ * v))
  rw [← h1]
  exact Complex.ext (Complex.ofReal_re _).symm (h2.2.symm.trans (Complex.ofReal_im _).symm)

/-- The mean of a representative function with the heat density. -/
theorem integral_heatDensity_mul (hs : 0 < s) (f : Space D) :
    ∫ u, (heatDensity b hfin s u : ℂ) * f.val u ∂μ =
      (diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val 1 := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le
  refine Eq.trans ?_ (integral_limitKernel_mul hb hev hT hfin hw (hsum s hs) f 1)
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  beta_reduce
  rw [kernel_eq hb hev hT hfin hev0 hsum hTh hinj hs, mul_one,
    heatDensity_inv hb hev hT hfin hsum hs]

/-- **The heat density is a probability density.** -/
theorem integral_heatDensity (hs : 0 < s) : ∫ u, heatDensity b hfin s u ∂μ = 1 := by
  classical
  have h1 := integral_heatDensity_mul hb hev hT hfin hev0 hsum hTh hinj hs
    (algebraMap ℂ (Space D) 1)
  have h2 : diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) (algebraMap ℂ (Space D) 1) =
      algebraMap ℂ (Space D) 1 := by
    refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
    have h3 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
      rw [hev, diagonalEnd_basis]
    have h4 := congrArg (fun f ↦ b.repr f k) (casimir_algebraMap (D := D) T (1 : ℂ))
    have h6 : b.repr (0 : Space D) k = 0 := by rw [LinearEquiv.map_zero, Finsupp.zero_apply]
    beta_reduce at h4
    rw [h3, repr_diagonalEnd, h6] at h4
    rw [repr_diagonalEnd]
    rcases mul_eq_zero.1 h4 with h | h
    · rw [Complex.ofReal_eq_zero.1 h, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
        one_mul]
    · rw [h, mul_zero]
  have h5 : ∀ u : G, (algebraMap ℂ (Space D) 1).val u = 1 := fun u ↦ rfl
  rw [h2] at h1
  simp only [h5, mul_one] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- **The semigroup property**: `p_{s+t}(x) = ∫ p_s(y) p_t(y⁻¹ x) dy`. -/
theorem heatDensity_add {t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : G) :
    heatDensity b hfin (s + t) x =
      ∫ y, heatDensity b hfin s y * heatDensity b hfin t (y⁻¹ * x) ∂μ := by
  have hw : ∀ s x, 0 ≤ Real.exp (-(s * x)) := fun _ _ ↦ (Real.exp_pos _).le
  have he : ∀ x, Real.exp (-(s * x)) * Real.exp (-(t * x)) = Real.exp (-((s + t) * x)) := fun x ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := integral_limitKernel_mul_limitKernel hb hev hT hfin (hw s) (hsum s hs) (hw t)
    (hsum t ht) (by simpa only [he] using hsum (s + t) (add_pos hs ht)) 1 x
  simp only [he, kernel_eq hb hev hT hfin hev0 hsum hTh hinj hs,
    kernel_eq hb hev hT hfin hev0 hsum hTh hinj ht,
    kernel_eq hb hev hT hfin hev0 hsum hTh hinj (add_pos hs ht), inv_one, one_mul,
    ← Complex.ofReal_mul] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1.symm

/-- **The means of a representative function that vanishes at the identity** are at most linear in
the time. -/
theorem exists_integral_heatDensity_mul_le (f : Space D) (hf : f.val 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      ‖∫ u, (heatDensity b hfin s u : ℂ) * f.val u ∂μ‖ ≤ C * s := by
  obtain ⟨C, hC, h⟩ := exists_norm_heat_sub_le b hev0 f 1
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have h1 := h s hs
  rwa [hf, sub_zero, ← integral_heatDensity_mul hb hev hT hfin hev0 hsum hTh hinj hs] at h1

open scoped Matrix.Norms.L2Operator in
/-- **The modulus of continuity of the heat density at the identity.** -/
theorem exists_heatDensity_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → ∀ u,
    heatDensity b hfin s 1 - heatDensity b hfin s u ≤
      C * ‖D u - 1‖ ^ 2 / s * heatDensity b hfin (s / 2) 1 := by
  obtain ⟨C, hC, δ, hδ, h⟩ := exists_limitKernel_sub_le μ hD hU hT hTh
  refine ⟨C ^ 2 + 1 / δ ^ 2, by positivity, fun s hs hs1 u ↦ ?_⟩
  have hh := half_pos hs
  have hP : 0 ≤ heatDensity b hfin (s / 2) 1 :=
    heatDensity_nonneg hb hev hT hfin hev0 hsum hTh hinj hh 1
  have hsplit : (C ^ 2 + 1 / δ ^ 2) * ‖D u - 1‖ ^ 2 / s * heatDensity b hfin (s / 2) 1 =
      C ^ 2 * ‖D u - 1‖ ^ 2 / s * heatDensity b hfin (s / 2) 1 +
        ‖D u - 1‖ ^ 2 / δ ^ 2 / s * heatDensity b hfin (s / 2) 1 := by ring
  rw [hsplit]
  by_cases hu : ‖D u - 1‖ < δ
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h1 := h hb hev hfin (fun x ↦ (Real.exp_pos (-(s * x))).le) (hsum s hs)
      (M := 2 / s * heatDensity b hfin (s / 2) 1) (fun F ↦ ?_) u hu
    · have h2 := heatDensity_inv hb hev hT hfin hsum hs u
      rw [heatDensity] at h2
      rw [h2] at h1
      refine h1.trans_eq ?_
      ring
    · rw [heatDensity_one hb hev hT hfin hsum hh]
      have h3 : ∀ k, Real.exp (-(s * ev k)) * ev k ≤ 2 / s * Real.exp (-(s / 2 * ev k)) := fun k ↦
        by
        have h4 : s / 2 * ev k ≤ Real.exp (s / 2 * ev k) :=
          (by linarith : s / 2 * ev k ≤ s / 2 * ev k + 1).trans (Real.add_one_le_exp _)
        have h5 : Real.exp (-(s * ev k)) =
            Real.exp (-(s / 2 * ev k)) * Real.exp (-(s / 2 * ev k)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h6 : Real.exp (-(s / 2 * ev k)) * (s / 2 * ev k) ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
          exact h4
        calc _ = 2 / s * (Real.exp (-(s / 2 * ev k)) *
              (Real.exp (-(s / 2 * ev k)) * (s / 2 * ev k))) := by
              rw [h5]
              field_simp
          _ ≤ 2 / s * (Real.exp (-(s / 2 * ev k)) * 1) := by gcongr
          _ = _ := by rw [mul_one]
      refine (Finset.sum_le_sum fun k _ ↦ h3 k).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hsum _ hh).sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le)
        (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := heatDensity_nonneg hb hev hT hfin hev0 hsum hTh hinj hs u
    have h2 := heatDensity_one_anti hb hev hT hfin hev0 hsum hh (half_le_self hs.le)
    have h3 : 1 ≤ ‖D u - 1‖ ^ 2 / δ ^ 2 / s := by
      rw [le_div_iff₀ hs, one_mul]
      refine hs1.trans ?_
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hδ.le (not_lt.1 hu) 2
    calc _ ≤ heatDensity b hfin (s / 2) 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left hP h3

end Positive

end YangMills

end LGT
