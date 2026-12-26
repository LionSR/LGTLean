/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.HeatKernel
import LGTLean.Realization.WeightGap

/-!
# The modulus of continuity and the moments of the heat kernel of a compact group

Let `K(u, v)` be the kernel of a function `w ≥ 0` of the Casimir operator `C`
(`LGT.RepFunctions.limitKernel`). By invariance `K(1, g⁻¹) = Σ_k w(ev_k) ⟨b_k, L_g b_k⟩`
(`LGT.RepFunctions.levelKernel_one_inv`), and the electric energy controls the translations near the
identity, so

  `K(1, 1) - Re K(1, g⁻¹) ≤ (C₀ ‖D(g) - 1‖)² / 2 · Σ_k w(ev_k) ev_k`

for `g` near the identity (`LGT.RepFunctions.exists_limitKernel_sub_le`).

For a representative function `f`, `|(e^{-s C} f)(u) - f(u)| ≤ C_f s`
(`LGT.RepFunctions.exists_norm_heat_sub_le`).
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)

include hb hev hT

/-- The kernel in terms of the correlations of the eigenfunctions with their translates. -/
theorem levelKernel_one_inv {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    (g : G) : levelKernel b ev w F 1 g⁻¹ =
      ∑ k ∈ F, (w (ev k) : ℂ) * haarInner μ hD hU (b k) (leftHom D g (b k)) := by
  have h1 : ∀ x, levelKernel b ev w F x (g⁻¹ * x) = levelKernel b ev w F 1 g⁻¹ := fun x ↦ by
    have h := levelKernel_mul_right hb hev hT hF w x 1 g⁻¹
    rwa [one_mul] at h
  have h2 : ∫ x, levelKernel b ev w F x (g⁻¹ * x) ∂μ = levelKernel b ev w F 1 g⁻¹ := by
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul]
  have hi : ∀ k ∈ F, Integrable (fun x ↦ (w (ev k) : ℂ) *
      (star ((b k).val x) * (leftHom D g (b k)).val x)) μ := fun k _ ↦
    (integrable μ hD (conj hU (b k) * leftHom D g (b k))).const_mul _
  rw [← h2]
  refine (integral_finsetSum _ hi).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_const_mul, haarInner_eq]

variable [μ.IsOpenPosMeasure] (hTh : ∀ a, (T a).val.IsHermitian)
  (hfin : ∀ r, {k | ev k ≤ r}.Finite)

variable (μ hD hU) in
omit hb hev in
include hTh in
open scoped Matrix.Norms.L2Operator in
/-- **The modulus of continuity of the kernel at the identity.** -/
theorem exists_limitKernel_sub_le : ∃ C > 0, ∃ δ > 0, ∀ {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ},
    (∀ f f', haarInner μ hD hU f f' = basisInner b f f') →
    (∀ k, casimir T (b k) = (ev k : ℂ) • b k) →
    ∀ (hfin : ∀ r, {k | ev k ≤ r}.Finite) {w : ℝ → ℝ}, (∀ x, 0 ≤ w x) →
    (Summable fun k ↦ w (ev k)) → ∀ {M : ℝ}, (∀ F : Finset κ, ∑ k ∈ F, w (ev k) * ev k ≤ M) →
    ∀ g, ‖D g - 1‖ < δ → (limitKernel b hfin w 1 1).re - (limitKernel b hfin w 1 g⁻¹).re ≤
      (C * ‖D g - 1‖) ^ 2 / 2 * M := by
  obtain ⟨C, hC, δ, hδ, h⟩ := exists_haarInner_le_mul μ hD hU hT hTh
  refine ⟨C, hC, δ, hδ, fun {κ b ev} hb hev hfin {w} hw hs {M} hM g hg ↦ ?_⟩
  have hbo : ∀ k, haarInner μ hD hU (b k) (b k) = 1 := fun k ↦ by
    rw [hb, basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h1 : ∀ m, (levelKernel b ev w (levelSet hfin m) 1 1).re -
      (levelKernel b ev w (levelSet hfin m) 1 g⁻¹).re ≤ (C * ‖D g - 1‖) ^ 2 / 2 * M := fun m ↦ by
    rw [levelKernel_self hb hev hT (levelSet_saturated hfin m), Complex.ofReal_re,
      levelKernel_one_inv hb hev hT (levelSet_saturated hfin m), Complex.re_sum,
      ← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum (g := fun k ↦
      (C * ‖D g - 1‖) ^ 2 / 2 * (w (ev k) * ev k)) fun k _ ↦ ?_) ?_
    · have h2 := h g hg (b k)
      rw [re_haarInner_leftHom_sub, hev, haarInner_smul_right, hbo, mul_one, Complex.ofReal_re,
        Complex.one_re] at h2
      rw [Complex.re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2 (hw (ev k))]
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have h2 := (Complex.continuous_re.tendsto _).comp (tendsto_levelKernel hb hev hT hfin hw hs 1 1)
  have h3 := (Complex.continuous_re.tendsto _).comp
    (tendsto_levelKernel hb hev hT hfin hw hs 1 g⁻¹)
  exact le_of_tendsto' (h2.sub h3) h1

omit hb hev hT hTh [μ.IsOpenPosMeasure] [DecidableEq ι] [Fintype ι] [μ.IsMulLeftInvariant]
  [IsProbabilityMeasure μ] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [TopologicalSpace G] in
/-- **The heat semigroup moves a representative function by at most a multiple of the time.** -/
theorem exists_norm_heat_sub_le (b : Module.Basis κ ℂ (Space D)) (hev0 : ∀ k, 0 ≤ ev k)
    (f : Space D) (u : G) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      ‖(diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val u - f.val u‖ ≤ C * s := by
  classical
  set F := (b.repr f).support with hF
  have h0 : ∀ w : κ → ℂ, (diagonalEnd b w f).val u =
      ∑ k ∈ F, w k * b.repr f k * (b k).val u := fun w ↦ by
    rw [eq_sum_repr_of_mem (b := b) (F := F) (f := diagonalEnd b w f) fun k hk ↦
      Finsupp.mem_support_iff.2 fun h ↦ hk (by rw [repr_diagonalEnd, h, mul_zero])]
    refine (sum_smul_apply _ _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [repr_diagonalEnd]
  have h1 : f.val u = ∑ k ∈ F, b.repr f k * (b k).val u := by
    conv_lhs => rw [eq_sum_repr_of_mem (b := b) (F := F) (f := f) fun k hk ↦
      Finsupp.mem_support_iff.2 hk]
    exact sum_smul_apply _ _ _ _
  refine ⟨1 + ∑ k ∈ F, ev k * ‖b.repr f k * (b k).val u‖,
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hev0 k) (norm_nonneg _)), fun s hs ↦ ?_⟩
  rw [h0, h1, ← Finset.sum_sub_distrib, add_mul, one_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le hs.le (Finset.sum_le_sum fun k _ ↦ ?_))
  have h2 : (Real.exp (-(s * ev k)) : ℂ) * b.repr f k * (b k).val u - b.repr f k * (b k).val u =
      ((Real.exp (-(s * ev k)) - 1 : ℝ) : ℂ) * (b.repr f k * (b k).val u) := by
    push_cast
    ring
  have h3 : 0 ≤ s * ev k := mul_nonneg hs.le (hev0 k)
  have h4 : |Real.exp (-(s * ev k)) - 1| ≤ s * ev k := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 h3)))]
    linarith [Real.add_one_le_exp (-(s * ev k))]
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ s * ev k * ‖b.repr f k * (b k).val u‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = _ := by ring

end RepFunctions

end LGT
