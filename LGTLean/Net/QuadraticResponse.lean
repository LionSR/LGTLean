/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtracting the vacuum before bounding a quadratic response

Two Hamiltonians have the same coupling vector `g` from a one-dimensional
low sector to its orthogonal complement. Shift both by the ground energy
of the first. Write `B₀, B` for the two shifted high blocks, `f = B₀⁻¹g`
and `v = (B-B₀)f`. If the first moment `⟪f,v⟫` vanishes, the difference
of the Schur complements is exactly `u² ⟪v,B⁻¹v⟫`.

Estimating this smaller response directly allows the remainder to scale
with the leading *difference* even when the two energies nearly coincide.
The statements use solutions of linear equations in a real inner product
space. They also apply to complex spaces with the real inner product.
-/

open scoped InnerProductSpace

namespace LGT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic form with one distinguished coordinate and coupling `-u g`. -/
def blockForm (B : Module.End ℝ H) (g : H) (u s c : ℝ) (z : H) : ℝ :=
  s * c ^ 2 - 2 * u * c * ⟪g, z⟫_ℝ + ⟪z, B z⟫_ℝ

/-- Completion of the square after shifting by the reference energy.
Only the difference `v` of the two high blocks applied to `f` is needed. -/
theorem blockForm_eq_sub_response {B : Module.End ℝ H} (hB : B.IsSymmetric)
    {g f x v : H} (hf : B f = g + v) (hx : B x = g) (hv : ⟪f, v⟫_ℝ = 0)
    {u s : ℝ} (hs : s = u ^ 2 * ⟪g, f⟫_ℝ) (c : ℝ) (z : H) :
    blockForm B g u s c z = ⟪z - (u * c) • x, B (z - (u * c) • x)⟫_ℝ -
      u ^ 2 * ⟪f - x, B (f - x)⟫_ℝ * c ^ 2 := by
  have h₁ : ⟪x, B f⟫_ℝ = ⟪g, f⟫_ℝ := by rw [← hB, hx]
  have h₂ : ⟪f, B f⟫_ℝ = ⟪g, f⟫_ℝ := by
    rw [hf, inner_add_right, hv, add_zero, real_inner_comm]
  rw [blockForm, hs, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h₁, h₂, ← hB x z, hx,
    real_inner_comm z g, real_inner_comm f g]
  ring

/-- Coercivity turns a residual into a quadratic form bound. -/
theorem mul_form_le_norm_sq {B : Module.End ℝ H} {z : H} {d : ℝ} (hd : 0 ≤ d)
    (hz : d * ‖z‖ ^ 2 ≤ ⟪z, B z⟫_ℝ) : d * ⟪z, B z⟫_ℝ ≤ ‖B z‖ ^ 2 := by
  have h := sq_nonneg ‖d • z - B z‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h, mul_le_mul_of_nonneg_left hz hd]

private theorem residual_le (v w : H) :
    ‖v + w‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := sq_nonneg ‖v - w‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith only [h]

/-- A two-sided relative bound on the response. In the square cell
application the unperturbed vacuum gap sets the unit of energy. The
vectors `g, v₀, y` are the zero-coupling values of `f, v, f-x`. The
projection onto the first Fourier modes gives `hproj`, and the trace
normalization of the generators gives `hder`. No eigenvalue perturbation
series or norm bound on the coupling operator is assumed. -/
theorem quadratic_response_bounds {B₀ B : Module.End ℝ H}
    (hB₀ : B₀.IsSymmetric) (hB : B.IsSymmetric)
    (h₀ : ∀ z, 9 / 10 * ‖z‖ ^ 2 ≤ ⟪z, B₀ z⟫_ℝ)
    (h : ∀ z, 2 / 5 * ‖z‖ ^ 2 ≤ ⟪z, B z⟫_ℝ)
    {g f x v v₀ y : H} {u s L : ℝ}
    (hf₀ : B₀ f = g) (hf : B f = g + v) (hx : B x = g)
    (hs : s ∈ Set.Icc 0 (3 * u ^ 2)) (hL : 0 ≤ L)
    (hg : ‖g‖ ^ 2 = 2) (hgg : ⟪g, B₀ g⟫_ℝ = 2 + 2 * s)
    (hr : ‖g - B₀ g‖ ^ 2 ≤ 13 * u ^ 2)
    (hder : ‖v - v₀‖ ^ 2 ≤ 5 / 9 * L * ⟪f - g, B₀ (f - g)⟫_ℝ)
    (hproj : 2 * ⟪v, y⟫_ℝ = ⟪g, f⟫_ℝ * L)
    (hy : ‖y‖ ^ 2 ≤ 2 * L) (hyy : ⟪y, B y⟫_ℝ = L + s * ‖y‖ ^ 2)
    (hry : ‖v₀ - B y‖ ^ 2 ≤ 9 * u ^ 2 * ‖y‖ ^ 2) :
    ⟪f - x, B (f - x)⟫_ℝ ∈ Set.Icc ((1 - 12 * u ^ 2) * L) ((1 + 151 * u ^ 2) * L) := by
  have he₀ : ⟪f - g, B₀ (f - g)⟫_ℝ ≤ 16 * u ^ 2 := by
    have he := mul_form_le_norm_sq (by norm_num) (h₀ (f - g))
    rw [map_sub, hf₀] at he
    rw [map_sub, hf₀]
    linarith only [he, hr, sq_nonneg u]
  have he₁ : ⟪f - g, B₀ (f - g)⟫_ℝ = ⟪g, f⟫_ℝ - 2 + 2 * s := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hB₀ f g, hf₀,
      hgg, real_inner_self_eq_norm_sq, hg, real_inner_comm f g]
    ring
  have he₂ : 0 ≤ ⟪f - g, B₀ (f - g)⟫_ℝ := le_trans (by positivity) (h₀ _)
  have hv : ‖v - v₀‖ ^ 2 ≤ 9 * u ^ 2 * L := by
    refine hder.trans ?_
    linarith only [mul_le_mul_of_nonneg_left he₀ hL, mul_nonneg (sq_nonneg u) hL]
  have hv' : ‖v - B y‖ ^ 2 ≤ 54 * u ^ 2 * L := by
    have ht := residual_le (v - v₀) (v₀ - B y)
    rw [sub_add_sub_cancel] at ht
    linarith only [ht, hv, hry, mul_le_mul_of_nonneg_left hy (sq_nonneg u)]
  have hm : B (f - x) = v := by rw [map_sub, hf, hx, add_sub_cancel_left]
  have he : ⟪f - x - y, B (f - x - y)⟫_ℝ ≤ 135 * u ^ 2 * L := by
    have hr' := mul_form_le_norm_sq (by norm_num) (h (f - x - y))
    rw [map_sub, hm] at hr'
    rw [map_sub, hm]
    linarith only [hr', hv']
  have he' : 0 ≤ ⟪f - x - y, B (f - x - y)⟫_ℝ := le_trans (by positivity) (h _)
  have hid : ⟪f - x - y, B (f - x - y)⟫_ℝ =
      ⟪f - x, B (f - x)⟫_ℝ - ⟪g, f⟫_ℝ * L + (L + s * ‖y‖ ^ 2) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hB (f - x) y,
      hyy, hm, real_inner_comm v y, ← hproj]
    ring
  rw [he₁] at he₀ he₂
  rw [hid] at he he'
  constructor
  · linarith only [he', mul_le_mul_of_nonneg_right he₂ hL, mul_le_mul_of_nonneg_left hy hs.1,
      mul_le_mul_of_nonneg_right hs.2 hL]
  · linarith only [he, mul_le_mul_of_nonneg_right he₀ hL, mul_nonneg hs.1 (sq_nonneg ‖y‖),
      mul_nonneg hs.1 hL]


/-- **Energy after vacuum subtraction.** If the Schur response has been
bounded by `quadratic_response_bounds`, the largest lower bound on the
block form is `-δ` with this relative error. The factor `13` lost in the
lower estimate comes from normalizing the trial vector. -/
theorem blockForm_loss_bounds {B : Module.End ℝ H} (hB : B.IsSymmetric)
    (h : ∀ z, 2 / 5 * ‖z‖ ^ 2 ≤ ⟪z, B z⟫_ℝ)
    {g f x v : H} (hf : B f = g + v) (hx : B x = g) (hv : ⟪f, v⟫_ℝ = 0)
    (hg : ‖g‖ ^ 2 = 2) {u s L δ : ℝ} (hs : s = u ^ 2 * ⟪g, f⟫_ℝ)
    (hL : 0 ≤ L)
    (hM : ⟪f - x, B (f - x)⟫_ℝ ∈ Set.Icc ((1 - 12 * u ^ 2) * L) ((1 + 151 * u ^ 2) * L))
    (hδ : IsLeast {r : ℝ | ∀ (c : ℝ) (z : H),
      -r * (c ^ 2 + ‖z‖ ^ 2) ≤ blockForm B g u s c z} δ) :
    δ ∈ Set.Icc ((1 - 25 * u ^ 2) * (u ^ 2 * L)) ((1 + 151 * u ^ 2) * (u ^ 2 * L)) := by
  have hb := blockForm_eq_sub_response hB hf hx hv hs
  have hpos (z : H) : 0 ≤ ⟪z, B z⟫_ℝ := le_trans (by positivity) (h z)
  constructor
  · have hn : ‖x‖ ^ 2 ≤ 13 := by
      have he := mul_form_le_norm_sq (by norm_num) (h x)
      rw [hx, hg] at he
      have he' := h x
      rw [hx] at he'
      linarith only [he, he']
    have ht := hδ.1 1 (u • x)
    rw [hb, mul_one, sub_self, inner_zero_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, one_pow, mul_one, zero_sub, neg_mul, neg_le_neg_iff] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + u ^ 2 * ‖x‖ ^ 2)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hM.1 (sq_nonneg u)).trans ht)
    linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ u ^ 4 * L),
      show 0 ≤ u ^ 6 * L * ‖x‖ ^ 2 by positivity]
  · apply hδ.2
    intro c z
    rw [hb, neg_mul, mul_add]
    have hle := mul_le_mul_of_nonneg_left hM.2 (show 0 ≤ u ^ 2 * c ^ 2 by positivity)
    linarith only [hle, hpos (z - (u * c) • x),
      show 0 ≤ (1 + 151 * u ^ 2) * (u ^ 2 * L) * ‖z‖ ^ 2 by positivity]

end LGT
