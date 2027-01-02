/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Functions with a jump of the slope

* `LGT.SlopeJump.not_hasDerivAt_of_jump`: a function with slopes at least `A` before `c` and at most
  `B < A` after it is not differentiable at `c`.
* `LGT.SlopeJump.abs_corner_sub_le`: **the corners of two functions that are near each other are
  near each other.** So the corner of a function of two variables with bounded slopes in the first one
  depends on it in a Lipschitz continuous way.
-/

open Filter Topology

namespace LGT.SlopeJump

/-- A function with a jump of the slope is not differentiable. -/
theorem not_hasDerivAt_of_jump {e : ℝ → ℝ} {c A B e' : ℝ} (hc : 0 < c) (hAB : B < A)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → A * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x)) : ¬ HasDerivAt e e' c := fun h ↦ by
  have hcont := h.continuousAt
  have h3 : ∀ x ∈ Set.Ioo 0 c, A ≤ slope e c x := fun x hx ↦ by
    have h4 : A * (c - x) ≤ e c - e x := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[<] c) (f := fun y ↦ A * (y - x))
        (g := fun y ↦ e y - e x) ?_ ?_ ?_
      · exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto c).mono_left
          nhdsWithin_le_nhds
      · exact (hcont.tendsto.sub_const _).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
        exact h1 x y hx.1.le hy.1 hy.2
    rw [slope_comm, slope_def_field, le_div_iff₀ (by linarith [hx.2])]
    exact h4
  have h5 : ∀ x ∈ Set.Ioi c, slope e c x ≤ B := fun x hx ↦ by
    have h4 : e x - e c ≤ B * (x - c) := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[>] c) (f := fun y ↦ e x - e y)
        (g := fun y ↦ B * (x - y)) ?_ ?_ ?_
      · exact (hcont.tendsto.const_sub _).mono_left nhdsWithin_le_nhds
      · exact ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto c).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
        exact h2 y x hy.1 hy.2
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hx)]
    exact h4
  have h6 := hasDerivAt_iff_tendsto_slope.1 h
  have h7 : A ≤ e' := ge_of_tendsto (h6.mono_left (nhdsWithin_mono c fun x hx ↦ ne_of_lt hx))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hc) h3)
  have h8 : e' ≤ B := le_of_tendsto (h6.mono_left (nhdsWithin_mono c fun x hx ↦ ne_of_gt hx))
    (Filter.eventually_of_mem self_mem_nhdsWithin h5)
  linarith

/-- **Two functions with one corner each**, with slopes at least `A` before it and at most `B < A`
after it. If they differ by at most `D`, the corners differ by at most `2 D / (A - B)`. -/
theorem corner_sub_le {e e' : ℝ → ℝ} {c c' A B D : ℝ} (hAB : B < A) (hc : 0 ≤ c)
    (h1 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x))
    (h2 : ∀ x y, 0 ≤ x → x < y → y < c' → A * (y - x) ≤ e' y - e' x)
    (hD : ∀ x, 0 ≤ x → |e' x - e x| ≤ D) : c' - c ≤ 2 * D / (A - B) := by
  have hAB' : 0 < A - B := sub_pos.2 hAB
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 le_rfl)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  by_contra! h
  have h3 : 0 ≤ 2 * D / (A - B) := by positivity
  have h4 := h1 (c + η / 3) (c' - η / 3) (by linarith) (by linarith)
  have h5 := h2 (c + η / 3) (c' - η / 3) (by linarith) (by linarith) (by linarith)
  have h6 := abs_le.1 (hD (c + η / 3) (by linarith))
  have h7 := abs_le.1 (hD (c' - η / 3) (by linarith))
  have h8 : (A - B) * (c' - η / 3 - (c + η / 3)) ≤ 2 * D := by linarith [h6.1, h7.2]
  have h9 := (le_div_iff₀' hAB').2 h8
  linarith

/-- The corners of two functions that are near each other are near each other. -/
theorem abs_corner_sub_le {e e' : ℝ → ℝ} {c c' A B D : ℝ} (hAB : B < A) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → A * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x))
    (h1' : ∀ x y, 0 ≤ x → x < y → y < c' → A * (y - x) ≤ e' y - e' x)
    (h2' : ∀ x y, c' < x → x < y → e' y - e' x ≤ B * (y - x))
    (hD : ∀ x, 0 ≤ x → |e' x - e x| ≤ D) : |c' - c| ≤ 2 * D / (A - B) :=
  abs_le.2 ⟨by
    have := corner_sub_le hAB hc' h2' h1 fun x hx ↦ (abs_sub_comm _ _).trans_le (hD x hx)
    linarith, corner_sub_le hAB hc h2 h1' hD⟩

end LGT.SlopeJump
