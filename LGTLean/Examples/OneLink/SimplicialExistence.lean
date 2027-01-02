/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SimplicialDensity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Critical densities of the simplicial chiral models exist for large `d`

The simplicial chiral model with parameter `d` consists of `d` unitary matrices, every pair of
which is coupled with the strength `β`. hep-th/9508015 and hep-lat/9609003 find numerically, for
`d` between `4.4` and `250`, that its large-`N` critical equation has its solution at `β = 1/d`.
This is an integral equation for a density `ρ` on an interval `[a, b]`, stated in
`LGT.OneLink.IsCriticalDensity`. Here it is solved for all `d ≥ 400000²`
(`LGT.OneLink.exists_isCriticalDensity`).

A density on `[c (1 - r), c (1 + r)]` is written as a function `G` on `[-1, 1]` times the density
of the semicircle law, and `r = 4 t / √d`. The constraint `∫ ρ(z)/z = 1` gives `c`, the critical
equation and the normalization give `G` and `t`. The resulting map of `(G, t)` is a contraction
with constant `1/2` once `1/√d ≤ 1/400000` (`LGT.OneLink.CritMap.dist_map_le`), since the kernels
differ from `1` by `O(r)`. The bound on `d` is not optimal. Below, `ε = 1/√d`.

## Main definitions

* `LGT.OneLink.CritMap.ker`, `LGT.OneLink.CritMap.recip`: the two kernels in scaled variables.
* `LGT.OneLink.CritMap.sc`: the mean with respect to the semicircle law of `[-1, 1]`.
* `LGT.OneLink.CritMap.map`, `LGT.OneLink.CritMap.ball`: the map and its domain.

## Main results

* `LGT.OneLink.exists_isCriticalDensity`, `LGT.OneLink.exists_isCriticalDensity_of_le`: existence,
  in terms of `ε` and of `d`.
-/

open MeasureTheory Set

namespace LGT.OneLink

namespace CritMap

/-- The kernel `1 / ((1 + r (x + y) / 2) √((1 + r y / 2)² - r² / 4))` of the critical equation in
the scaled variables `x, y ∈ [-1, 1]`. The two factors are cut off from below, at `1/2` and under
the root at `1/4`, so that it is continuous for all arguments. -/
noncomputable def ker (r x y : ℝ) : ℝ :=
  (max (1 / 2) (1 + r * (x + y) / 2))⁻¹ * (√(max (1 / 4) ((1 + r * y / 2) ^ 2 - r ^ 2 / 4)))⁻¹

/-- The function `1 / z`, `z = 1 + r y`, in the scaled variable `y ∈ [-1, 1]`, with `z` replaced by
`1/2` if it is smaller. -/
noncomputable def recip (r y : ℝ) : ℝ := (max (1 / 2) (1 + r * y))⁻¹

theorem inv_sub_inv_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : |x⁻¹ - y⁻¹| ≤ 4 * |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by field_simp
  have h1 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx0 (by norm_num)]; linarith
  have h2 : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
  rw [h, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  have h3 : x⁻¹ * y⁻¹ ≤ 2 * 2 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  nlinarith [abs_nonneg (x - y)]

theorem half_le_sqrt {x : ℝ} (hx : 1 / 4 ≤ x) : 1 / 2 ≤ √x :=
  Real.le_sqrt_of_sq_le (by linarith)

theorem sqrt_sub_sqrt_le {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) : |√x - √y| ≤ |x - y| := by
  have h1 := half_le_sqrt hx
  have h2 := half_le_sqrt hy
  have h : x - y = (√x - √y) * (√x + √y) := by
    linear_combination -Real.sq_sqrt (by linarith : 0 ≤ x) + Real.sq_sqrt (by linarith : 0 ≤ y)
  rw [h, abs_mul, abs_of_pos (by linarith : 0 < √x + √y)]
  nlinarith [abs_nonneg (√x - √y)]

theorem inv_sqrt_sub_le {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    |(√x)⁻¹ - (√y)⁻¹| ≤ 4 * |x - y| :=
  (inv_sub_inv_le (half_le_sqrt hx) (half_le_sqrt hy)).trans
    (mul_le_mul_of_nonneg_left (sqrt_sub_sqrt_le hx hy) (by norm_num))

theorem rec_zero (y : ℝ) : recip 0 y = 1 := by simp [recip]; norm_num

theorem ker_zero (x y : ℝ) : ker 0 x y = 1 := by
  simp [ker]; norm_num

/-- The function `recip r y` is Lipschitz in `r` with the constant `24`, for `|y| ≤ 1`. -/
theorem rec_lipschitz {r r' y : ℝ} (hy : |y| ≤ 1) : |recip r y - recip r' y| ≤ 24 * |r - r'| := by
  have h1 := inv_sub_inv_le (le_max_left (1 / 2) (1 + r * y)) (le_max_left (1 / 2) (1 + r' * y))
  have h2 := abs_max_sub_max_le_abs (1 + r * y) (1 + r' * y) (1 / 2)
  rw [max_comm _ (1 / 2 : ℝ), max_comm _ (1 / 2 : ℝ),
    show 1 + r * y - (1 + r' * y) = (r - r') * y by ring, abs_mul] at h2
  have h3 : |r - r'| * |y| ≤ |r - r'| := mul_le_of_le_one_right (abs_nonneg _) hy
  unfold recip
  linarith [abs_nonneg (r - r')]

/-- The kernel is Lipschitz in `r` with the constant `24`, for `|x|, |y|, |r| ≤ 1`. -/
theorem ker_lipschitz {r r' x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : |r| ≤ 1) (hr' : |r'| ≤ 1) :
    |ker r x y - ker r' x y| ≤ 24 * |r - r'| := by
  have h0 := abs_nonneg (r - r')
  set P := max (1 / 2) (1 + r * (x + y) / 2)
  set P' := max (1 / 2) (1 + r' * (x + y) / 2)
  set Q := max (1 / 4) ((1 + r * y / 2) ^ 2 - r ^ 2 / 4)
  set Q' := max (1 / 4) ((1 + r' * y / 2) ^ 2 - r' ^ 2 / 4)
  have hP : 1 / 2 ≤ P := le_max_left _ _
  have hP' : 1 / 2 ≤ P' := le_max_left _ _
  have hQ : 1 / 4 ≤ Q := le_max_left _ _
  have hQ' : 1 / 4 ≤ Q' := le_max_left _ _
  have h1 : |P⁻¹ - P'⁻¹| ≤ 4 * |r - r'| := by
    refine (inv_sub_inv_le hP hP').trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 := abs_max_sub_max_le_abs (1 + r * (x + y) / 2) (1 + r' * (x + y) / 2) (1 / 2)
    rw [max_comm _ (1 / 2 : ℝ), max_comm _ (1 / 2 : ℝ),
      show 1 + r * (x + y) / 2 - (1 + r' * (x + y) / 2) = (r - r') * ((x + y) / 2) by ring,
      abs_mul] at h2
    refine h2.trans (mul_le_of_le_one_right h0 ?_)
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have h2 : |(√Q)⁻¹ - (√Q')⁻¹| ≤ 8 * |r - r'| := by
    refine (inv_sqrt_sub_le hQ hQ').trans ?_
    have h3 := abs_max_sub_max_le_abs ((1 + r * y / 2) ^ 2 - r ^ 2 / 4)
      ((1 + r' * y / 2) ^ 2 - r' ^ 2 / 4) (1 / 4)
    rw [max_comm _ (1 / 4 : ℝ), max_comm _ (1 / 4 : ℝ),
      show (1 + r * y / 2) ^ 2 - r ^ 2 / 4 - ((1 + r' * y / 2) ^ 2 - r' ^ 2 / 4) =
        (r - r') * (y + (r + r') * (y ^ 2 - 1) / 4) by ring, abs_mul] at h3
    have h4 : |y + (r + r') * (y ^ 2 - 1) / 4| ≤ 2 := by
      have h5 : |(r + r') * (y ^ 2 - 1) / 4| ≤ 1 := by
        rw [abs_div, abs_mul]
        have h6 : |r + r'| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        have h7 : |y ^ 2 - 1| ≤ 1 := by
          have := (sq_le_one_iff_abs_le_one y).2 hy
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
        have h8 := mul_le_mul h6 h7 (abs_nonneg _) (by norm_num)
        rw [show |(4 : ℝ)| = 4 by norm_num]
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith
  have h3 : |P⁻¹| ≤ 2 := by
    rw [abs_of_pos (by positivity), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : |(√Q')⁻¹| ≤ 2 := by
    have := half_le_sqrt hQ'
    rw [abs_of_nonneg (by positivity), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h5 : ker r x y - ker r' x y =
      P⁻¹ * ((√Q)⁻¹ - (√Q')⁻¹) + (P⁻¹ - P'⁻¹) * (√Q')⁻¹ := by
    simp only [ker, P, P', Q, Q']; ring
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h6 := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
  have h7 := mul_le_mul h1 h4 (abs_nonneg _) (by positivity)
  linarith

@[fun_prop]
theorem continuous_ker (r : ℝ) : Continuous fun x : ℝ × ℝ ↦ ker r x.1 x.2 := by
  have c1 : Continuous fun x : ℝ × ℝ ↦ max (1 / 2) (1 + r * (x.1 + x.2) / 2) := by fun_prop
  have c2 : Continuous fun x : ℝ × ℝ ↦ √(max (1 / 4) ((1 + r * x.2 / 2) ^ 2 - r ^ 2 / 4)) := by
    fun_prop
  exact (c1.inv₀ fun x ↦ (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne').mul
    (c2.inv₀ fun x ↦ (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).ne')

private theorem continuous_ker_right (r v : ℝ) : Continuous (ker r v) :=
  (continuous_ker r).comp (f := fun y : ℝ ↦ (v, y)) (by fun_prop)

theorem continuous_rec (r : ℝ) : Continuous (recip r) := by
  have c1 : Continuous fun y : ℝ ↦ max (1 / 2) (1 + r * y) := by fun_prop
  exact c1.inv₀ fun x ↦ (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'

/-! ### Integration against the semicircle law of `[-1, 1]` -/

/-- The mean `∫ f(y) dσ(y)` with respect to the semicircle law `σ` of `[-1, 1]`. -/
noncomputable def sc (f : ℝ → ℝ) : ℝ := ∫ y in (-1 : ℝ)..1, semicircle (-1) 1 y * f y

theorem sc_const (k : ℝ) : sc (fun _ ↦ k) = k := by
  simp [sc, intervalIntegral.integral_mul_const, integral_semicircle (by norm_num : (-1 : ℝ) < 1)]

theorem sc_const_mul (k : ℝ) (f : ℝ → ℝ) : sc (fun y ↦ k * f y) = k * sc f := by
  simp only [sc, mul_left_comm _ k, intervalIntegral.integral_const_mul]

theorem sc_add {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') :
    sc (fun y ↦ f y + f' y) = sc f + sc f' := by
  simp only [sc, mul_add]
  exact intervalIntegral.integral_add
    ((continuous_semicircle _ _).mul hf |>.intervalIntegrable _ _)
    ((continuous_semicircle _ _).mul hf' |>.intervalIntegrable _ _)

theorem sc_sub {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') :
    sc (fun y ↦ f y - f' y) = sc f - sc f' := by
  simp only [sc, mul_sub]
  exact intervalIntegral.integral_sub
    ((continuous_semicircle _ _).mul hf |>.intervalIntegrable _ _)
    ((continuous_semicircle _ _).mul hf' |>.intervalIntegrable _ _)

theorem sc_congr {f f' : ℝ → ℝ} (h : ∀ y ∈ Icc (-1 : ℝ) 1, f y = f' y) : sc f = sc f' := by
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hy
  simp only [h y hy]

/-- If `|f| ≤ C` on `[-1, 1]`, its mean with respect to the semicircle law is at most `C` in
absolute value. -/
theorem abs_sc_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ y ∈ Icc (-1 : ℝ) 1, |f y| ≤ C) : |sc f| ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (g := fun z ↦ semicircle (-1) 1 z * C) (f := fun z ↦ semicircle (-1) 1 z * f z)
    (by norm_num : (-1 : ℝ) ≤ 1)
    (Filter.Eventually.of_forall fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (semicircle_nonneg _ _ z)]
      exact mul_le_mul_of_nonneg_left (h z (Ioc_subset_Icc_self hz)) (semicircle_nonneg _ _ z))
    (((continuous_semicircle _ _).mul continuous_const).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_mul_const, integral_semicircle (by norm_num), one_mul] at this

/-- The substitution `z = c + R y` for the semicircle law of `[c - R, c + R]`. -/
theorem integral_semicircle_comp {c R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    ∫ z in (c - R)..(c + R), semicircle (c - R) (c + R) z * f ((z - c) / R) = sc f := by
  have h := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (fun z ↦ semicircle (c - R) (c + R) z * f ((z - c) / R)) hR.ne' c
  rw [show R * -1 + c = c - R by ring, show R * 1 + c = c + R by ring, smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ hR.ne'] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have := Real.pi_ne_zero
  have := hR.ne'
  have e : (c + R - (R * x + c)) * (R * x + c - (c - R)) = R ^ 2 * ((1 - x) * (x - -1)) := by ring
  simp only [semicircle]
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le, show c + R - (c - R) = 2 * R by ring,
    show (1 : ℝ) - -1 = 2 by norm_num, show (R * x + c - c) / R = x by field_simp; ring]
  field_simp

/-! ### The contraction -/

/-- The space of the unknowns `(G, t)`: the density relative to the semicircle law, as a continuous
function on `[-1, 1]`, and the half-width `2 · (a + b) t / √d` of the interval `[a, b]`, expressed
by the number `t`. -/
abbrev Space := C(Icc (-1 : ℝ) 1, ℝ) × ℝ

/-- The extension of a function on `[-1, 1]` to `ℝ` which is constant on both sides. -/
noncomputable def ext (G : C(Icc (-1 : ℝ) 1, ℝ)) : ℝ → ℝ := IccExtend (by norm_num) G

@[fun_prop]
theorem continuous_ext (G : C(Icc (-1 : ℝ) 1, ℝ)) : Continuous (ext G) :=
  G.continuous.Icc_extend'

theorem abs_ext_le (G : C(Icc (-1 : ℝ) 1, ℝ)) (y : ℝ) : |ext G y| ≤ ‖G‖ :=
  G.norm_coe_le_norm _

theorem ext_sub (G G' : C(Icc (-1 : ℝ) 1, ℝ)) (y : ℝ) : ext (G - G') y = ext G y - ext G' y := rfl

theorem ext_of_mem (G : C(Icc (-1 : ℝ) 1, ℝ)) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ext G y = G ⟨y, hy⟩ := IccExtend_of_mem _ _ hy

theorem abs_sc_ext_le {G : C(Icc (-1 : ℝ) 1, ℝ)} (hG : ‖G‖ ≤ 2) {φ : ℝ → ℝ} {κ : ℝ}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, |φ y - 1| ≤ κ) : |sc fun y ↦ ext G y * (φ y - 1)| ≤ 2 * κ :=
  abs_sc_le fun y hy ↦ by
    rw [abs_mul]
    exact mul_le_mul ((abs_ext_le G y).trans hG) (h y hy) (abs_nonneg _) (by norm_num)

theorem abs_sc_ext_sub_le {G G' : C(Icc (-1 : ℝ) 1, ℝ)} (hG' : ‖G'‖ ≤ 2) {φ φ' : ℝ → ℝ}
    (hφ : Continuous φ) (hφ' : Continuous φ') {κ κ' : ℝ}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, |φ y - 1| ≤ κ) (h' : ∀ y ∈ Icc (-1 : ℝ) 1, |φ y - φ' y| ≤ κ') :
    |sc (fun y ↦ ext G y * (φ y - 1)) - sc fun y ↦ ext G' y * (φ' y - 1)| ≤
      ‖G - G'‖ * κ + 2 * κ' := by
  rw [← sc_sub (by fun_prop) (by fun_prop)]
  refine abs_sc_le fun y hy ↦ ?_
  have e : ext G y * (φ y - 1) - ext G' y * (φ' y - 1) =
      ext (G - G') y * (φ y - 1) + ext G' y * (φ y - φ' y) := by rw [ext_sub]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (abs_ext_le _ y) (h y hy) (abs_nonneg _) (norm_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul ((abs_ext_le G' y).trans hG') (h' y hy) (abs_nonneg _) (by norm_num)

variable (ε : ℝ)

/-- The mean of `G(y) (1 / z - 1)` over the semicircle law, `z = 1 + 4 ε t y`. For a normalized
density this is `c ∫ ρ(z) / z - 1`, with the centre `c` of the interval. -/
noncomputable def α (x : Space) : ℝ := sc fun y ↦ ext x.1 y * (recip (4 * ε * x.2) y - 1)

/-- The mean of `G(y) (k(v, y) - 1)` over the semicircle law, where `k` is the kernel `ker (4 ε t)`.
-/
noncomputable def B (x : Space) (v : ℝ) : ℝ := sc fun y ↦ ext x.1 y * (ker (4 * ε * x.2) v y - 1)

/-- The numerator `2 (1 + α)² - (1 - 2 ε²) (1 + β)` of the scaled critical equation. -/
noncomputable def num (α β : ℝ) : ℝ := 2 * (1 + α) ^ 2 - (1 - 2 * ε ^ 2) * (1 + β)

/-- The mean of the numerator over the semicircle law, by which the density is normalized. -/
noncomputable def den (x : Space) : ℝ := num ε (α ε x) (sc (B ε x))

theorem continuous_B (x : Space) : Continuous (B ε x) := by
  unfold B sc
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v y ↦ semicircle (-1) 1 y * (ext x.1 y * (ker (4 * ε * x.2) v y - 1))) ?_ _ _
  have h := continuous_ker (4 * ε * x.2)
  have h1 := (continuous_semicircle (-1) 1).comp (continuous_snd (X := ℝ) (Y := ℝ))
  have h2 := (continuous_ext x.1).comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact h1.mul (h2.mul (h.sub continuous_const))

/-- The scaled critical equation as a map of `(G, t)`: the new function is the numerator divided by
its mean, and the new number `t` is the inverse square root of that mean. -/
noncomputable def map (x : Space) : Space :=
  (⟨fun v ↦ num ε (α ε x) (B ε x v) / den ε x, by
    have := continuous_B ε x
    unfold num; fun_prop⟩, (√(den ε x))⁻¹)

/-- The set of all `(G, t)` with `‖G‖ ≤ 2` and `0 ≤ t ≤ 2`, on which the map is a contraction. -/
def ball : Set Space := {x | ‖x.1‖ ≤ 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2}

variable {ε}

section

variable (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 400000)

include h0 h1

omit h1 in
theorem abs_r_le {x : Space} (hx : x ∈ ball) : |4 * ε * x.2| ≤ 8 * ε := by
  rw [abs_of_nonneg (by have := hx.2.1; positivity)]
  nlinarith [hx.2.2]

theorem abs_α_le {x : Space} (hx : x ∈ ball) : |α ε x| ≤ 1 / 1000 := by
  have hr := abs_r_le h0 hx
  refine (abs_sc_ext_le hx.1 (κ := 24 * (8 * ε)) fun y hy ↦ ?_).trans (by linarith)
  have := rec_lipschitz (r := 4 * ε * x.2) (r' := 0) (abs_le.2 hy)
  rw [rec_zero, sub_zero] at this
  linarith

theorem abs_B_le {x : Space} (hx : x ∈ ball) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    |B ε x v| ≤ 1 / 1000 := by
  have hr := abs_r_le h0 hx
  refine (abs_sc_ext_le hx.1 (κ := 24 * (8 * ε)) fun y hy ↦ ?_).trans (by linarith)
  have := ker_lipschitz (r := 4 * ε * x.2) (r' := 0) (abs_le.2 hv) (abs_le.2 hy) (by linarith)
    (by simp)
  rw [ker_zero, sub_zero] at this
  linarith

omit h1 in
theorem dist_r {x x' : Space} : |4 * ε * x.2 - 4 * ε * x'.2| ≤ 4 * ε * dist x x' := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.dist_eq]; exact (le_max_right _ _)) (by positivity)

theorem abs_α_sub_le {x x' : Space} (hx : x ∈ ball) (hx' : x' ∈ ball) :
    |α ε x - α ε x'| ≤ dist x x' / 1000 := by
  have hr := abs_r_le h0 hx
  have hd := dist_r h0 (x := x) (x' := x')
  have hn : ‖x.1 - x'.1‖ ≤ dist x x' := by rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 := abs_sc_ext_sub_le (G := x.1) hx'.1 (continuous_rec (4 * ε * x.2))
    (continuous_rec (4 * ε * x'.2)) (κ := 24 * (8 * ε)) (κ' := 24 * (4 * ε * dist x x'))
    (fun y hy ↦ by
      have := rec_lipschitz (r := 4 * ε * x.2) (r' := 0) (abs_le.2 hy)
      rw [rec_zero, sub_zero] at this
      linarith) fun y hy ↦ (rec_lipschitz (abs_le.2 hy)).trans (by linarith)
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 24 * (8 * ε))
  have hdn : 0 ≤ dist x x' := dist_nonneg
  have h4 : dist x x' * ε ≤ dist x x' * (1 / 400000) := mul_le_mul_of_nonneg_left h1 hdn
  linarith

theorem abs_B_sub_le {x x' : Space} (hx : x ∈ ball) (hx' : x' ∈ ball) {v : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) : |B ε x v - B ε x' v| ≤ dist x x' / 1000 := by
  have hr := abs_r_le h0 hx
  have hr' := abs_r_le h0 hx'
  have hd := dist_r h0 (x := x) (x' := x')
  have hn : ‖x.1 - x'.1‖ ≤ dist x x' := by rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 := abs_sc_ext_sub_le (G := x.1) hx'.1 (continuous_ker_right (4 * ε * x.2) v)
    (continuous_ker_right (4 * ε * x'.2) v) (κ := 24 * (8 * ε)) (κ' := 24 * (4 * ε * dist x x'))
    (fun y hy ↦ by
      have := ker_lipschitz (r := 4 * ε * x.2) (r' := 0) (abs_le.2 hv) (abs_le.2 hy)
        (by linarith) (by simp)
      rw [ker_zero, sub_zero] at this
      linarith) fun y hy ↦ (ker_lipschitz (abs_le.2 hv) (abs_le.2 hy) (by linarith)
        (by linarith)).trans (by linarith)
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 24 * (8 * ε))
  have hdn : 0 ≤ dist x x' := dist_nonneg
  have h4 : dist x x' * ε ≤ dist x x' * (1 / 400000) := mul_le_mul_of_nonneg_left h1 hdn
  linarith

theorem abs_num_sub_one_le {α β : ℝ} (hα : |α| ≤ 1 / 1000) (hβ : |β| ≤ 1 / 1000) :
    |num ε α β - 1| ≤ 1 / 100 := by
  rw [abs_le] at *
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
  unfold num
  constructor <;> nlinarith [mul_nonneg h3 (by linarith : 0 ≤ 1 + β), sq_nonneg α]

theorem abs_num_sub_le {α β α' β' κ : ℝ} (hα : |α| ≤ 1 / 1000) (hα' : |α'| ≤ 1 / 1000)
    (h : |α - α'| ≤ κ) (h' : |β - β'| ≤ κ) : |num ε α β - num ε α' β'| ≤ 6 * κ := by
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have e : num ε α β - num ε α' β' =
      (α - α') * (2 * (2 + α + α')) + (β - β') * -(1 - 2 * ε ^ 2) := by unfold num; ring
  have h4 : |2 * (2 + α + α')| ≤ 5 := by
    rw [abs_le] at *; constructor <;> linarith
  have h5 : |-(1 - 2 * ε ^ 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (α - α'), abs_mul (β - β')]
  have h6 := mul_le_mul h h4 (abs_nonneg _) ((abs_nonneg _).trans h)
  have h7 := mul_le_mul h' h5 (abs_nonneg _) ((abs_nonneg _).trans h)
  linarith

theorem abs_den_sub_one_le {x : Space} (hx : x ∈ ball) : |den ε x - 1| ≤ 1 / 100 :=
  abs_num_sub_one_le h0 h1 (abs_α_le h0 h1 hx) (abs_sc_le fun _ hv ↦ abs_B_le h0 h1 hx hv)

theorem abs_den_sub_le {x x' : Space} (hx : x ∈ ball) (hx' : x' ∈ ball) :
    |den ε x - den ε x'| ≤ 6 * (dist x x' / 1000) := by
  refine abs_num_sub_le h0 h1 (abs_α_le h0 h1 hx) (abs_α_le h0 h1 hx')
    (abs_α_sub_le h0 h1 hx hx') ?_
  rw [← sc_sub (continuous_B ε x) (continuous_B ε x')]
  exact abs_sc_le fun _ hv ↦ abs_B_sub_le h0 h1 hx hx' hv

omit h0 h1 in
theorem quot_bounds {n D : ℝ} (hn : |n - 1| ≤ 1 / 100) (hD : |D - 1| ≤ 1 / 100) :
    0 ≤ n / D ∧ n / D ≤ 2 := by
  rw [abs_le] at hn hD
  have : 0 < D := by linarith
  exact ⟨div_nonneg (by linarith) this.le, by rw [div_le_iff₀ this]; linarith⟩

omit h0 h1 in
theorem abs_quot_sub_le {n n' D D' κ : ℝ} (hn' : |n' - 1| ≤ 1 / 100)
    (hD : |D - 1| ≤ 1 / 100) (hD' : |D' - 1| ≤ 1 / 100) (h : |n - n'| ≤ κ) (h' : |D - D'| ≤ κ) :
    |n / D - n' / D'| ≤ 3 * κ := by
  rw [abs_le] at hn' hD hD'
  have hDp : 0 < D := by linarith
  have hDp' : 0 < D' := by linarith
  have e : n / D - n' / D' = ((n - n') * D' + n' * (D' - D)) / (D * D') := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hDp hDp'), div_le_iff₀ (mul_pos hDp hDp')]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hDp', abs_of_pos (by linarith : 0 < n'), abs_sub_comm D' D]
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h
  have h2 : |n - n'| * D' ≤ κ * (101 / 100) := mul_le_mul h (by linarith) hDp'.le hκ
  have h3 : n' * |D - D'| ≤ (101 / 100) * κ := mul_le_mul (by linarith) h' (abs_nonneg _)
    (by norm_num)
  have h4 : 9 / 10 ≤ D * D' := by nlinarith
  nlinarith

/-- For `0 ≤ ε ≤ 1/400000` the map sends the set `ball` into itself. -/
theorem mapsTo_ball : MapsTo (map ε) ball ball := by
  intro x hx
  have hD := abs_den_sub_one_le h0 h1 hx
  have hD' := abs_le.1 hD
  refine ⟨?_, by simp only [map]; positivity, ?_⟩
  · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun v ↦ ?_
    have h2 := quot_bounds (abs_num_sub_one_le h0 h1 (abs_α_le h0 h1 hx)
      (abs_B_le h0 h1 hx v.2)) hD
    simp only [map, ContinuousMap.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg h2.1]
    exact h2.2
  · have := half_le_sqrt (x := den ε x) (by linarith)
    simp only [map]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith

/-- For `0 ≤ ε ≤ 1/400000` the map is a contraction on `ball`, with the constant `1/2`. -/
theorem dist_map_le {x x' : Space} (hx : x ∈ ball) (hx' : x' ∈ ball) :
    dist (map ε x) (map ε x') ≤ 1 / 2 * dist x x' := by
  have hd := dist_nonneg (x := x) (y := x')
  have hD := abs_den_sub_one_le h0 h1 hx
  have hD' := abs_den_sub_one_le h0 h1 hx'
  have hDD := abs_den_sub_le h0 h1 hx hx'
  refine max_le ?_ ?_
  · refine (ContinuousMap.dist_le (by positivity)).2 fun v ↦ ?_
    have h2 := abs_num_sub_le h0 h1 (abs_α_le h0 h1 hx) (abs_α_le h0 h1 hx')
      (abs_α_sub_le h0 h1 hx hx') (abs_B_sub_le h0 h1 hx hx' v.2)
    have h3 := abs_quot_sub_le (abs_num_sub_one_le h0 h1 (abs_α_le h0 h1 hx')
      (abs_B_le h0 h1 hx' v.2)) hD hD' h2 hDD
    simp only [map, ContinuousMap.coe_mk, Real.dist_eq]
    linarith
  · rw [abs_le] at hD hD'
    have h2 := inv_sqrt_sub_le (x := den ε x) (y := den ε x') (by linarith) (by linarith)
    simp only [map, Real.dist_eq]
    linarith

/-- For `0 ≤ ε ≤ 1/400000` the map has a fixed point in `ball`. -/
theorem exists_fixedPoint : ∃ x ∈ ball, map ε x = x := by
  have hc : IsClosed ball := by
    refine (isClosed_le (continuous_fst.norm) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hct : ContractingWith (1 / 2) ((mapsTo_ball h0 h1).restrict (map ε) ball ball) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' ↦ ?_⟩
    have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h2]
    exact dist_map_le h0 h1 x.2 x'.2
  obtain ⟨x, hx, hfix, _⟩ := hct.exists_fixedPoint' hc.isComplete (mapsTo_ball h0 h1)
    (x := (0, 0)) ⟨by simp, by simp, by simp⟩ (edist_ne_top _ _)
  exact ⟨x, hx, hfix⟩

end

/-- The conditions of the scaled problem at a fixed point: normalization and the critical
equation, with positive density and positive width. -/
theorem fixedPoint_eqs (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 400000) {x : Space} (hx : x ∈ ball)
    (h : map ε x = x) :
    sc (ext x.1) = 1 ∧ x.2 ^ 2 * den ε x = 1 ∧ 0 < x.2 ∧ ∀ v ∈ Icc (-1 : ℝ) 1,
      0 ≤ ext x.1 v ∧ ext x.1 v * den ε x = num ε (α ε x) (B ε x v) := by
  have hD := abs_den_sub_one_le h0 h1 hx
  have hD' := abs_le.1 hD
  have hDp : 0 < den ε x := by linarith
  have hG : ∀ v ∈ Icc (-1 : ℝ) 1, ext x.1 v = num ε (α ε x) (B ε x v) / den ε x := by
    intro v hv
    rw [ext_of_mem _ hv]
    exact (DFunLike.congr_fun (congrArg Prod.fst h) (⟨v, hv⟩ : Icc (-1 : ℝ) 1)).symm
  have ht : x.2 = (√(den ε x))⁻¹ := (congrArg Prod.snd h).symm
  refine ⟨?_, ?_, ?_, fun v hv ↦ ⟨?_, ?_⟩⟩
  · rw [sc_congr hG]
    have hB := continuous_B ε x
    have e : (fun v ↦ num ε (α ε x) (B ε x v) / den ε x) = fun v ↦
        (den ε x)⁻¹ * (2 * (1 + α ε x) ^ 2 - (1 - 2 * ε ^ 2) - (1 - 2 * ε ^ 2) * B ε x v) := by
      funext v; unfold num; ring
    rw [e, sc_const_mul, sc_sub continuous_const (by fun_prop), sc_const, sc_const_mul]
    rw [inv_mul_eq_div, div_eq_one_iff_eq hDp.ne']
    unfold den num; ring
  · rw [ht, inv_pow, Real.sq_sqrt hDp.le, inv_mul_cancel₀ hDp.ne']
  · rw [ht]; positivity
  · rw [hG v hv]
    exact (quot_bounds (abs_num_sub_one_le h0 h1 (abs_α_le h0 h1 hx)
      (abs_B_le h0 h1 hx hv)) hD).1
  · rw [hG v hv, div_mul_cancel₀ _ hDp.ne']

end CritMap

open CritMap

/-- **Critical densities exist for all large `d`**: for `ε = 1/√d ≤ 1/400000` there is a solution
of the critical equation, normalized and with `∫ ρ(z)/z = 1`, on an interval of length at most
`32 / √d`. So the phases meet at `β = 1/d` for every `d ≥ 1.6 · 10¹¹`. -/
theorem exists_isCriticalDensity {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 400000) :
    ∃ a b : ℝ, ∃ ρ : ℝ → ℝ, IsCriticalDensity (ε ^ 2)⁻¹ a b ρ ∧ b - a ≤ 32 * ε := by
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint h0.le h1
  obtain ⟨hn, hr2, ht, hG⟩ := fixedPoint_eqs h0.le h1 hx hfix
  have hα := abs_le.1 (abs_α_le h0.le h1 hx)
  have hrle := abs_r_le h0.le hx
  set r := 4 * ε * x.2 with hr
  have hr0 : 0 < r := by positivity
  rw [abs_of_pos hr0] at hrle
  set c := 1 + α ε x with hc
  have hc0 : 0 < c := by linarith
  have hR : 0 < c * r := mul_pos hc0 hr0
  have hcr : c * r < c := by nlinarith
  have hrsmall : r ≤ 1 / 4 := by linarith
  let ρ : ℝ → ℝ := fun z ↦ semicircle (c - c * r) (c + c * r) z * ext x.1 ((z - c) / (c * r))
  have hmem : ∀ z ∈ Icc (c - c * r) (c + c * r), (z - c) / (c * r) ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
    constructor <;> linarith [hz.1, hz.2]
  have hint : ∀ f : ℝ → ℝ, ∫ z in (c - c * r)..(c + c * r), ρ z * f ((z - c) / (c * r)) =
      sc fun y ↦ ext x.1 y * f y := fun f ↦ by
    rw [← integral_semicircle_comp hR]
    exact intervalIntegral.integral_congr fun z _ ↦ mul_assoc _ _ _
  -- the kernels without the cut-off
  have hrec : ∀ y ∈ Icc (-1 : ℝ) 1, recip r y = (1 + r * y)⁻¹ := fun y hy ↦ by
    rw [recip, max_eq_right]; nlinarith [hy.1, hy.2]
  have hker : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ker r v y =
      (1 + r * (v + y) / 2)⁻¹ * (√((1 + r * y / 2) ^ 2 - r ^ 2 / 4))⁻¹ := fun v hv y hy ↦ by
    rw [ker, max_eq_right, max_eq_right]
    · have h2 : 7 / 8 ≤ 1 + r * y / 2 := by nlinarith [hy.1, hy.2]
      nlinarith
    · nlinarith [hy.1, hy.2, hv.1, hv.2]
  have hscsub : ∀ φ : ℝ → ℝ, Continuous φ →
      (sc fun y ↦ ext x.1 y * φ y) = 1 + sc fun y ↦ ext x.1 y * (φ y - 1) := by
    intro φ hφ
    have e : (fun y ↦ ext x.1 y * (φ y - 1)) = fun y ↦ ext x.1 y * φ y - ext x.1 y := by
      funext y; ring
    rw [e, sc_sub (by fun_prop) (by fun_prop), hn]; ring
  refine ⟨c - c * r, c + c * r, ρ, ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact fun z hz ↦ mul_nonneg (semicircle_nonneg _ _ _) (hG _ (hmem z hz)).1
  · intro z hz
    set v := (z - c) / (c * r) with hv
    have hzv : z = c + c * r * v := by rw [hv]; field_simp; ring
    have hvm := hmem z hz
    have hI : ∫ y in (c - c * r)..(c + c * r),
        ρ y / ((y + z) * √((c + c * r + y) * (y + (c - c * r)))) = (1 + B ε x v) / (4 * c ^ 2) := by
      have h2 := hint (ker r v)
      rw [hscsub _ (continuous_ker_right r v)] at h2
      change _ = 1 + B ε x v at h2
      rw [← h2, eq_div_iff (by positivity), ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith)] at hy
      have hym := hmem y hy
      set w := (y - c) / (c * r) with hw
      have hyw : y = c + c * r * w := by rw [hw]; field_simp; ring
      have e1 : (c + c * r + y) * (y + (c - c * r)) =
          (2 * c) ^ 2 * ((1 + r * w / 2) ^ 2 - r ^ 2 / 4) := by rw [hyw]; ring
      have e2 : y + z = 2 * c * (1 + r * (v + w) / 2) := by rw [hyw, hzv]; ring
      rw [hker v hvm w hym, e1, e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      field_simp
      ring
    rw [hI]
    have h3 := (hG v hvm).2
    have hD0 : den ε x ≠ 0 := right_ne_zero_of_mul_eq_one hr2
    have h4 : r ^ 2 * den ε x = 16 * ε ^ 2 := by
      rw [hr]; linear_combination 16 * ε ^ 2 * hr2
    have h5 : ext x.1 v * (16 * ε ^ 2) = r ^ 2 * num ε (α ε x) (B ε x v) := by
      rw [← h4, ← h3]; ring
    have hπ := Real.pi_ne_zero
    simp only [ρ, semicircle, ← hv]
    rw [show c + c * r - (c - c * r) = 2 * (c * r) by ring]
    have h6 : 8 / (Real.pi * (2 * (c * r)) ^ 2) * ext x.1 v =
        ((ε ^ 2)⁻¹ / 4 - ((ε ^ 2)⁻¹ - 2) / 2 * ((1 + B ε x v) / (4 * c ^ 2))) / Real.pi := by
      unfold num at h5
      rw [← hc] at h5
      field_simp
      linear_combination 2 * h5
    linear_combination √((c + c * r - z) * (z - (c - c * r))) * h6
  · simpa [hn] using hint fun _ ↦ 1
  · have h2 := hint (recip r)
    rw [hscsub _ (continuous_rec r)] at h2
    change _ = c at h2
    have h3 : ∫ z in (c - c * r)..(c + c * r), ρ z / z =
        c⁻¹ * ∫ z in (c - c * r)..(c + c * r), ρ z * recip r ((z - c) / (c * r)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le (by linarith)] at hz
      rw [hrec _ (hmem z hz), div_eq_mul_inv, mul_left_comm, ← mul_inv]
      congr 2
      field_simp; ring
    rw [h3, h2, inv_mul_cancel₀ hc0.ne']
  · have : c ≤ 2 := by linarith
    nlinarith

/-- For every real `d ≥ 400000²` the critical equation at `β = 1/d` has a normalized solution with
`∫ ρ(z) / z = 1`, on an interval of length at most `32 / √d`. -/
theorem exists_isCriticalDensity_of_le {d : ℝ} (hd : 400000 ^ 2 ≤ d) :
    ∃ a b : ℝ, ∃ ρ : ℝ → ℝ, IsCriticalDensity d a b ρ ∧ b - a ≤ 32 / √d := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hs : 400000 ≤ √d := Real.le_sqrt_of_sq_le hd
  have hs0 : 0 < √d := Real.sqrt_pos.2 hd0
  obtain ⟨a, b, ρ, h, hab⟩ := exists_isCriticalDensity (ε := (√d)⁻¹) (by positivity)
    (by rw [one_div]; exact inv_anti₀ (by norm_num) hs)
  rw [inv_pow, inv_inv, Real.sq_sqrt hd0.le] at h
  exact ⟨a, b, ρ, h, by rwa [div_eq_mul_inv]⟩

end LGT.OneLink
