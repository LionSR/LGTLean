/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleHeatBathTwist
import LGTLean.Net.HeatBathRates

/-!
# Volume-uniform lower bounds on the U(1) Wilson gap

The boundary mismatch on a rectangle can be spread over all its plaquettes,
so its partition ratio is at most `exp(π² β / area)`. The path estimate then
needs a window containing only order `1 + β` faces. Two translated charts
cover sufficiently large tori. Smaller tori can be closed by flat translations
that move parallel links across one dual cycle. This gives a single power of
`exp(2β)` and a linear prefactor for the inverse gap, with no volume threshold.
-/

noncomputable section

open Finset MeasureTheory Real

namespace LGT.CircleHeatBath

open HeatBath AngleModel

variable {E : Type*} [DecidableEq E] [Fintype E] {β : ℝ} {M N n k : ℕ}
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Boundary sensitivity bound from opposite translations. Only the number
of faces enters. The full planar weight need not be a pure product. -/
theorem areaRatio (hβ : 0 ≤ β) {W : Weight E Circle}
    (C : PlanarChart W.val (fun z : Circle ↦ Real.exp (β * ((z⁻¹ : Circle) : ℂ).re)) M N)
    (hk : 0 < k) :
    C.AreaRatio (wilson hβ).inv ν k (Real.exp (β * π ^ 2 / k)) := by
  intro i l j t hi hj h
  have hil : i ≤ l := Nat.le_of_not_gt fun h' ↦ by
    rw [Nat.sub_eq_zero_of_le h'.le, zero_mul] at h
    omega
  have hjt : j ≤ t := Nat.le_of_not_gt fun h' ↦ by
    rw [Nat.sub_eq_zero_of_le h'.le, mul_zero] at h
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hil
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjt
  simp only [Nat.add_sub_cancel_left] at h
  let D := Ico i (i + m) ×ˢ Ico j (j + s)
  let F := ∏ p ∈ D, C.factor (wilson hβ).inv p
  have he (x : E → Circle) : F x = weight C.faceHom β D x := by
    unfold F
    rw [prod_apply]
    refine prod_congr rfl fun p _ ↦ ?_
    simp only [PlanarChart.factor, ContinuousMap.coe_mk, Circle.coe_inv_eq_conj, Complex.conj_re]
    rfl
  have hp (x : E → Circle) : 0 < F x := by
    rw [he]
    exact prod_pos fun _ _ ↦ Real.exp_pos _
  refine resample_ratio_of_shifts ν hp (Real.exp_pos _) ?_
  intro x y
  let z := ∏ p ∈ D, C.faceHom p (x⁻¹ * y)
  let u := (z : ℂ).arg / ↑(m * s)
  have hm : 0 < m * s := hk.trans_le h
  obtain ⟨r, hr, hface⟩ := C.exists_region_shift hi hj x y
    (z := Circle.exp u) ((root_pow hm _).trans (Circle.exp_arg z))
  have hc : ∑ p ∈ D, (1 - (C.faceHom p r : ℂ).re) ≤ π ^ 2 / (2 * k) := by
    calc
      _ = ∑ _ ∈ D, action (Circle.exp u) :=
        sum_congr rfl fun p hp ↦ by rw [hface p hp]; rfl
      _ = ↑(m * s) * action (Circle.exp u) := by simp [D]
      _ ≤ (z : ℂ).arg ^ 2 / (2 * ↑(m * s)) := cost_of_root hm _
      _ ≤ _ := by
        have ha : (z : ℂ).arg ^ 2 ≤ π ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi z) 2
        exact div_le_div₀ (by positivity) ha (by positivity)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
  refine ⟨r, hr, ?_⟩
  intro v
  have hh : Real.exp (β * π ^ 2 / k) = Real.exp (β * (π ^ 2 / (2 * k))) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    push_cast
    congr 1
    field_simp
  rw [he, he, he, hh]
  exact weight_shift_sq_le C.faceHom D hβ v r hc

/-- A neighborhood of the identity of radius `π/n` in chordal distance. -/
def ball (n : ℕ) := {z : Circle | ‖(z : ℂ) - 1‖ ≤ π / n}

/-- Divide any translation into `n` small rotations. -/
theorem factors (hn : 0 < n) (g : Circle) :
    ∃ l : List Circle, l.length = n ∧ l.prod = g ∧ ∀ t ∈ l, t ∈ ball n := by
  let v := (g : ℂ).arg / n
  refine ⟨List.replicate n (Circle.exp v), List.length_replicate, ?_, ?_⟩
  · rw [List.prod_replicate, root_pow hn, Circle.exp_arg]
  intro t ht
  obtain rfl := (List.mem_replicate.mp ht).2
  have hu : |v| ≤ π / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)
  change ‖(Circle.exp v : ℂ) - 1‖ ≤ π / n
  refine le_trans ?_ hu
  rw [← sq_le_sq₀ (by positivity) (by positivity), norm_sub_one_sq, sq_abs]
  linarith [action_exp_le v]

/-- The step size is unchanged on reversing a rotation. -/
theorem inv_mem_ball {z : Circle} (hz : z ∈ ball n) : z⁻¹ ∈ ball n := by
  have h : ‖((z⁻¹ : Circle) : ℂ) - 1‖ = ‖(z : ℂ) - 1‖ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), norm_sub_one_sq, norm_sub_one_sq]
    simp [action]
  exact h.le.trans hz

/-- A step changes any one cosine cost by at most the step size. -/
theorem single_change (p t : Circle) (ht : t ∈ ball n) :
    |action (p * t) - action p| ≤ π / n := by
  have h : ‖(p : ℂ) * t - p‖ ≤ π / n := by
    rw [← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
    exact ht
  rw [action, action, sub_sub_sub_cancel_left, abs_sub_comm, Circle.coe_mul, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

private theorem changes [NeZero M] [NeZero N] (hM : 2 ≤ M) (hN : 2 ≤ N) (n : ℕ) :
    SmallChanges (torusPlaquetteSum (M := M) (N := N) action) (ball n) (2 * (π / n)) := by
  refine PlaquetteBarrier.smallChanges hM hN
    (fun g h ↦ by rw [mul_comm h, mul_inv_cancel_right]) ?_
  intro p q t ht
  have h₁ := single_change p t ht
  have h₂ := single_change q _ (inv_mem_ball ht)
  rw [mul_comm t⁻¹, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Length at which an averaged cut costs at most three. -/
theorem length_scale (hβ : 0 ≤ β) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 10 * (β + 1) ∧ Real.exp (β * π ^ 2 / k) ≤ 3 := by
  let k := ⌊10 * β⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have h : 10 * β < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one (10 * β)
  refine ⟨k, hk, ?_, ?_⟩
  · unfold k
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 10 * β by positivity)]
  · refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    rw [div_le_iff₀ (by positivity : 0 < (k : ℝ)), one_mul, mul_comm β]
    exact (mul_le_mul_of_nonneg_right (show π ^ 2 ≤ 10 by
      nlinarith [pi_pos, pi_lt_d2]) hβ).trans h.le

private theorem path_cost (hβ : 0 ≤ β) (hk : (k : ℝ) ≤ 10 * (β + 1))
    (hq : Real.exp (β * π ^ 2 / k) ≤ 3) :
    32 * (6 * (k : ℝ) + 1) * Real.exp (β * π ^ 2 / k) ≤ 16384 * (β + 1) := by
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 32 * (6 * (k : ℝ) + 1))).trans ?_
  linarith

/-- Sharp exponential-scale estimates on any dual path. -/
theorem path_bounds (hβ : 0 ≤ β) {W : Weight E Circle}
    (C : PlanarChart W.val (fun z : Circle ↦ Real.exp (β * ((z⁻¹ : Circle) : ℂ).re)) M N) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (16384 * (β + 1) * Real.exp (2 * β)) ∧
    W.Tensorizes (fun _ ↦ ν) (C.dualPath 0 M 0 N)
      (48000000 * ((β + 1) ^ 2 * Real.exp (2 * β))) := by
  obtain ⟨k, hk, hlu, hq⟩ := length_scale hβ
  let q := Real.exp (β * π ^ 2 / k)
  have hq' : 1 ≤ q := Real.one_le_exp_iff.mpr (by positivity)
  have hlog := Real.log_nonneg hq'
  have hlog' : 1 + Real.log q ≤ 3 := by
    change q ≤ 3 at hq
    linarith only [hq, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq')]
  let B := (β + 1) ^ 2 * Real.exp (2 * β)
  have hB : 0 < B := by unfold B; positivity
  constructor
  · exact (C.poincare_dualPath_of_areaRatio (wilson hβ).inv ν hq' hk
      (areaRatio ν hβ C hk)).mono
        (mul_le_mul_of_nonneg_right (path_cost hβ hlu hq) (Real.exp_pos _).le)
  · refine (C.dualPath_of_areaRatio (wilson hβ).inv ν hq' hk (areaRatio ν hβ C hk)).2.mono ?_
    rw [Real.log_exp (2 * β)]
    calc
      _ = 480 * (32 * (6 * (k : ℝ) + 1) * q) * Real.exp (2 * β) *
          (1 + Real.log q) * (1 + 2 * β) := by ring
      _ ≤ 480 * (16384 * (β + 1)) * Real.exp (2 * β) * 3 * (2 * (β + 1)) := by
        have hp := path_cost hβ hlu hq
        change _ * q ≤ _ at hp
        gcongr
        linarith
      _ = (480 * 16384 * 3 * 2) * B := by unfold B; ring
      _ ≤ _ := by gcongr; norm_num

variable [NeZero M] [NeZero N]

theorem wilson_eq_sum (hβ : 0 ≤ β) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ((wilson hβ).torus M N).val x = Real.exp (β * (M * (N : ℝ) - torusPlaquetteSum action x)) := by
  rw [torusPlaquetteSum_eq_total (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
    (f := action) (fun g h ↦ by rw [mul_comm h, mul_inv_cancel_right])
    (wilson hβ).central (0 : ZMod M × ZMod N)]
  exact wilson_eq_total hβ 0 x

private theorem star_factors (g : Circle) :
    ∃ l : List Circle, l.length = 32 ∧ l.prod = g ∧
      ∀ t ∈ l, (∀ x, x⁻¹ * t * x ∈ ball 32) ∧ t⁻¹ ∈ ball 32 := by
  obtain ⟨l, hl, hg, hh⟩ := factors (by decide : 0 < 32) g
  refine ⟨l, hl, hg, fun t ht ↦ ⟨?_, inv_mem_ball (hh t ht)⟩⟩
  intro x
  rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  exact hh t ht

private theorem star_step : 4 * (2 * (π / ↑(32 : ℕ))) ≤ 1 := by
  push_cast
  linarith [pi_lt_four]

private theorem poincare_chart (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (v : ZMod M × ZMod N) :
    ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) (((wilson hβ).chart v).region 0 M 0 N)
      (16384 * (β + 1) * Real.exp (2 * β)) := by
  let C := (wilson hβ).chart v
  let K := 16384 * (β + 1) * Real.exp (2 * β)
  have hpath := (path_bounds ν hβ (W := (wilson hβ).torus M N) C).1
  rw [← union_empty (C.region 0 M 0 N)]
  refine C.extend_dualPath le_rfl le_rfl
    (P := fun S ↦ ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) S K)
    (by rw [union_empty]; exact hpath) ?_
  intro i j hi hj S e he hm hp
  refine C.poincare_insert_of_smallStar (wilson hβ).inv ν hi hj he hm hβ (wilson_eq_sum hβ)
    (changes hM hN 32) (by positivity) star_step (n := 32) (by decide) star_factors ?_ hp
  unfold K
  norm_num
  exact mul_le_mul (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_left hβ)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (by positivity)

omit [NeZero M] [NeZero N] in
private theorem short_sides (hM : 2 ≤ M) (hN : 2 ≤ N) (hlu : (k : ℝ) ≤ 10 * (β + 1))
    (hV : ¬ 9 * k ≤ M * N) : (↑(max M N) : ℝ) ≤ 45 * (β + 1) := by
  let m := max M N
  have h₁ : 2 * m ≤ M * N := by
    unfold m
    rcases le_total M N with h | h
    · rw [max_eq_right h]
      exact Nat.mul_le_mul_right _ hM
    rw [max_eq_left h, mul_comm 2]
    exact Nat.mul_le_mul_left _ hN
  have h₂ : 2 * (m : ℝ) ≤ 9 * k := by exact_mod_cast (show 2 * m ≤ 9 * k by omega)
  linarith

/-- Step size for a collective symmetry of length `m`. -/
theorem line_step {m : ℕ} (hm : 0 < m) : (m : ℝ) * (2 * (π / ↑(8 * m))) ≤ 1 := by
  push_cast
  field_simp
  linarith [pi_lt_four]

omit [NeZero M] [NeZero N] in
/-- Absorb the small-step cost on lengths of order `1+β`. -/
theorem line_cost (hβ : 0 ≤ β) {m : ℕ} (hm : (m : ℝ) ≤ 45 * (β + 1)) :
    4 * (↑(8 * m) : ℝ) ^ 2 * m * Real.exp (β * 1) ≤
      10 ^ 8 * (β + 1) * Real.exp (2 * β) := by
  have hs : (β + 1) ^ 2 ≤ 4 * Real.exp β := by
    have h : β + 1 ≤ 2 * Real.exp (β / 2) := by linarith [Real.add_one_le_exp (β / 2)]
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves] at h'
    norm_num at h'
    exact h'
  rw [mul_one]
  push_cast
  calc
    _ = 256 * (m : ℝ) ^ 3 * Real.exp β := by ring
    _ ≤ 256 * (45 * (β + 1)) ^ 3 * Real.exp β := by gcongr
    _ = (256 * 45 ^ 3 * (β + 1)) * (β + 1) ^ 2 * Real.exp β := by ring
    _ ≤ (256 * 45 ^ 3 * (β + 1)) * (4 * Real.exp β) * Real.exp β := by gcongr
    _ = (256 * 45 ^ 3 * 4) * (β + 1) * Real.exp (2 * β) := by
      rw [two_mul β, Real.exp_add]; ring
    _ ≤ _ := by gcongr; norm_num

/-- **A linear prefactor at every volume.** The inverse gap of the periodic
Wilson heat bath is at most `10⁸ (1+β) exp(2β)`, with rate one on each link. -/
theorem poincare (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) univ
      (10 ^ 8 * (β + 1) * Real.exp (2 * β)) := by
  obtain ⟨k, hk, hlu, hq⟩ := length_scale hβ
  have hq' : 1 ≤ Real.exp (β * π ^ 2 / k) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hV : 9 * k ≤ M * N
  · refine ((wilson hβ).poincare_torus_of_areaRatio ν hM hN hV hq' (by positivity)
      (areaRatio ν hβ _ hk) (poincare_chart ν hβ hM hN)).mono ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le hq 4) (by norm_num : (0 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) ≤ 16384)).trans (by norm_num)) (by positivity))
      (Real.exp_pos _).le
  let m := max M N
  have hm : 0 < m := lt_of_lt_of_le (by omega : 0 < M) (le_max_left _ _)
  have hms := short_sides hM hN hlu hV
  have hp := (poincare_chart ν hβ hM hN 0).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (16384 : ℝ) ≤ 10 ^ 8) (by positivity)) (Real.exp_pos _).le)
  refine (wilson hβ).poincare_torus_of_lines ν hβ (wilson_eq_sum hβ)
    (changes hM hN (8 * m)) (by positivity) (line_step hm) (n := 8 * m)
    (by positivity) (factors (by positivity)) (line_cost hβ hms) hp

/-- Convert the cost of a symmetry into an entropy increment. -/
theorem entropy_increment_cost (hβ : 0 ≤ β) {x C : ℝ} (hx : 0 ≤ x)
    (hc : 4 * x ≤ C * (β + 1) * Real.exp (2 * β)) :
    2 + 64 * (1 + 2 * Real.log (Real.exp (2 * β) ^ 2)) * x ≤
      (2 + 128 * C) * ((β + 1) ^ 2 * Real.exp (2 * β)) := by
  have h₁ : 1 ≤ (β + 1) ^ 2 * Real.exp (2 * β) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left hβ)) (Real.one_le_exp_iff.mpr (by positivity))
  have h₂ : 1 + 2 * Real.log (Real.exp (2 * β) ^ 2) ≤ 8 * (β + 1) := by
    rw [Real.log_pow, Real.log_exp]
    push_cast
    linarith
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (by norm_num) h₁) ?_
  calc
    _ ≤ 64 * (8 * (β + 1)) * x := by gcongr
    _ = 128 * (β + 1) * (4 * x) := by ring
    _ ≤ 128 * (β + 1) * (C * (β + 1) * Real.exp (2 * β)) := by gcongr
    _ = _ := by ring

private theorem tensorizes_chart (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (v : ZMod M × ZMod N) :
    ((wilson hβ).torus M N).Tensorizes (fun _ ↦ ν) (((wilson hβ).chart v).region 0 M 0 N)
      (53000000 * ((β + 1) ^ 2 * Real.exp (2 * β))) := by
  let C := (wilson hβ).chart v
  let B := (β + 1) ^ 2 * Real.exp (2 * β)
  have hB : 0 < B := by unfold B; positivity
  have hpath := (path_bounds ν hβ (W := (wilson hβ).torus M N) C).2
  refine (C.tensorizes_extend_of_smallStar (wilson hβ).inv ν hβ (wilson_eq_sum hβ)
    (changes hM hN 32) (by positivity) star_step (n := 32) (by decide) star_factors
    (by positivity) hpath).mono ?_
  have hs := entropy_increment_cost hβ (x := (↑(32 : ℕ) : ℝ) ^ 2 * 4 * Real.exp (β * 1))
    (C := 16384) (by positivity) (by
      norm_num
      rw [← mul_assoc]
      norm_num
      exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_left hβ))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_trans (le_of_eq (by ring)) hs) (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  change 48000000 * B + (2 + 128 * 16384) * B * 2 ≤ 53000000 * B
  linarith

/-- **Uniform entropy tensorization with the sharp exponential rate.**
In the Wilson law, the total relative entropy costs at most
`2 · 10¹⁰ (1+β)² exp(2β)` times the sum of the single-link conditional entropies. -/
theorem tensorizes (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ((wilson hβ).torus M N).Tensorizes (fun _ ↦ ν) univ
      (2 * 10 ^ 10 * ((β + 1) ^ 2 * Real.exp (2 * β))) := by
  obtain ⟨k, hk, hlu, hq⟩ := length_scale hβ
  have hq' : 1 ≤ Real.exp (β * π ^ 2 / k) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hV : 9 * k ≤ M * N
  · refine ((wilson hβ).tensorizes_torus_of_areaRatio ν hM hN hV hq' (by positivity)
      (areaRatio ν hβ _ hk) (tensorizes_chart ν hβ hM hN)).mono ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hq 4) (by norm_num : (0 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) ≤ 53000000)).trans (by norm_num)
  let m := max M N
  have hm : 0 < m := lt_of_lt_of_le (by omega : 0 < M) (le_max_left _ _)
  refine ((wilson hβ).tensorizes_torus_of_lines ν hM hN hβ (wilson_eq_sum hβ)
    (changes hM hN (8 * m)) (by positivity) (line_step hm) (n := 8 * m)
    (by positivity) (factors (by positivity)) (by positivity)
    (tensorizes_chart ν hβ hM hN 0)).mono ?_
  have hl := entropy_increment_cost hβ (C := 10 ^ 8)
    (x := (↑(8 * m) : ℝ) ^ 2 * m * Real.exp (β * 1)) (by positivity)
    (by simpa only [mul_assoc] using line_cost hβ (short_sides hM hN hlu hV))
  refine (add_le_add le_rfl (le_trans (le_of_eq (by ring)) hl)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem nontrivial_circle : Nontrivial Circle := by
  refine ⟨1, Circle.exp π, fun h ↦ ?_⟩
  have h' := action_exp π
  rw [← h, Real.cos_pi] at h'
  norm_num [action] at h'

/-- The least positive spectral point and its lower bound at all volumes,
including areas that are small compared with `β`. -/
theorem gap_lower (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    IsLeast {t : ℝ | 0 < t ∧
      (t : ℂ) ∈ spectrum ℂ (((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν))}
      (gap ν M N hβ) ∧
    ManyBody.IsGappedOperator
      ((((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν)).toPMap ⊤) 0 (gap ν M N hβ) ∧
    Real.exp (-(2 * β)) / (10 ^ 8 * (β + 1)) ≤ gap ν M N hβ ∧ gap ν M N hβ ≤ 1 := by
  have := nontrivial_circle
  obtain ⟨hs, hg, hl, hu⟩ := (poincare ν hβ hM hN).gapL2_spec_of_fullSupport
  refine ⟨hs, hg, ?_, hu⟩
  simpa only [gap, Real.exp_neg, mul_inv_rev, div_eq_mul_inv] using hl

/-- At `θ = 0` this is the best approximate tensorization rate. At `θ = 1`
it is the modified log-Sobolev rate with the generator pairing as dissipation. -/
theorem entropy_bounds (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    let W := (wilson hβ).torus M N
    let μ := fun _ : (ZMod M × ZMod N) × Bool ↦ ν
    IsGreatest (W.entropyRates μ univ θ) (W.entropyRate μ univ θ) ∧
      Real.exp (-(2 * β)) / (2 * 10 ^ 10 * (β + 1) ^ 2) ≤ W.entropyRate μ univ θ ∧
      W.entropyRate μ univ θ ≤ (1 + θ) * gap ν M N hβ := by
  have := nontrivial_circle
  obtain ⟨hs, hl, hu⟩ := (tensorizes ν hβ hM hN).entropyRate_spec (by positivity) hθ
  refine ⟨hs, ?_, hu⟩
  simpa only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev, mul_assoc] using hl

open Filter Topology

/-- Passing two-sided polynomial estimates to the logarithmic limit, while
allowing a correction proportional to inverse physical area. -/
theorem tendsto_log_of_bounds {ι : Type*} {l : Filter ι} {V : ι → ℕ} {β Δ : ι → ℝ}
    (hV : Tendsto V l atTop) (hb : Tendsto β l atTop)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (m n : ℕ)
    (h : ∀ᶠ i in l, Real.exp (-(2 * β i)) / (c * (β i + 1) ^ m) ≤ Δ i ∧
      Δ i ≤ C * (β i + 1) ^ n * Real.exp (max 1 (2 * π ^ 2 * β i / V i) - 2 * β i)) :
    Tendsto (fun i ↦ Real.log (Δ i) / β i) l (𝓝 (-2)) := by
  have ht : Tendsto (fun i ↦ β i + 1) l atTop := by
    refine tendsto_atTop.2 fun r ↦ ?_
    filter_upwards [hb.eventually (eventually_ge_atTop r)] with i hi
    linarith
  have hl : Tendsto (fun i ↦ Real.log (β i + 1) / β i) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
  have hv : Tendsto (fun i ↦ (V i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hV
  have hx := ((hb.const_div_atTop 1).max (hv.const_div_atTop (2 * π ^ 2)))
  have h₁ := (((hb.const_div_atTop (Real.log c)).add (hl.const_mul (m : ℝ))).neg).sub_const 2
  have h₂ := (((hb.const_div_atTop (Real.log C)).add (hl.const_mul (n : ℝ))).add hx).sub_const 2
  simp only [max_self, mul_zero, add_zero, zero_sub, neg_zero] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [h, hb.eventually (eventually_gt_atTop 0)] with i hi hp
    have hm := Real.log_le_log (by positivity) hi.1
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul hc.ne' (by positivity), Real.log_pow] at hm
    rw [le_div_iff₀ hp]
    rw [sub_mul, neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    linarith only [hm]
  · filter_upwards [h, hb.eventually (eventually_gt_atTop 0)] with i hi hp
    have hm := Real.log_le_log (lt_of_lt_of_le (by positivity) hi.1) hi.2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_exp] at hm
    have he : max (1 / β i) (2 * π ^ 2 / V i) * β i =
        max 1 (2 * π ^ 2 * β i / V i) := by
      rw [max_mul_of_nonneg _ _ hp.le, div_mul_cancel₀ _ hp.ne', div_mul_eq_mul_div]
    rw [div_le_iff₀ hp, sub_mul, add_mul, he, add_mul, mul_assoc,
      div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    linarith only [hm]

/-- **Joint limit at arbitrary aspect ratio.** The area and the inverse
temperature go to infinity at any relative rate. Neither individual side has
to converge. The link heat-bath rates are one. -/
theorem tendsto_log_gap_of_area {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop) :
    Tendsto (fun i ↦ Real.log (gap ν (M i) (N i) (hβ i)) / β i) l (𝓝 (-2)) := by
  refine tendsto_log_of_bounds hV hb (c := 10 ^ 8) (C := 30720 * (π * Real.exp 1) ^ 2)
    (by norm_num) (by positivity) 1 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52)] with i hi hj hv ht
  rw [pow_one]
  exact ⟨(gap_lower ν (hβ i) hi hj).2.2.1, gap_upper ν (hβ i) ht hi hj hv⟩

/-- **Arrhenius law for both entropy rates.** This covers `θ = 0` (sum of
conditional entropies) and `θ = 1` (entropy production of the heat bath). -/
theorem tendsto_log_entropyRate {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun i ↦ Real.log (((wilson (hβ i)).torus (M i) (N i)).entropyRate
      (fun _ ↦ ν) univ θ) / β i) l (𝓝 (-2)) := by
  refine tendsto_log_of_bounds hV hb (c := 2 * 10 ^ 10)
    (C := (1 + θ) * (30720 * (π * Real.exp 1) ^ 2)) (by norm_num) (by positivity) 2 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52)] with i hi hj hv ht
  obtain ⟨_, hl, hu⟩ := entropy_bounds ν (hβ i) hi hj hθ
  refine ⟨hl, hu.trans ?_⟩
  rw [mul_assoc (1 + θ), mul_assoc (1 + θ)]
  exact mul_le_mul_of_nonneg_left (gap_upper ν (hβ i) ht hi hj hv) (by positivity)

end LGT.CircleHeatBath
