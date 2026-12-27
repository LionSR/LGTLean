/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryPressure
import LGTLean.Net.WiredShell
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# One density away from the corner

Let `P_b` be the law of the histories at the magnetic coupling `b` for a slab, and `Y` the density
of the flat plaquettes. The weight at `b` is the one at `b'` times `e^{(b - b') V Y}`, `V` the
number of cells. So for `b' < b`

`P_b(Y ≤ 1/4) ≤ e^{(b - b') V / 4} Z(b') / Z(b)`,

and this vanishes for `V → ∞` if the pressure has a slope of at least `3/4` between `b'` and `b`.

* `LGT.HistoryCells.eventually_low`: **the density is not small above the corner**, uniformly for
  the couplings between `b` and `2 b - b'`.
* `LGT.HistoryCells.eventually_high`: **the density is not large below it**, likewise.
* `LGT.HistoryCells.eventually_steps`: the numbers of steps. The couplings of the random clusters
  are given for a unit of time with `m + 1` steps, and those of the cells for a slab with `r` steps;
  `r` is a multiple of `m + 1` up to rounding, and the rounding moves the couplings a little.

In the first two statements the torus is chosen first and then the number of the steps, since the
pressure at a fixed size is a limit of short steps.
-/

open Finset Filter Topology LGT.LinkPotential

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HistoryCells

open GroupElement TorusDensity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-! ### Another coupling -/

/-- The weight of a history at the coupling `b` for a slab. -/
def tilted (x b : ℝ) (g : Site ℓ r → G) : ℝ := circleWeight x (Real.exp ((r : ℝ)⁻¹ * b / 4)) g

theorem tilted_nonneg {x : ℝ} (hx : 0 ≤ x) (b : ℝ) (g : Site ℓ r → G) : 0 ≤ tilted x b g :=
  circleWeight_nonneg hx (Real.exp_pos _).le g

theorem tilted_eq (x b b' : ℝ) (g : Site ℓ r → G) :
    tilted x b g = Real.exp ((b - b') * (2 * ℓ) ^ 3 * flatDensity g) * tilted x b' g := by
  have h1 : Real.exp (b * (2 * ℓ * (2 * ℓ) ^ 2) * flatDensity g) =
      Real.exp ((b - b') * (2 * ℓ) ^ 3 * flatDensity g) *
        Real.exp (b' * (2 * ℓ * (2 * ℓ) ^ 2) * flatDensity g) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tilted, tilted, circleWeight_eq_exp, circleWeight_eq_exp, h1]
  ring

theorem sum_tilted_mono {x : ℝ} (hx : 0 ≤ x) {b b' : ℝ} (h : b' ≤ b) :
    ∑ g : Site ℓ r → G, tilted x b' g ≤ ∑ g : Site ℓ r → G, tilted x b g :=
  sum_le_sum fun g _ ↦ by
    rw [tilted_eq x b b']
    refine le_mul_of_one_le_left (tilted_nonneg hx _ g) (Real.one_le_exp ?_)
    have := (flatDensity_mem g).1
    have := sub_nonneg.2 h
    positivity

theorem sum_tilted_le {x : ℝ} (hx : 0 ≤ x) {b b' : ℝ} (h : b' ≤ b) :
    ∑ g : Site ℓ r → G, tilted x b g ≤
      Real.exp ((b - b') * (2 * ℓ) ^ 3) * ∑ g : Site ℓ r → G, tilted x b' g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  rw [tilted_eq x b b']
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (tilted_nonneg hx _ g)
  have := (flatDensity_mem g).2
  have := sub_nonneg.2 h
  exact mul_le_of_le_one_right (by positivity) (flatDensity_mem g).2

open scoped Classical in
/-- A small density, by a smaller coupling. -/
theorem sum_low_le {x : ℝ} (hx : 0 ≤ x) {b b' : ℝ} (h : b' ≤ b) :
    ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then tilted x b g else 0) ≤
      Real.exp ((b - b') * (2 * ℓ) ^ 3 / 4) * ∑ g : Site ℓ r → G, tilted x b' g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  split_ifs with h1
  · rw [tilted_eq x b b']
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (tilted_nonneg hx _ g)
    have h2 : 0 ≤ (b - b') * (2 * ℓ : ℝ) ^ 3 := by
      have := sub_nonneg.2 h
      positivity
    nlinarith
  · exact mul_nonneg (Real.exp_pos _).le (tilted_nonneg hx _ g)

open scoped Classical in
/-- A large density, by a larger coupling. -/
theorem sum_high_le {x : ℝ} (hx : 0 ≤ x) {b b' : ℝ} (h : b ≤ b') :
    ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then tilted x b g else 0) ≤
      Real.exp (-((b' - b) * (2 * ℓ) ^ 3 * (3 / 4))) * ∑ g : Site ℓ r → G, tilted x b' g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  split_ifs with h1
  · rw [tilted_eq x b b']
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (tilted_nonneg hx _ g)
    have h2 : 0 ≤ (b' - b) * (2 * ℓ : ℝ) ^ 3 := by
      have := sub_nonneg.2 h
      positivity
    nlinarith
  · exact mul_nonneg (Real.exp_pos _).le (tilted_nonneg hx _ g)

theorem sum_tilted_pos {x : ℝ} (hx : 0 < x) (b : ℝ) :
    0 < ∑ g : Site ℓ r → G, tilted x b g :=
  sum_pos (fun g _ ↦ prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ by split_ifs <;> positivity)
    (pow_pos (Real.exp_pos _) _)) univ_nonempty

/-! ### Large tori -/

/-- The volume wins. -/
theorem eventually_volume {κ : ℝ} (hκ : 0 < κ) (c ε : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, 2 + 4 * (2 * ℓ : ℝ) ^ 2 * c - κ * (2 * ℓ) ^ 3 ≤ ε := by
  have h1 : Tendsto (fun ℓ : ℕ ↦ κ * (2 * (ℓ : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).const_mul_atTop hκ
  filter_upwards [h1.eventually (eventually_ge_atTop (4 * c + 2 + |ε|)),
    eventually_ge_atTop 1] with ℓ h2 h3
  have h4 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h3
  have h5 : (1 : ℝ) ≤ (2 * ℓ : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * ℓ : ℝ) ^ 2)
  have h7 : 2 + |ε| ≤ (2 * ℓ : ℝ) ^ 2 * (2 + |ε|) :=
    le_mul_of_one_le_left (by positivity) h5
  have h8 := neg_abs_le ε
  nlinarith

section Limit

variable {a b b' s : ℝ} {l l' : ℕ → ℝ}

/-- The pressures at two couplings. -/
theorem eventually_sum_le (ha : 0 < a)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b' * flatNumber L h) (l' L) φ) (ℓ : ℕ) [NeZero ℓ] :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b' g ≤
        Real.exp (2 * ℓ * (l' (2 * ℓ) - l (2 * ℓ)) + 2 +
          4 * (2 * ℓ) ^ 2 * Real.log (Fintype.card G)) *
            ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b g := by
  obtain ⟨φ, hφ⟩ := hl (2 * ℓ)
  obtain ⟨φ', hφ'⟩ := hl' (2 * ℓ)
  filter_upwards [eventually_log_sum ha hφ one_pos, eventually_log_sum ha hφ' one_pos,
    eventually_gt_atTop 0] with r h1 h2 hr _
  have hx : 0 < (r : ℝ)⁻¹ * (a / Fintype.card G) := by
    have := Nat.cast_pos (α := ℝ).2 hr
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have h3 := sum_tilted_pos (G := G) (ℓ := ℓ) (r := r) hx b
  have h4 := sum_tilted_pos (G := G) (ℓ := ℓ) (r := r) hx b'
  have h5 := abs_le.1 (h1 : |Real.log (∑ g : Site ℓ r → G, tilted _ b g) - _| ≤ _)
  have h6 := abs_le.1 (h2 : |Real.log (∑ g : Site ℓ r → G, tilted _ b' g) - _| ≤ _)
  rw [card_conf] at h5 h6
  rw [← Real.log_le_log_iff h4 (mul_pos (Real.exp_pos _) h3), Real.log_mul (Real.exp_pos _).ne'
    h3.ne', Real.log_exp]
  simp only [tilted]
  linarith [h5.1, h6.2]

open scoped Classical in
/-- **Above the corner the density is not small.** Let the difference of the pressures at `b' < b`
be at least `3/4 (b - b')`. Then the density is at most `1/4` with a small probability only, at all
couplings between `b` and `2 b - b'`: first the torus is large, and then the number of the steps. -/
theorem eventually_low (ha : 0 < a)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l L - l' L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b' < b)
    (hsb : 3 / 4 * (b - b') ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ b₁, b ≤ b₁ →
      b₁ ≤ b + (b - b') → ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then
        tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g else 0) ≤
          ε * ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g := by
  have h2 : Tendsto (fun ℓ : ℕ ↦ 2 * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun ℓ ↦ by simp only [id]; omega) tendsto_id
  have h3 := (hs.comp h2).eventually (lt_mem_nhds (show 5 / 8 * (b - b') < s by linarith))
  filter_upwards [h3, eventually_volume (κ := (b - b') / 8) (by linarith)
    (Real.log (Fintype.card G)) (Real.log ε), eventually_ge_atTop 1] with ℓ h4 h5 h6 _
  filter_upwards [eventually_sum_le ha hl hl' ℓ, eventually_gt_atTop 0] with r h7 hr _ b₁ h8 h9
  have hx : 0 ≤ (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  set x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  have hL : (0 : ℝ) < 2 * ℓ := by
    have : (0 : ℝ) < ℓ := Nat.cast_pos.2 h6
    positivity
  simp only [Function.comp_apply] at h4
  push_cast at h4
  rw [lt_div_iff₀ (by positivity)] at h4
  refine (sum_low_le hx (hb.le.trans h8)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left (sum_tilted_mono hx h8)
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun g _ ↦ tilted_nonneg hx _ g)
  rw [← Real.le_log_iff_exp_le hε]
  refine le_trans ?_ h5
  have h10 : (b₁ - b') * (2 * ℓ : ℝ) ^ 3 ≤ 2 * (b - b') * (2 * ℓ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h11 := mul_le_mul_of_nonneg_left h4.le hL.le
  nlinarith

open scoped Classical in
/-- **Below the corner the density is not large.** Let the difference of the pressures at `b < b'`
be at most `1/4 (b' - b)`. Then the density is at least `3/4` with a small probability only, at all
couplings between `b - (b' - b)/2` and `b`. -/
theorem eventually_high (ha : 0 < a)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop a (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l' L - l L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b < b')
    (hsb : s ≤ 1 / 4 * (b' - b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ b₁, b₁ ≤ b →
      b - (b' - b) / 2 ≤ b₁ → ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then
        tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g else 0) ≤
          ε * ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g := by
  have h2 : Tendsto (fun ℓ : ℕ ↦ 2 * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun ℓ ↦ by simp only [id]; omega) tendsto_id
  have h3 := (hs.comp h2).eventually (gt_mem_nhds (show s < 3 / 8 * (b' - b) by linarith))
  filter_upwards [h3, eventually_volume (κ := (b' - b) / 4) (by linarith)
    (Real.log (Fintype.card G)) (Real.log ε), eventually_ge_atTop 1] with ℓ h4 h5 h6 _
  filter_upwards [eventually_sum_le ha hl hl' ℓ, eventually_gt_atTop 0] with r h7 hr _ b₁ h8 h9
  have hx : 0 ≤ (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  set x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  have hL : (0 : ℝ) < 2 * ℓ := by
    have : (0 : ℝ) < ℓ := Nat.cast_pos.2 h6
    positivity
  simp only [Function.comp_apply] at h4
  push_cast at h4
  rw [div_lt_iff₀ (by positivity)] at h4
  refine (sum_high_le hx (h8.trans hb.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left (sum_tilted_le hx h8)
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun g _ ↦ tilted_nonneg hx _ g)
  rw [← Real.le_log_iff_exp_le hε]
  refine le_trans ?_ h5
  have h10 : (b - b₁) * (2 * ℓ : ℝ) ^ 3 ≤ (b' - b) / 2 * (2 * ℓ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h11 := mul_le_mul_of_nonneg_left h4.le hL.le
  nlinarith

end Limit

/-! ### The numbers of steps -/

/-- **A slab for a unit of time.** Let a unit of time have `m + 1` steps, and let the couplings of
the random clusters be `α e^t` in space and `β e^{-t}` in time. A slab with `r` steps has the
electric coupling `A` at some `t` near `t₀`, and its magnetic coupling is near
`A β e^{-2 t₀} / α`. The number `r / (m + 1)` is between `σ` and `σ + 1`, `σ = A / (α e^{t₀})`. -/
theorem eventually_steps {A α β t₀ σ d lo hi : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hσ : σ = A / (α * Real.exp t₀)) (hd : 0 < d)
    (hlo : lo < A * (β * Real.exp (-t₀)) / (α * Real.exp t₀))
    (hhi : A * (β * Real.exp (-t₀)) / (α * Real.exp t₀) < hi) {p : ℕ → Prop}
    (hp : ∀ᶠ r in atTop, p r) :
    ∀ᶠ m : ℕ in atTop, ∃ (r : ℕ) (t b₁ : ℝ), 0 < r ∧ p r ∧ |t - t₀| < d ∧ lo < b₁ ∧ b₁ < hi ∧
      A / r = α * Real.exp t / ((m + 1 : ℕ) : ℝ) ∧
        Real.exp (b₁ / r) = 1 + β * Real.exp (-t) / ((m + 1 : ℕ) : ℝ) ∧
          σ * ((m + 1 : ℕ) : ℝ) ≤ r ∧ (r : ℝ) ≤ (σ + 1) * ((m + 1 : ℕ) : ℝ) := by
  have he := Real.exp_pos t₀
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  set R : ℕ → ℕ := fun m ↦ ⌈σ * ((m + 1 : ℕ) : ℝ)⌉₊ with hR
  have hR1 : Tendsto R atTop atTop := tendsto_nat_ceil_atTop.comp (h0.const_mul_atTop hσ0)
  set y : ℕ → ℝ := fun m ↦ R m / ((m + 1 : ℕ) : ℝ) with hy
  have hy1 : Tendsto y atTop (𝓝 σ) := (tendsto_nat_ceil_mul_div_atTop hσ0.le).comp h0
  have hy0 : ∀ m, 0 < y m := fun m ↦
    div_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))) (by positivity)
  have ht : Tendsto (fun m ↦ Real.log (A / (α * y m))) atTop (𝓝 t₀) := by
    have h1 : A / (α * σ) = Real.exp t₀ := by
      rw [hσ]
      field_simp
    have h2 := (tendsto_const_nhds.div (hy1.const_mul α) (by positivity) :
      Tendsto (fun m ↦ A / (α * y m)) atTop (𝓝 (A / (α * σ)))).log (by rw [h1]; exact he.ne')
    rwa [h1, Real.log_exp] at h2
  have hb : Tendsto (fun m ↦ y m * (((m + 1 : ℕ) : ℝ) *
      Real.log (1 + β * (α * y m / A) / ((m + 1 : ℕ) : ℝ)))) atTop
        (𝓝 (A * (β * Real.exp (-t₀)) / (α * Real.exp t₀))) := by
    have h1 : Tendsto (fun z : ℝ ↦ z * (β * (α * (⌈σ * z⌉₊ / z) / A) / z)) atTop
        (𝓝 (β * (α * σ / A))) := by
      refine ((((tendsto_nat_ceil_mul_div_atTop hσ0.le).const_mul α).div_const A).const_mul
        β).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with z hz
      field_simp
    have h2 := hy1.mul ((Real.tendsto_mul_log_one_add_of_tendsto h1).comp h0)
    have h3 : A * (β * Real.exp (-t₀)) / (α * Real.exp t₀) = σ * (β * (α * σ / A)) := by
      rw [hσ, Real.exp_neg]
      field_simp
    rw [h3]
    exact h2
  filter_upwards [hR1.eventually hp, ht.eventually (Metric.ball_mem_nhds t₀ hd),
    hb.eventually (lt_mem_nhds hlo), hb.eventually (gt_mem_nhds hhi)] with m h1 h2 h3 h4
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hr : 0 < R m := Nat.ceil_pos.2 (by positivity)
  have hrr : (0 : ℝ) < R m := Nat.cast_pos.2 hr
  have hym := hy0 m
  have hexp : Real.exp (Real.log (A / (α * y m))) = A / (α * y m) :=
    Real.exp_log (by positivity)
  refine ⟨R m, Real.log (A / (α * y m)), _, hr, h1, h2, h3, h4, ?_, ?_, Nat.le_ceil _, ?_⟩
  · rw [hexp, hy]
    field_simp
  · rw [Real.exp_neg, hexp, inv_div]
    have h5 : 0 < 1 + β * (α * y m / A) / ((m + 1 : ℕ) : ℝ) := by positivity
    have h6 : y m * (((m + 1 : ℕ) : ℝ) *
        Real.log (1 + β * (α * y m / A) / ((m + 1 : ℕ) : ℝ))) / R m =
          Real.log (1 + β * (α * y m / A) / ((m + 1 : ℕ) : ℝ)) := by
      have h7 : y m * ((m + 1 : ℕ) : ℝ) = R m := div_mul_cancel₀ _ hm.ne'
      rw [← mul_assoc, h7, mul_div_cancel_left₀ _ hrr.ne']
    rw [h6, Real.exp_log h5]
  · have h5 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ σ * ((m + 1 : ℕ) : ℝ))).le
    have h6 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    refine h5.trans ?_
    linarith

end LGT.HistoryCells

end
