/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Villain approximation of the exponential of the cosine

The sum of Gaussians `V_γ(θ) = Σ_N e^{-γ (θ - 2πN)²/2}` over the integers approximates
`e^{-γ (1 - cos θ)}` for large `γ`: the difference tends to zero uniformly in `θ`. With the opposite
sign, `e^{γ (1 - cos θ)}` tends to infinity at every `θ` outside `2πℤ`, where `V_γ(θ)` tends to
zero.

In one period, `|θ| ≤ π`, the term `N = 0` differs from `e^{-γ (1 - cos θ)}` by at most `π⁴/(4γ)`,
since `0 ≤ θ²/2 - (1 - cos θ) ≤ θ⁴/2` and `1 - cos θ ≥ 2θ²/π²`; the other terms are exponentially
small.

**Local fix (sign of the exponent):** the source prints `e^{γ (1 - cos θ)}`. See
`docs/paper-gaps/bec23_villain_sign.tex`.

Source: Bender, Emonts and Cirac, arXiv:2304.05916, line 212.

## Main definitions

* `LGT.villainWeight` — `V_γ(θ)`.

## Main results

* `LGT.tendstoUniformly_exp_cos_sub_villainWeight` — **the Villain approximation**, uniformly in
  `θ`.
* `LGT.tendsto_villainWeight_zero`, `LGT.tendsto_exp_cos_printed` — the two sides of the printed
  relation at `θ ∉ 2πℤ`.
-/

open Filter Real Topology

noncomputable section

namespace LGT

/-- **The Villain weight** `V_γ(θ) = Σ_N e^{-γ (θ - 2πN)²/2}`. -/
def villainWeight (γ θ : ℝ) : ℝ :=
  ∑' N : ℤ, exp (-(γ * (θ - 2 * π * N) ^ 2 / 2))

theorem villainWeight_add_zsmul (γ θ : ℝ) (k : ℤ) :
    villainWeight γ (θ + k • (2 * π)) = villainWeight γ θ := by
  rw [villainWeight, villainWeight, ← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun N ↦ ?_
  congr 4
  simp only [Equiv.coe_addRight, zsmul_eq_mul]
  push_cast
  ring

/-- The exponent `1 - cos θ` against its quadratic approximation. -/
theorem sq_div_two_sub_le (θ : ℝ) : θ ^ 2 / 2 - (1 - cos θ) ≤ θ ^ 4 / 2 := by
  rcases le_or_gt |θ| 1 with h | h
  · have h1 := (abs_le.mp (cos_bound h)).2
    rw [show |θ| ^ 4 = θ ^ 4 from (Even.pow_abs ⟨2, rfl⟩ θ)] at h1
    nlinarith [pow_nonneg (sq_nonneg θ) 2]
  · have h1 : 1 ≤ θ ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [cos_le_one θ, mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr h1)]

/-- The term `N = 0` in one period. -/
theorem abs_exp_cos_sub_gaussian_le {γ θ : ℝ} (hγ : 0 < γ) (hθ : |θ| ≤ π) :
    |exp (-(γ * (1 - cos θ))) - exp (-(γ * θ ^ 2 / 2))| ≤ π ^ 4 / 4 / γ := by
  have h1 : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have h2 := cos_le_one_sub_mul_cos_sq hθ
  have h3 := sq_div_two_sub_le θ
  set a := γ * (1 - cos θ) with ha
  set b := γ * θ ^ 2 / 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hab)))]
  have h4 : exp (-a) - exp (-b) ≤ (b - a) * exp (-a) := by
    have h := add_one_le_exp (-(b - a))
    have h' : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← exp_add]; ring_nf
    rw [h']
    nlinarith [exp_pos (-a)]
  have h5 : b - a ≤ (γ * θ ^ 2) ^ 2 / (2 * γ) := by
    rw [le_div_iff₀ (by positivity), ha, hb]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * γ ^ 2)]
  -- `y² e^{-2y/π²} ≤ π⁴/2` for `y = γ θ²`
  set y := γ * θ ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h6 : 2 / π ^ 2 * y ≤ a := by
    rw [ha, hy]
    nlinarith
  have h7 := quadratic_le_exp_of_nonneg (x := 2 / π ^ 2 * y) (by positivity)
  have h8 : y ^ 2 * exp (-a) ≤ π ^ 4 / 2 := by
    have h9 : (2 / π ^ 2 * y) ^ 2 / 2 ≤ exp a := by
      have := exp_le_exp.mpr h6
      nlinarith [(by positivity : 0 ≤ 2 / π ^ 2 * y)]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos a)]
    have hπ : (0 : ℝ) < π ^ 4 := by positivity
    calc y ^ 2 = π ^ 4 / 2 * ((2 / π ^ 2 * y) ^ 2 / 2) := by field_simp
      _ ≤ _ := by gcongr
  calc exp (-a) - exp (-b) ≤ (b - a) * exp (-a) := h4
    _ ≤ y ^ 2 / (2 * γ) * exp (-a) := by gcongr
    _ = y ^ 2 * exp (-a) / (2 * γ) := by ring
    _ ≤ π ^ 4 / 2 / (2 * γ) := by gcongr
    _ = π ^ 4 / 4 / γ := by field_simp; norm_num

theorem summable_exp_neg_abs_int : Summable fun N : ℤ ↦ exp (-(π ^ 2 / 2 * |(N : ℝ)|)) := by
  have h : Summable fun n : ℕ ↦ exp (-(π ^ 2 / 2 * (n : ℝ))) :=
    (summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < π ^ 2 / 2))).congr
      fun n ↦ by ring_nf
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

/-- The terms `N ≠ 0` in one period are exponentially small. -/
theorem gaussian_term_le {γ θ : ℝ} (hγ : 1 ≤ γ) (hθ : |θ| ≤ π) {N : ℤ} (hN : N ≠ 0) :
    exp (-(γ * (θ - 2 * π * N) ^ 2 / 2)) ≤
      exp (-((γ - 1) * (π ^ 2 / 2))) * exp (-(π ^ 2 / 2 * |(N : ℝ)|)) := by
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
  have h1 : π * |(N : ℝ)| ≤ |θ - 2 * π * N| := by
    have h2 := abs_sub_abs_le_abs_sub (2 * π * N : ℝ) θ
    rw [abs_sub_comm, abs_mul, abs_of_pos two_pi_pos] at h2
    nlinarith [pi_pos]
  have h3 : π ^ 2 * |(N : ℝ)| ≤ (θ - 2 * π * N) ^ 2 := by
    rw [← sq_abs (θ - _)]
    calc π ^ 2 * |(N : ℝ)| ≤ (π * |(N : ℝ)|) ^ 2 := by
          rw [mul_pow]
          gcongr
          nlinarith
      _ ≤ _ := by gcongr
  have h4 : γ * (π ^ 2 * |(N : ℝ)|) ≤ γ * (θ - 2 * π * N) ^ 2 := by gcongr
  have h5 : (γ - 1) * π ^ 2 * 1 ≤ (γ - 1) * π ^ 2 * |(N : ℝ)| := by
    have := sub_nonneg.mpr hγ
    gcongr
  linarith

/-- The Villain weight in one period is the term `N = 0` up to an exponentially small error. -/
theorem abs_villainWeight_sub_le {γ θ : ℝ} (hγ : 1 ≤ γ) (hθ : |θ| ≤ π) :
    |villainWeight γ θ - exp (-(γ * θ ^ 2 / 2))| ≤
      exp (-((γ - 1) * (π ^ 2 / 2))) * ∑' N : ℤ, exp (-(π ^ 2 / 2 * |(N : ℝ)|)) := by
  have hs := summable_exp_neg_abs_int.mul_left (exp (-((γ - 1) * (π ^ 2 / 2))))
  set g : ℤ → ℝ := fun N ↦ if N = 0 then 0 else exp (-(γ * (θ - 2 * π * N) ^ 2 / 2)) with hg
  have hg0 : ∀ N, 0 ≤ g N := fun N ↦ by rw [hg]; dsimp only; split_ifs <;> positivity
  have hle : ∀ N, g N ≤ exp (-((γ - 1) * (π ^ 2 / 2))) * exp (-(π ^ 2 / 2 * |(N : ℝ)|)) :=
    fun N ↦ by
      rw [hg]
      dsimp only
      split_ifs with h
      · positivity
      · exact gaussian_term_le hγ hθ h
  have hgs : Summable g := hs.of_nonneg_of_le hg0 hle
  have hsum : HasSum (fun N : ℤ ↦ exp (-(γ * (θ - 2 * π * N) ^ 2 / 2)))
      (exp (-(γ * θ ^ 2 / 2)) + ∑' N, g N) := by
    refine ((hasSum_ite_eq (0 : ℤ) (exp (-(γ * θ ^ 2 / 2)))).add hgs.hasSum).congr_fun fun N ↦ ?_
    rw [hg]
    dsimp only
    split_ifs with h
    · subst h; simp
    · simp
  rw [villainWeight, hsum.tsum_eq, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg hg0),
    ← tsum_mul_left]
  exact hgs.tsum_le_tsum hle hs

/-- **The Villain approximation**: `e^{-γ (1 - cos θ)} - Σ_N e^{-γ (θ - 2πN)²/2}` tends to zero as
`γ → ∞`, uniformly in `θ`. The source prints the exponent `+γ (1 - cos θ)`
(arXiv:2304.05916, line 212). -/
theorem tendstoUniformly_exp_cos_sub_villainWeight :
    TendstoUniformly (fun γ θ ↦ exp (-(γ * (1 - cos θ))) - villainWeight γ θ) (fun _ ↦ 0)
      atTop := by
  set S := ∑' N : ℤ, exp (-(π ^ 2 / 2 * |(N : ℝ)|))
  have h1 : Tendsto (fun γ : ℝ ↦ π ^ 4 / 4 / γ + exp (-((γ - 1) * (π ^ 2 / 2))) * S) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun γ : ℝ ↦ (γ - 1) * (π ^ 2 / 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_mul_const (by positivity)
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
      ((tendsto_exp_neg_atTop_nhds_zero.comp h2).mul_const S)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  filter_upwards [h1.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with γ h2 hγ θ
  -- reduction to one period
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |θ + k • (2 * π)| ≤ π := by
    refine ⟨-toIocDiv two_pi_pos (-π) θ, ?_⟩
    have h3 := toIocMod_mem_Ioc two_pi_pos (-π) θ
    rw [toIocMod, sub_eq_add_neg, ← neg_smul] at h3
    exact abs_le.mpr ⟨h3.1.le, by linarith [h3.2]⟩
  have h4 : cos (θ + k • (2 * π)) = cos θ := by
    rw [zsmul_eq_mul, cos_add_int_mul_two_pi]
  have h5 := abs_exp_cos_sub_gaussian_le (zero_lt_one.trans_le hγ) hk
  have h6 := abs_villainWeight_sub_le hγ hk
  rw [h4] at h5
  rw [villainWeight_add_zsmul] at h6
  rw [dist_zero_left, norm_eq_abs]
  refine lt_of_le_of_lt ?_ h2
  refine le_trans ?_ (add_le_add h5 h6)
  rw [← abs_neg (villainWeight γ θ - _)]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  ring

/-- At every `θ` outside `2πℤ` the Villain weight tends to zero. -/
theorem tendsto_villainWeight_zero {θ : ℝ} (hθ : cos θ ≠ 1) :
    Tendsto (fun γ ↦ villainWeight γ θ) atTop (𝓝 0) := by
  have h1 : 0 < 1 - cos θ := sub_pos.mpr ((cos_le_one θ).lt_of_ne hθ)
  have h2 := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const h1)
  simpa using h2.sub (tendstoUniformly_exp_cos_sub_villainWeight.tendsto_at θ)

/-- **The left side of the printed relation** tends to infinity at every `θ` outside `2πℤ`, where
the right side tends to zero (`LGT.tendsto_villainWeight_zero`).
Source: arXiv:2304.05916, line 212. -/
theorem tendsto_exp_cos_printed {θ : ℝ} (hθ : cos θ ≠ 1) :
    Tendsto (fun γ : ℝ ↦ exp (γ * (1 - cos θ))) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (sub_pos.mpr ((cos_le_one θ).lt_of_ne hθ)))

end LGT

end
