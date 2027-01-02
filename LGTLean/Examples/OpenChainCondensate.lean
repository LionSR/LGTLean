/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OpenStaggeredChain
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The bulk limit of the free condensate

For free staggered fermions of mass `m` on the open chain of `N = 2 K` sites, with `x = 1 / (ga)²`
and `μ = 2 √x m / g` as in arXiv:1310.4118v1, line 132, the condensate `(√x / N) ⟨ψ†βψ⟩` converges
for `N → ∞` to `-(m / πg) (1 + m²/(g²x))^{-1/2} K(1 / (1 + m²/(g²x)))` for each colour, with `K` the
complete elliptic integral of the first kind. This is `eq:freecondbulk` of arXiv:1310.4118v1 with
the opposite sign. The error is at most `3 √x / (2 N)`
(`LGT.OpenChain.abs_expect_massSign_add_le`). In the continuum limit `x → ∞` the bulk value diverges
as `(1 / 2π) (m / g) log x`, and the difference is bounded by an explicit constant
(`LGT.OpenChain.abs_bulkCondensate_sub_log_le`).

**Local fix (sign of the condensate):** see `docs/paper-gaps/bccjs13_free_condensate_sign.tex`.
-/

open MeasureTheory Set
open scoped Real

noncomputable section

namespace LGT

namespace OpenChain

/-- **Comparison of a sum with an integral** for a monotone function `F` with values in `[0, M]` on
`[0, b]`, at the points `2 b q / (2 K + 1)`, `q = 1, …, K`. This mentions no gauge theory and
belongs in QICLean. -/
theorem abs_sum_sub_integral_le {F : ℝ → ℝ} {b M : ℝ} (hb : 0 < b) (hF : MonotoneOn F (Icc 0 b))
    (h0 : ∀ y ∈ Icc 0 b, 0 ≤ F y) (hM : ∀ y ∈ Icc 0 b, F y ≤ M) (K : ℕ) :
    |∑ q ∈ Finset.range K, F ((q + 1) * (2 * b) / (2 * K + 1)) -
      K / b * ∫ y in 0..b, F y| ≤ 3 / 2 * M := by
  set h : ℝ := 2 * b / (2 * K + 1) with hh
  have hK : (0 : ℝ) < 2 * K + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hKh : K * h = b - h / 2 := by rw [hh]; field_simp; ring
  have hKb : K * h ≤ b := by linarith
  have hKh0 : 0 ≤ K * h := by positivity
  have hm : MonotoneOn (fun y ↦ F (y * h)) (Icc ((0 : ℕ) : ℝ) (K : ℕ)) := fun y hy z hz hyz ↦ by
    rw [Nat.cast_zero] at hy hz
    have hz1 : z * h ≤ K * h := mul_le_mul_of_nonneg_right hz.2 hh0.le
    have hy1 : y * h ≤ K * h := mul_le_mul_of_nonneg_right hy.2 hh0.le
    exact hF ⟨mul_nonneg hy.1 hh0.le, hy1.trans hKb⟩ ⟨mul_nonneg hz.1 hh0.le, hz1.trans hKb⟩
      (mul_le_mul_of_nonneg_right hyz hh0.le)
  have h1 := hm.sum_le_integral_Ico (Nat.zero_le K)
  have h2 := hm.integral_le_sum_Ico (Nat.zero_le K)
  rw [Nat.Ico_zero_eq_range, Nat.cast_zero, intervalIntegral.integral_comp_mul_right _ hh0.ne',
    zero_mul, smul_eq_mul] at h1 h2
  have hi : ∀ c ∈ Icc 0 b, ∀ d ∈ Icc 0 b, IntervalIntegrable F volume c d := fun c hc d hd ↦
    (hF.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have m0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have mb : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have mK : K * h ∈ Icc 0 b := ⟨hKh0, hKb⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 m0 _ mK) (hi _ mK b mb)
  have h4 : 0 ≤ ∫ y in (K * h)..b, F y :=
    intervalIntegral.integral_nonneg hKb fun y hy ↦ h0 y ⟨hKh0.trans hy.1, hy.2⟩
  have h5 : ∫ y in (K * h)..b, F y ≤ M * (h / 2) := by
    refine (intervalIntegral.integral_mono_on hKb (hi _ mK b mb) intervalIntegrable_const
      fun y hy ↦ hM y ⟨hKh0.trans hy.1, hy.2⟩).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hKh]
    ring
  have h6 : 0 ≤ ∫ y in 0..b, F y := intervalIntegral.integral_nonneg hb.le h0
  have h7 : ∫ y in 0..b, F y ≤ M * b := by
    refine (intervalIntegral.integral_mono_on hb.le (hi 0 m0 b mb) intervalIntegrable_const
      hM).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h8 := (Finset.sum_range_succ (fun q : ℕ ↦ F (q * h)) K).symm.trans
    (Finset.sum_range_succ' (fun q : ℕ ↦ F (q * h)) K)
  rw [Nat.cast_zero, zero_mul] at h8
  have h9 : ∑ q ∈ Finset.range K, F ((q + 1) * (2 * b) / (2 * K + 1)) =
      ∑ q ∈ Finset.range K, F ((q + 1 : ℕ) * h) := Finset.sum_congr rfl fun q _ ↦ by
    rw [hh]; push_cast; ring_nf
  have e1 : h⁻¹ * ∫ y in 0..(K * h), F y =
      K / b * (∫ y in 0..b, F y) + (∫ y in 0..b, F y) / (2 * b) - h⁻¹ * ∫ y in (K * h)..b, F y := by
    rw [← h3, hh]; field_simp; ring
  have e2 : h⁻¹ * ∫ y in (K * h)..b, F y ≤ M / 2 := by
    rw [inv_mul_le_iff₀ hh0]; linarith
  have e3 : 0 ≤ h⁻¹ * ∫ y in (K * h)..b, F y := by positivity
  have e4 : (∫ y in 0..b, F y) / (2 * b) ≤ M / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e5 : 0 ≤ (∫ y in 0..b, F y) / (2 * b) := by positivity
  rw [h9, abs_le]
  have := h0 0 m0
  have := hM _ mK
  constructor <;> linarith

/-- The complete elliptic integral of the first kind `K(u) = ∫_0^{π/2} (1 - u sin² θ)^{-1/2} dθ` as
a function of the parameter `u`. -/
def ellipticK (u : ℝ) : ℝ :=
  ∫ θ in 0..(π / 2), (√(1 - u * Real.sin θ ^ 2))⁻¹

/-- The bulk value of the free condensate, `a = m / g`. Source: arXiv:1310.4118v1,
`eq:freecondbulk`, line 168. -/
def bulkCondensate (a x : ℝ) : ℝ :=
  a / π * (√(1 + a ^ 2 / x))⁻¹ * ellipticK (1 / (1 + a ^ 2 / x))

theorem bulkCondensate_eq {a x : ℝ} (hx : 0 < x) : bulkCondensate a x =
    a / π * ∫ θ in 0..(π / 2), (√(a ^ 2 / x + Real.cos θ ^ 2))⁻¹ := by
  have h : 0 < 1 + a ^ 2 / x := by positivity
  rw [bulkCondensate, ellipticK, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 2
  funext θ
  rw [← mul_inv, ← Real.sqrt_mul h.le, Real.cos_sq']
  congr 2
  field_simp
  ring

/-- **The bulk limit of the free condensate** on the chain of `N = 2 K` sites with `C` colours, in
every unitary background, with an error bound: `(√x / N) ⟨ψ†βψ⟩` differs from `-C Σ_bulk(m/g, x)` by
at most `3 C √x / (2 N)`. The mass is `μ = 2 √x m / g`. For one colour this is `eq:freecondbulk` of
arXiv:1310.4118v1 with the opposite sign. -/
theorem abs_expect_massSign_add_le {L K : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (hK : L + 1 = 2 * K) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) {u : Fin L → Matrix n n ℂ}
    (hu : ∀ e, u e ∈ Matrix.unitaryGroup n ℂ) {v : FermionFock.Fock (n × Fin (L + 1))} (hv : v ≠ 0)
    (h : FermionFock.oneBody (StaggeredDirac.hamiltonian (Schwinger.chain L)
        (fun e ↦ (x : ℂ) • u e) (chainStaggering L) (2 * √x * a)) v =
      (FermionFock.freeEnergy (StaggeredDirac.isSelfAdjoint_hamiltonian (Schwinger.chain L)
        (fun e ↦ (x : ℂ) • u e) (chainStaggering L) (2 * √x * a)) : ℂ) • v) :
    ‖(√x / (2 * K) : ℝ) * FermionFock.expect v
        (FermionFock.oneBody (StaggeredDirac.massSign n (chainStaggering L))) +
      (Fintype.card n * bulkCondensate a x : ℝ)‖ ≤ Fintype.card n * (3 * √x / (4 * K)) := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hμ : 0 < 2 * √x * a := by positivity
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by lia)
  let F : ℝ → ℝ := fun y ↦ 2 * √x * a / √((2 * √x * a) ^ 2 + 4 * x ^ 2 * Real.cos y ^ 2)
  have hF : MonotoneOn F (Icc 0 (π / 2)) := fun y hy z hz hyz ↦ by
    have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
      ⟨hz.1, by linarith [hz.2, Real.pi_pos]⟩ hyz
    have h2 := Real.cos_nonneg_of_mem_Icc (x := z) ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have hF1 : ∀ y, F y ≤ 1 := fun y ↦ div_le_one_of_le₀
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))) (Real.sqrt_nonneg _)
  have h1 := abs_sum_sub_integral_le (by positivity) hF (fun y _ ↦ by positivity)
    (fun y _ ↦ hF1 y) K
  have h2 : √x * ∫ y in 0..(π / 2), F y = π * bulkCondensate a x := by
    rw [bulkCondensate_eq hx, ← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    have h3 : (2 * √x * a) ^ 2 + 4 * x ^ 2 * Real.cos y ^ 2 =
        (2 * x) ^ 2 * (a ^ 2 / x + Real.cos y ^ 2) := by
      rw [mul_pow, mul_pow, hs2]; field_simp; ring
    have h4 : 0 < √(a ^ 2 / x + Real.cos y ^ 2) := by positivity
    change √x * (2 * √x * a / √((2 * √x * a) ^ 2 + 4 * x ^ 2 * Real.cos y ^ 2)) = _
    rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
    rw [hs2]
  rw [expect_massSign hK x _ hu hμ hv h, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have h5 : bulkCondensate a x = √x * (∫ y in 0..(π / 2), F y) / π := by
    rw [h2, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rw [mul_div_cancel₀ π two_ne_zero] at h1
  change |√x / (2 * K) * -(Fintype.card n *
    ∑ q ∈ Finset.range K, F ((q + 1) * π / (2 * K + 1))) + Fintype.card n * bulkCondensate a x| ≤ _
  rw [h5]
  generalize ∑ q ∈ Finset.range K, F ((q + 1) * π / (2 * K + 1)) = s at h1 ⊢
  generalize ∫ y in 0..(π / 2), F y = J at h1 ⊢
  have h6 : √x / (2 * K) * -(Fintype.card n * s) + Fintype.card n * (√x * J / π) =
      -(Fintype.card n * (√x / (2 * K)) * (s - K / (π / 2) * J)) := by
    field_simp
    ring
  rw [h6, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- **The logarithm in the continuum limit**: for `x ≥ (m/g)²` the bulk condensate differs from
`(1 / 2π) (m / g) log x` by at most `(m / πg) (|log (m / g)| + 3)`. Source: arXiv:1310.4118v1,
line 172. -/
theorem abs_bulkCondensate_sub_log_le {a x : ℝ} (ha : 0 < a) (hx : a ^ 2 ≤ x) :
    |bulkCondensate a x - a / (2 * π) * Real.log x| ≤ a / π * (|Real.log a| + 3) := by
  have hx0 : 0 < x := (by positivity : 0 < a ^ 2).trans_le hx
  set t := a / √x with ht
  have ht0 : 0 < t := by positivity
  have ht2 : a ^ 2 / x = t ^ 2 := by rw [ht, div_pow, Real.sq_sqrt hx0.le]
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le hx
  have hc : ∀ θ : ℝ, 0 < √(t ^ 2 + Real.cos θ ^ 2) := fun θ ↦ by positivity
  have c1 : Continuous fun θ ↦ (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ ↦ (hc θ).ne'
  have c2 : Continuous fun θ ↦ Real.sin θ * (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ := by fun_prop
  have h1 : ∫ θ in 0..(π / 2), Real.sin θ * (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ =
      Real.arsinh (1 / t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ ↦ -Real.arsinh (Real.cos θ / t)) (fun θ _ ↦ ?_)
      (c2.intervalIntegrable _ _)]
    · simp
    · have h2 : √(1 + (Real.cos θ / t) ^ 2) = √(t ^ 2 + Real.cos θ ^ 2) / t := by
        rw [← Real.sqrt_sq ht0.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq ht0.le]
        congr 1
        field_simp
      convert ((Real.hasDerivAt_cos θ).div_const t).arsinh.neg using 1
      rw [h2]
      have := hc θ
      simp only [smul_eq_mul]
      field_simp
  have hθ : ∀ θ ∈ Icc 0 (π / 2), 0 ≤ Real.sin θ ∧ 0 ≤ Real.cos θ := fun θ h ↦
    ⟨Real.sin_nonneg_of_mem_Icc ⟨h.1, by linarith [h.2, Real.pi_pos]⟩,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩⟩
  have h2 : Real.arsinh (1 / t) ≤ ∫ θ in 0..(π / 2), (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ := by
    rw [← h1]
    refine intervalIntegral.integral_mono_on (by positivity)
      (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _)
      fun θ _ ↦ mul_le_of_le_one_left (inv_nonneg.mpr (hc θ).le) (Real.sin_le_one θ)
  have h3 : ∫ θ in 0..(π / 2), (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ ≤ Real.arsinh (1 / t) + π / 2 := by
    have h4 : ∫ θ in 0..(π / 2), (Real.sin θ * (√(t ^ 2 + Real.cos θ ^ 2))⁻¹ + 1) =
        Real.arsinh (1 / t) + π / 2 := by
      rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _)
        intervalIntegrable_const, h1]
      simp
    rw [← h4]
    refine intervalIntegral.integral_mono_on (by positivity) (c1.intervalIntegrable _ _)
      ((c2.add continuous_const).intervalIntegrable _ _) fun θ hm ↦ ?_
    obtain ⟨hs, hcos⟩ := hθ θ hm
    have h5 : Real.cos θ ≤ √(t ^ 2 + Real.cos θ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg t))
    have h6 : 1 ≤ Real.sin θ + Real.cos θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_le_one θ, Real.cos_le_one θ]
    have := hc θ
    field_simp
    linarith
  have h4 : Real.arsinh (1 / t) = Real.log x / 2 - Real.log a + Real.log (1 + √(1 + t ^ 2)) := by
    have h5 : 1 / t + √(1 + (1 / t) ^ 2) = √x / a * (1 + √(1 + t ^ 2)) := by
      have h6 : 1 + (1 / t) ^ 2 = (1 + t ^ 2) / t ^ 2 := by field_simp; ring
      rw [h6, Real.sqrt_div (by positivity), Real.sqrt_sq ht0.le, ht]
      field_simp
    rw [Real.arsinh, h5, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) ha.ne', Real.log_sqrt hx0.le]
  have h5 : 0 ≤ Real.log (1 + √(1 + t ^ 2)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h6 : Real.log (1 + √(1 + t ^ 2)) ≤ 1.415 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  rw [bulkCondensate_eq hx0, ht2, show a / (2 * π) * Real.log x = a / π * (Real.log x / 2) by ring,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
  · linarith [le_abs_self (Real.log a)]
  · linarith [neg_abs_le (Real.log a), Real.pi_lt_d2]

end OpenChain

end LGT

end
