/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.QSixJHalf
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The rate at which the `F`-matrices of `SU(2)_k` with a spin `1/2` converge

For all spins and all levels, `|F_k - F| ≤ 2 (π s / (k + 2))²` with `s = (a + b + c) / 2 + 2` for
the doubled spins `a, b, c` (`abs_qF_half_sub_le`), where `F_k` and `F` are the elements
`F^{a b c}_{1/2 c' b'}` of the `F`-matrices of `SU(2)_k` and of `SU(2)` (arXiv:2304.02527, equations
`eq:F-matrices` and `eq:F_SU(2)`). No admissibility at the level `k` is assumed: a spin that is not
admissible is of the order `k`, and the bound is then trivial.

*Proof.* The squares are `[p][q] / ([r][t])` and `p q / (r t)` with the same `p, q, r, t ≤ s`
(`exists_qF_half_eq`). As `[n] = n sinc(n θ) / sinc θ`, `θ = π / (k + 2)`, their quotient is a
quotient of four values of `sinc` on `[0, s θ]`, which lie between `1 - (s θ)² / 4` and `1`. The
signs of `F_k` and `F` agree.
-/

open Finset Filter Topology TauCeti.SU2

namespace LGT.QDeformed

/-- The sign of an `F`-matrix element for which Racah's sum has the single term `n` does not depend
on the level. -/
theorem qF_sign_of_single {k a b c d e f n t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℕ}
    (h1 : IsLevelTriad k a b c) (h2 : IsLevelTriad k a e f) (h3 : IsLevelTriad k d b f)
    (h4 : IsLevelTriad k d e c)
    (e₁ : (a + b + c) / 2 + t₁ = n) (e₂ : (a + e + f) / 2 + t₂ = n)
    (e₃ : (d + b + f) / 2 + t₃ = n) (e₄ : (d + e + c) / 2 + t₄ = n)
    (e₅ : n + t₅ = (a + b + d + e) / 2) (e₆ : n + t₆ = (b + c + e + f) / 2)
    (e₇ : n + t₇ = (c + a + f + d) / 2) (hα : t₁ = 0 ∨ t₂ = 0 ∨ t₃ = 0 ∨ t₄ = 0)
    (hβ : t₅ = 0 ∨ t₆ = 0 ∨ t₇ = 0) (hnk : n ≤ k) (h₅ : t₅ ≤ k) (h₆ : t₆ ≤ k) (h₇ : t₇ ≤ k) :
    0 ≤ (-1) ^ ((a + b + d + e) / 2 + n) * qF k a b c d e f := by
  have hsum := sum_qSixJTerm_of_single (k := k) e₁ e₂ e₃ e₄ e₅ e₆ e₇ hα hβ
  rw [qF, qSixJ, ite_eq_left ⟨h1, h2, h3, h4⟩, hsum]
  have hsq (m : ℕ) : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have hpos : 0 ≤ qFact k (n + 1) / (qFact k t₁ * qFact k t₂ * qFact k t₃ * qFact k t₄ *
      qFact k t₅ * qFact k t₆ * qFact k t₇) := by
    have hp {m : ℕ} (hm : m ≤ k + 1) := qFact_pos hm
    have l₁ : t₁ ≤ n := e₁ ▸ Nat.le_add_left _ _
    have l₂ : t₂ ≤ n := e₂ ▸ Nat.le_add_left _ _
    have l₃ : t₃ ≤ n := e₃ ▸ Nat.le_add_left _ _
    have l₄ : t₄ ≤ n := e₄ ▸ Nat.le_add_left _ _
    clear hsum e₁ e₂ e₃ e₄ e₅ e₆ e₇ hα hβ h1 h2 h3 h4
    exact (div_pos (hp (by omega)) (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (hp (by omega)) (hp (by omega))) (hp (by omega))) (hp (by omega))) (hp (by omega)))
      (hp (by omega))) (hp (by omega)))).le
  have htri : 0 ≤ Real.sqrt (qNum k (c + 1) * qNum k (f + 1)) * (qTriangle k a b c *
      qTriangle k a e f * qTriangle k d b f * qTriangle k d e c) := by
    unfold qTriangle
    positivity
  rw [pow_add]
  convert mul_nonneg htri hpos using 1
  calc _ = ((-1 : ℝ) ^ ((a + b + d + e) / 2) * (-1) ^ ((a + b + d + e) / 2)) *
        ((-1) ^ n * (-1) ^ n) * (Real.sqrt (qNum k (c + 1) * qNum k (f + 1)) * (qTriangle k a b c *
          qTriangle k a e f * qTriangle k d b f * qTriangle k d e c) *
        (qFact k (n + 1) / (qFact k t₁ * qFact k t₂ * qFact k t₃ * qFact k t₄ *
          qFact k t₅ * qFact k t₆ * qFact k t₇))) := by ring
    _ = _ := by rw [hsq, hsq, one_mul, one_mul]

/-- **The matrix elements with a spin `1/2` in terms of four `q`-numbers**, with the same four
numbers and the same sign for all large levels. -/
theorem exists_qF_half_eq {a b c b' c' : ℕ} (h1 : IsTriad a b c) (h2 : IsTriad a c' b')
    (h3 : IsTriad 1 b b') (h4 : IsTriad 1 c' c) :
    ∃ p q r t m : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ 1 ≤ t ∧ p ≤ (a + b + c) / 2 + 2 ∧
      q ≤ (a + b + c) / 2 + 2 ∧ r ≤ (a + b + c) / 2 + 2 ∧ t ≤ (a + b + c) / 2 + 2 ∧
      ∀ k, (a + b + c) / 2 + 2 ≤ k →
        qF k a b c 1 c' b' ^ 2 = qNum k p * qNum k q / (qNum k r * qNum k t) ∧
          0 ≤ (-1) ^ m * qF k a b c 1 c' b' := by
  rw [isTriad_iff] at h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨s, hs⟩⟩ := id h1
  obtain ⟨-, -, -, ⟨s₂, hs₂⟩⟩ := id h2
  obtain ⟨-, -, -, ⟨s₃, hs₃⟩⟩ := id h3
  obtain ⟨-, -, -, ⟨s₄, hs₄⟩⟩ := id h4
  rcases (show b' = b + 1 ∨ b = b' + 1 by omega) with rfl | rfl <;>
    rcases (show c' = c + 1 ∨ c = c' + 1 by omega) with rfl | rfl
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z ∧ b = x + z ∧ c = x + y :=
      ⟨s - a, s - b, s - c, by omega, by omega, by omega⟩
    refine ⟨x + 1, x + y + z + 2, x + z + 1, x + y + 2,
      (y + z + (x + z) + 1 + (x + y + 1)) / 2 + (x + y + z + 1),
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun k hk ↦ ⟨qF_half_sq_up_up (by omega), ?_⟩⟩
    exact qF_sign_of_single (n := x + y + z + 1)
        (t₁ := 1) (t₂ := 0) (t₃ := y) (t₄ := z) (t₅ := 0) (t₆ := x) (t₇ := 0)
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + 1 + z ∧ b = x + z ∧ c' = x + y :=
      ⟨s - a, s - b - 1, s - c' - 1, by omega, by omega, by omega⟩
    refine ⟨z + 1, y + 1, x + z + 1, x + y + 1,
      (y + 1 + z + (x + z) + 1 + (x + y)) / 2 + (x + y + z + 1),
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun k hk ↦ ⟨qF_half_sq_up_down (by omega), ?_⟩⟩
    exact qF_sign_of_single (n := x + y + z + 1)
        (t₁ := 0) (t₂ := 0) (t₃ := y) (t₄ := z) (t₅ := 0) (t₆ := x) (t₇ := 1)
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z + 1 ∧ b' = x + z ∧ c = x + y :=
      ⟨s - a, s - b' - 1, s - c - 1, by omega, by omega, by omega⟩
    refine ⟨z + 1, y + 1, x + z + 2, x + y + 2,
      (y + z + 1 + (x + z + 1) + 1 + (x + y + 1)) / 2 + (x + y + z + 1),
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun k hk ↦ ⟨qF_half_sq_down_up (by omega), ?_⟩⟩
    exact qF_sign_of_single (n := x + y + z + 1)
        (t₁ := 0) (t₂ := 0) (t₃ := y) (t₄ := z) (t₅ := 1) (t₆ := x) (t₇ := 0)
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z ∧ b' = x + z ∧ c' = x + y :=
      ⟨s - a - 1, s - b' - 1, s - c' - 1, by omega, by omega, by omega⟩
    refine ⟨x + 1, x + y + z + 2, x + z + 2, x + y + 1,
      (y + z + (x + z + 1) + 1 + (x + y)) / 2 + (x + y + z + 1),
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun k hk ↦ ⟨qF_half_sq_down_down (by omega), ?_⟩⟩
    exact qF_sign_of_single (n := x + y + z + 1)
        (t₁ := 0) (t₂ := 1) (t₃ := y) (t₄ := z) (t₅ := 0) (t₆ := x) (t₇ := 0)
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
        ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The quotient of four `q`-numbers `[p][q] / ([r][t])` differs from `p q / (r t)` by a relative
error of at most `(s θ)²`, `θ = π / (k + 2)`, if `p, q, r, t ≤ s` and `s θ ≤ 1`. -/
theorem abs_qNum_div_sub_le {k p q r t : ℕ} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hps : p ≤ s) (hqs : q ≤ s) (hrs : r ≤ s) (hts : t ≤ s)
    (hs : Real.pi / (k + 2) * s ≤ 1) :
    |qNum k p * qNum k q / (qNum k r * qNum k t) - p * q / (r * t)| ≤
      (Real.pi / (k + 2) * s) ^ 2 * (p * q / (r * t)) := by
  set θ := Real.pi / ((k : ℝ) + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  set u := (θ * s) ^ 2 / 4 with hu
  have hs0 : 0 ≤ s := le_trans (by positivity) hps
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 4 := by
    have : (θ * s) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hs
    linarith
  have hsinc {n : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
      1 - u ≤ Real.sinc (θ * n) ∧ Real.sinc (θ * n) ≤ 1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx0 : 0 < θ * n := by positivity
    have hxs : θ * n ≤ θ * s := mul_le_mul_of_nonneg_left hns hθ0.le
    refine ⟨?_, Real.sinc_le_one _⟩
    rw [Real.sinc_of_ne_zero hx0.ne', le_div_iff₀ hx0]
    have h1 := Real.sin_gt_sub_cube hx0
    have h2 : (θ * n) ^ 2 ≤ (θ * s) ^ 2 := pow_le_pow_left₀ hx0.le hxs 2
    nlinarith
  have hsθ : Real.sinc θ ≠ 0 := by
    rw [Real.sinc_of_ne_zero hθ0.ne']
    exact div_ne_zero (sin_level_pos k).ne' hθ0.ne'
  obtain ⟨p1, p2⟩ := hsinc hp hps
  obtain ⟨q1, q2⟩ := hsinc hq hqs
  obtain ⟨r1, r2⟩ := hsinc hr hrs
  obtain ⟨t1, t2⟩ := hsinc ht hts
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have r0 : 0 < Real.sinc (θ * r) := by linarith
  have t0 : 0 < Real.sinc (θ * t) := by linarith
  have heq : qNum k p * qNum k q / (qNum k r * qNum k t) - p * q / (r * t) =
      p * q / (r * t) * (Real.sinc (θ * p) * Real.sinc (θ * q) /
        (Real.sinc (θ * r) * Real.sinc (θ * t)) - 1) := by
    simp only [qNum_eq_sinc, ← hθ]
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h4u : (θ * s) ^ 2 = 4 * u := by rw [hu]; ring
  have hrt0 : 0 < Real.sinc (θ * r) * Real.sinc (θ * t) := by positivity
  have hrt : (1 - u) ^ 2 ≤ Real.sinc (θ * r) * Real.sinc (θ * t) := by
    rw [pow_two]; exact mul_le_mul r1 t1 (by linarith) r0.le
  have hrt' : Real.sinc (θ * r) * Real.sinc (θ * t) ≤ 1 :=
    (mul_le_mul r2 t2 t0.le zero_le_one).trans (one_mul 1).le
  have hpq : (1 - u) ^ 2 ≤ Real.sinc (θ * p) * Real.sinc (θ * q) := by
    rw [pow_two]; exact mul_le_mul p1 q1 (by linarith) (by linarith)
  have hpq' : Real.sinc (θ * p) * Real.sinc (θ * q) ≤ 1 :=
    (mul_le_mul p2 q2 (by linarith) zero_le_one).trans (one_mul 1).le
  rw [h4u, abs_le, div_sub_one hrt0.ne', le_div_iff₀ hrt0, div_le_iff₀ hrt0]
  constructor <;> nlinarith

/-- **The rate of convergence of the `F`-matrix elements with a spin `1/2`**, for all spins and
levels. -/
theorem abs_qF_half_sub_le (k a b c b' c' : ℕ) :
    |qF k a b c 1 c' b' - suF a b c 1 c' b'| ≤
      2 * (Real.pi / (k + 2) * (((a + b + c) / 2 + 2 : ℕ) : ℝ)) ^ 2 := by
  set s := (a + b + c) / 2 + 2 with hs
  by_cases hadm : IsTriad a b c ∧ IsTriad a c' b' ∧ IsTriad 1 b b' ∧ IsTriad 1 c' c
  swap
  · rw [qF, qSixJ, ite_eq_right fun h ↦ hadm ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩, suF,
      sixJ_eq_zero_of_not_isTriad hadm, mul_zero, mul_zero, sub_zero, abs_zero]
    positivity
  by_cases hsmall : Real.pi / ((k : ℝ) + 2) * (s : ℝ) ≤ 1
  swap
  · push Not at hsmall
    have h1 := abs_sub (qF k a b c 1 c' b') (suF a b c 1 c' b')
    have h2 := abs_qF_half_le_one k a b c b' c'
    have h3 := abs_suF_half_le_one a b c b' c'
    have h4 : 1 ≤ (Real.pi / ((k : ℝ) + 2) * (s : ℝ)) ^ 2 := one_le_pow₀ hsmall.le
    linarith
  obtain ⟨p, q, r, t, m, hp, hq, hr, ht, hps, hqs, hrs, hts, hF⟩ :=
    exists_qF_half_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2
  have hsk : s ≤ k := by
    have h1 : (s : ℝ) * 3 ≤ k + 2 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hsmall
      nlinarith [Real.pi_gt_three, (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have h2 : s * 3 ≤ k + 2 := by exact_mod_cast h1
    omega
  -- the limits of the square and of the sign
  have hlim := tendsto_qF a b c 1 c' b'
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hsq : suF a b c 1 c' b' ^ 2 = p * q / (r * t) := by
    refine tendsto_nhds_unique (hlim.pow 2) ((((tendsto_qNum p).mul (tendsto_qNum q)).div
      ((tendsto_qNum r).mul (tendsto_qNum t)) (mul_ne_zero hr0 ht0)).congr' ?_)
    filter_upwards [eventually_ge_atTop s] with l hl using (hF l hl).1.symm
  have hsign : 0 ≤ (-1) ^ m * suF a b c 1 c' b' := by
    refine ge_of_tendsto (hlim.const_mul _) ?_
    filter_upwards [eventually_ge_atTop s] with l hl using (hF l hl).2
  obtain ⟨hk1, hk2⟩ := hF k hsk
  have hdiff := abs_qNum_div_sub_le (k := k) (s := (s : ℝ)) hp hq hr ht (by exact_mod_cast hps)
    (by exact_mod_cast hqs) (by exact_mod_cast hrs) (by exact_mod_cast hts) hsmall
  rw [← hk1, ← hsq] at hdiff
  have hy1 := abs_suF_half_le_one a b c b' c'
  set D := (Real.pi / ((k : ℝ) + 2) * (s : ℝ)) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  generalize qF k a b c 1 c' b' = x at *
  generalize suF a b c 1 c' b' = y at *
  have key (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (h : |x ^ 2 - y ^ 2| ≤ D * y ^ 2) :
      |x - y| ≤ D := by
    rcases hy.eq_or_lt with rfl | hy0
    · have : x ^ 2 = 0 := by simpa using h
      rw [pow_eq_zero_iff two_ne_zero] at this
      simpa [this] using hD0
    · have h1 : |x - y| * (x + y) ≤ D * y ^ 2 := by
        rw [← abs_of_nonneg (add_nonneg hx hy), ← abs_mul]
        convert h using 2; ring
      have h2 : |x - y| * y ≤ D * y * y := by nlinarith [abs_nonneg (x - y)]
      have h3 := le_of_mul_le_mul_right h2 hy0
      nlinarith
  have hone : |(-1 : ℝ) ^ m| = 1 := by simp
  have hsqm (z : ℝ) : ((-1) ^ m * z) ^ 2 = z ^ 2 := by rw [mul_pow, ← sq_abs, hone]; ring
  have hfin := key _ _ hk2 hsign
    (by rw [← abs_of_nonneg hsign, abs_mul, hone, one_mul]; exact hy1) (by rwa [hsqm, hsqm])
  rw [← mul_sub, abs_mul, hone, one_mul] at hfin
  linarith

end LGT.QDeformed
