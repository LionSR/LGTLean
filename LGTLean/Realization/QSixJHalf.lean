/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.QSixJ
import Mathlib.Tactic.FieldSimp

/-!
# The `F`-matrices of `SU(2)_k` with a spin `1/2`

The plaquette operator of arXiv:2304.02527, equation `eq:plaquette`, is a product of the matrix
elements `F^{a b c}_{1/2 c' b'}`. They vanish unless `b' = b ± 1/2` and `c' = c ± 1/2`. In that case
Racah's sum has a single term, and the squares of the matrix elements are quotients of products of
two `q`-numbers (`qF_half_sq_up_up`, `qF_half_sq_up_down`, `qF_half_sq_down_up`,
`qF_half_sq_down_down`). The identity `qNum_mul_qNum` then gives the bound
`|F^{a b c}_{1/2 c' b'}| ≤ 1`, uniformly in the level and the spins (`abs_qF_half_le_one`), and in
the limit for `SU(2)` (`abs_suF_half_le_one`). The bound also follows from the orthogonality
relation `eq:orthogonality` of the source, which is not used.
-/

open Finset Filter Topology TauCeti.SU2

namespace LGT.QDeformed

variable {k : ℕ}

theorem qDelta_eq {a b c x y z s : ℕ} (hz : (a + b - c) / 2 = z) (hy : (a + c - b) / 2 = y)
    (hx : (b + c - a) / 2 = x) (hs : (a + b + c) / 2 = s) :
    qDelta k a b c = qFact k z * qFact k y * qFact k x / qFact k (s + 1) := by
  rw [qDelta, hz, hy, hx, hs]

theorem qDelta_nonneg {a b c : ℕ} (h : IsLevelTriad k a b c) : 0 ≤ qDelta k a b c := by
  obtain ⟨h1, h2⟩ := h
  rw [isTriad_iff] at h1
  exact div_nonneg (mul_nonneg (mul_nonneg (qFact_pos (by omega)).le (qFact_pos (by omega)).le)
    (qFact_pos (by omega)).le) (qFact_pos (by omega)).le

/-- Racah's sum for the 6-j symbol of `SU(2)_k`, if it has the single term `n`. The numbers
`t₁, …, t₇` are the arguments of the `q`-factorials in the denominator. -/
theorem sum_qSixJTerm_of_single {a b c d e f n t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℕ}
    (e₁ : (a + b + c) / 2 + t₁ = n) (e₂ : (a + e + f) / 2 + t₂ = n)
    (e₃ : (d + b + f) / 2 + t₃ = n) (e₄ : (d + e + c) / 2 + t₄ = n)
    (e₅ : n + t₅ = (a + b + d + e) / 2) (e₆ : n + t₆ = (b + c + e + f) / 2)
    (e₇ : n + t₇ = (c + a + f + d) / 2) (hα : t₁ = 0 ∨ t₂ = 0 ∨ t₃ = 0 ∨ t₄ = 0)
    (hβ : t₅ = 0 ∨ t₆ = 0 ∨ t₇ = 0) :
    ∑ z ∈ range ((a + b + d + e) / 2 + 1), qSixJTerm k a b c d e f z =
      (-1) ^ n * qFact k (n + 1) / (qFact k t₁ * qFact k t₂ * qFact k t₃ * qFact k t₄ *
        qFact k t₅ * qFact k t₆ * qFact k t₇) := by
  simp only [qSixJTerm]
  generalize (a + b + c) / 2 = α₁ at *
  generalize (a + e + f) / 2 = α₂ at *
  generalize (d + b + f) / 2 = α₃ at *
  generalize (d + e + c) / 2 = α₄ at *
  generalize (a + b + d + e) / 2 = β₁ at *
  generalize (b + c + e + f) / 2 = β₂ at *
  generalize (c + a + f + d) / 2 = β₃ at *
  rw [sum_eq_single n]
  · rw [ite_eq_left (by omega), show n - α₁ = t₁ by omega, show n - α₂ = t₂ by omega,
      show n - α₃ = t₃ by omega, show n - α₄ = t₄ by omega, show β₁ - n = t₅ by omega,
      show β₂ - n = t₆ by omega, show β₃ - n = t₇ by omega]
  · intro z hz hne
    have := mem_range.mp hz
    exact ite_eq_right (by omega)
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

/-- The square of an `F`-matrix element for which Racah's sum has the single term `n`. The numbers
`t₁, …, t₇` are the arguments of the `q`-factorials in the denominator. -/
theorem qF_sq_of_single {a b c d e f n t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℕ}
    (h1 : IsLevelTriad k a b c) (h2 : IsLevelTriad k a e f) (h3 : IsLevelTriad k d b f)
    (h4 : IsLevelTriad k d e c) (hc : c ≤ k) (hf : f ≤ k)
    (e₁ : (a + b + c) / 2 + t₁ = n) (e₂ : (a + e + f) / 2 + t₂ = n)
    (e₃ : (d + b + f) / 2 + t₃ = n) (e₄ : (d + e + c) / 2 + t₄ = n)
    (e₅ : n + t₅ = (a + b + d + e) / 2) (e₆ : n + t₆ = (b + c + e + f) / 2)
    (e₇ : n + t₇ = (c + a + f + d) / 2) (hα : t₁ = 0 ∨ t₂ = 0 ∨ t₃ = 0 ∨ t₄ = 0)
    (hβ : t₅ = 0 ∨ t₆ = 0 ∨ t₇ = 0) :
    qF k a b c d e f ^ 2 = qNum k (c + 1) * qNum k (f + 1) *
      (qDelta k a b c * qDelta k a e f * qDelta k d b f * qDelta k d e c) *
        (qFact k (n + 1) / (qFact k t₁ * qFact k t₂ * qFact k t₃ * qFact k t₄ * qFact k t₅ *
          qFact k t₆ * qFact k t₇)) ^ 2 := by
  have hsum := sum_qSixJTerm_of_single (k := k) e₁ e₂ e₃ e₄ e₅ e₆ e₇ hα hβ
  rw [qF, qSixJ, ite_eq_left ⟨h1, h2, h3, h4⟩, hsum]
  simp only [mul_pow, div_pow, qTriangle, Real.sq_sqrt (qDelta_nonneg h1),
    Real.sq_sqrt (qDelta_nonneg h2), Real.sq_sqrt (qDelta_nonneg h3),
    Real.sq_sqrt (qDelta_nonneg h4), Real.sq_sqrt (mul_nonneg (qNum_nonneg (k := k)
      (show c + 1 ≤ k + 2 by omega)) (qNum_nonneg (k := k) (show f + 1 ≤ k + 2 by omega)))]
  have hsq (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hsq, hsq]
  ring

/-- `F^{a b c}_{1/2 c' b'}` for `b' = b + 1/2`, `c' = c + 1/2`, in the doubled spins
`a = y + z`, `b = x + z`, `c = x + y`. -/
theorem qF_half_sq_up_up {x y z : ℕ} (h : x + y + z + 1 ≤ k) :
    qF k (y + z) (x + z) (x + y) 1 (x + y + 1) (x + z + 1) ^ 2 =
      qNum k (x + 1) * qNum k (x + y + z + 2) / (qNum k (x + z + 1) * qNum k (x + y + 2)) := by
  rw [qF_sq_of_single (n := x + y + z + 1)
    (t₁ := 1) (t₂ := 0) (t₃ := y) (t₄ := z)
    (t₅ := 0) (t₆ := x) (t₇ := 0)
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega),
    qDelta_eq (z := z) (y := y) (x := x) (s := x + y + z) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := y) (y := z) (x := x + 1) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 0) (y := 1) (x := x + z) (s := x + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 1) (y := 0) (x := x + y) (s := x + y + 1) (by omega) (by omega)
      (by omega) (by omega)]
  have := (qFact_pos (k := k) (n := x) (by omega)).ne'
  have := (qFact_pos (k := k) (n := y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y + z) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 2) (by omega) (by omega)).ne'
  set_option simprocs false in simp only [qFact_succ, qFact_zero]
  simp only [qNum_one, add_assoc, Nat.reduceAdd, one_mul, mul_one] at *
  field_simp

/-- `F^{a b c}_{1/2 c' b'}` for `b' = b + 1/2`, `c' = c - 1/2`. -/
theorem qF_half_sq_up_down {x y z : ℕ} (h : x + y + z + 1 ≤ k) :
    qF k (y + 1 + z) (x + z) (x + y + 1) 1 (x + y) (x + z + 1) ^ 2 =
      qNum k (z + 1) * qNum k (y + 1) / (qNum k (x + z + 1) * qNum k (x + y + 1)) := by
  rw [qF_sq_of_single (n := x + y + z + 1)
    (t₁ := 0) (t₂ := 0) (t₃ := y) (t₄ := z)
    (t₅ := 0) (t₆ := x) (t₇ := 1)
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega),
    qDelta_eq (z := z) (y := y + 1) (x := x) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := y) (y := z + 1) (x := x) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 0) (y := 1) (x := x + z) (s := x + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 0) (y := 1) (x := x + y) (s := x + y + 1) (by omega) (by omega)
      (by omega) (by omega)]
  have := (qFact_pos (k := k) (n := x) (by omega)).ne'
  have := (qFact_pos (k := k) (n := y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y + z) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 2) (by omega) (by omega)).ne'
  set_option simprocs false in simp only [qFact_succ, qFact_zero]
  simp only [qNum_one, add_assoc, Nat.reduceAdd, one_mul, mul_one] at *
  field_simp

/-- `F^{a b c}_{1/2 c' b'}` for `b' = b - 1/2`, `c' = c + 1/2`. -/
theorem qF_half_sq_down_up {x y z : ℕ} (h : x + y + z + 1 ≤ k) :
    qF k (y + z + 1) (x + z + 1) (x + y) 1 (x + y + 1) (x + z) ^ 2 =
      qNum k (z + 1) * qNum k (y + 1) / (qNum k (x + z + 2) * qNum k (x + y + 2)) := by
  rw [qF_sq_of_single (n := x + y + z + 1)
    (t₁ := 0) (t₂ := 0) (t₃ := y) (t₄ := z)
    (t₅ := 1) (t₆ := x) (t₇ := 0)
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega),
    qDelta_eq (z := z + 1) (y := y) (x := x) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := y + 1) (y := z) (x := x) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 1) (y := 0) (x := x + z) (s := x + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 1) (y := 0) (x := x + y) (s := x + y + 1) (by omega) (by omega)
      (by omega) (by omega)]
  have := (qFact_pos (k := k) (n := x) (by omega)).ne'
  have := (qFact_pos (k := k) (n := y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y + z) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 2) (by omega) (by omega)).ne'
  set_option simprocs false in simp only [qFact_succ, qFact_zero]
  simp only [qNum_one, add_assoc, Nat.reduceAdd, one_mul, mul_one] at *
  field_simp

/-- `F^{a b c}_{1/2 c' b'}` for `b' = b - 1/2`, `c' = c - 1/2`. -/
theorem qF_half_sq_down_down {x y z : ℕ} (h : x + y + z + 1 ≤ k) :
    qF k (y + z) (x + z + 1) (x + y + 1) 1 (x + y) (x + z) ^ 2 =
      qNum k (x + 1) * qNum k (x + y + z + 2) / (qNum k (x + z + 2) * qNum k (x + y + 1)) := by
  rw [qF_sq_of_single (n := x + y + z + 1)
    (t₁ := 0) (t₂ := 1) (t₃ := y) (t₄ := z)
    (t₅ := 0) (t₆ := x) (t₇ := 0)
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + z, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + z + 1, by omega⟩⟩, by omega⟩
    ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨x + y + 1, by omega⟩⟩, by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega),
    qDelta_eq (z := z) (y := y) (x := x + 1) (s := x + y + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := y) (y := z) (x := x) (s := x + y + z) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 1) (y := 0) (x := x + z) (s := x + z + 1) (by omega) (by omega)
      (by omega) (by omega),
    qDelta_eq (z := 0) (y := 1) (x := x + y) (s := x + y + 1) (by omega) (by omega)
      (by omega) (by omega)]
  have := (qFact_pos (k := k) (n := x) (by omega)).ne'
  have := (qFact_pos (k := k) (n := y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + z) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y) (by omega)).ne'
  have := (qFact_pos (k := k) (n := x + y + z) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + z + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + 2) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 1) (by omega) (by omega)).ne'
  have := (qNum_pos (k := k) (n := x + y + z + 2) (by omega) (by omega)).ne'
  set_option simprocs false in simp only [qFact_succ, qFact_zero]
  simp only [qNum_one, add_assoc, Nat.reduceAdd, one_mul, mul_one] at *
  field_simp

/-- **The `F`-matrix elements with a spin `1/2` are at most one in absolute value**, for every level
and all spins. -/
theorem abs_qF_half_le_one (k a b c b' c' : ℕ) : |qF k a b c 1 c' b'| ≤ 1 := by
  by_cases hadm : IsLevelTriad k a b c ∧ IsLevelTriad k a c' b' ∧ IsLevelTriad k 1 b b' ∧
      IsLevelTriad k 1 c' c
  swap
  · rw [qF, qSixJ, ite_eq_right hadm, mul_zero, abs_zero]
    exact zero_le_one
  rw [← sq_le_one_iff_abs_le_one]
  obtain ⟨⟨h1, l1⟩, ⟨h2, l2⟩, ⟨h3, l3⟩, ⟨h4, l4⟩⟩ := hadm
  rw [isTriad_iff] at h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨s, hs⟩⟩ := id h1
  obtain ⟨-, -, -, ⟨s₂, hs₂⟩⟩ := id h2
  obtain ⟨-, -, -, ⟨s₃, hs₃⟩⟩ := id h3
  obtain ⟨-, -, -, ⟨s₄, hs₄⟩⟩ := id h4
  have pos {n : ℕ} (h : 1 ≤ n) (h' : n ≤ k + 1) := qNum_pos h h'
  have nn {n : ℕ} (h : n ≤ k + 2) := qNum_nonneg h
  rcases (show b' = b + 1 ∨ b = b' + 1 by omega) with rfl | rfl <;>
    rcases (show c' = c + 1 ∨ c = c' + 1 by omega) with rfl | rfl
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z ∧ b = x + z ∧ c = x + y :=
      ⟨s - a, s - b, s - c, by omega, by omega, by omega⟩
    rw [qF_half_sq_up_up (by omega), div_le_one (mul_pos (pos (by omega) (by omega))
      (pos (by omega) (by omega)))]
    have h := qNum_mul_qNum k z (y + 1) (x + 1)
    rw [show z + (x + 1) = x + z + 1 by omega, show y + 1 + (x + 1) = x + y + 2 by omega,
      show z + (y + 1) + (x + 1) = x + y + z + 2 by omega] at h
    linarith [mul_nonneg (nn (n := z) (by omega)) (nn (n := y + 1) (by omega))]
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + 1 + z ∧ b = x + z ∧ c' = x + y :=
      ⟨s - a, s - b - 1, s - c' - 1, by omega, by omega, by omega⟩
    rw [qF_half_sq_up_down (by omega), div_le_one (mul_pos (pos (by omega) (by omega))
      (pos (by omega) (by omega)))]
    have h := qNum_mul_qNum k (z + 1) (y + 1) x
    rw [show z + 1 + x = x + z + 1 by omega, show y + 1 + x = x + y + 1 by omega] at h
    linarith [mul_nonneg (nn (n := x) (by omega)) (nn (n := z + 1 + (y + 1) + x) (by omega))]
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z + 1 ∧ b' = x + z ∧ c = x + y :=
      ⟨s - a, s - b' - 1, s - c - 1, by omega, by omega, by omega⟩
    rw [qF_half_sq_down_up (by omega), div_le_one (mul_pos (pos (by omega) (by omega))
      (pos (by omega) (by omega)))]
    have h := qNum_mul_qNum k (z + 1) (y + 1) (x + 1)
    rw [show z + 1 + (x + 1) = x + z + 2 by omega,
      show y + 1 + (x + 1) = x + y + 2 by omega] at h
    linarith [mul_nonneg (nn (n := x + 1) (by omega))
      (nn (n := z + 1 + (y + 1) + (x + 1)) (by omega))]
  · obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z ∧ b' = x + z ∧ c' = x + y :=
      ⟨s - a - 1, s - b' - 1, s - c' - 1, by omega, by omega, by omega⟩
    rw [qF_half_sq_down_down (by omega), div_le_one (mul_pos (pos (by omega) (by omega))
      (pos (by omega) (by omega)))]
    have h := qNum_mul_qNum k (z + 1) y (x + 1)
    rw [show z + 1 + (x + 1) = x + z + 2 by omega, show y + (x + 1) = x + y + 1 by omega,
      show z + 1 + y + (x + 1) = x + y + z + 2 by omega] at h
    linarith [mul_nonneg (nn (n := z + 1) (by omega)) (nn (n := y) (by omega))]

/-- The `F`-matrix elements of `SU(2)` with a spin `1/2` are at most one in absolute value. -/
theorem abs_suF_half_le_one (a b c b' c' : ℕ) : |suF a b c 1 c' b'| ≤ 1 :=
  le_of_tendsto (tendsto_qF a b c 1 c' b').abs
    (.of_forall fun k ↦ abs_qF_half_le_one k a b c b' c')

/-- An `F`-matrix element with a spin `1/2` vanishes unless `b` and `b'`, and `c` and `c'`, differ
by `1/2`. -/
theorem qF_half_eq_zero {k a b c b' c' : ℕ}
    (h : ¬((b' = b + 1 ∨ b = b' + 1) ∧ (c' = c + 1 ∨ c = c' + 1))) : qF k a b c 1 c' b' = 0 := by
  rw [qF, qSixJ, ite_eq_right, mul_zero]
  rintro ⟨-, -, ⟨h3, -⟩, ⟨h4, -⟩⟩
  rw [isTriad_iff, Nat.even_iff] at h3 h4
  omega

theorem suF_half_eq_zero {a b c b' c' : ℕ}
    (h : ¬((b' = b + 1 ∨ b = b' + 1) ∧ (c' = c + 1 ∨ c = c' + 1))) : suF a b c 1 c' b' = 0 :=
  tendsto_nhds_unique (tendsto_qF a b c 1 c' b')
    (by simp only [qF_half_eq_zero h, tendsto_const_nhds])

end LGT.QDeformed
