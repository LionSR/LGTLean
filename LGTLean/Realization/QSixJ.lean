/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Order.Field

/-!
# The `q`-deformed 6-j symbols of `SU(2)_k` and their limit as `k → ∞`

The definitions follow T. V. Zache, D. González-Cuadra and P. Zoller, arXiv:2304.02527, section
"Facts about SU(2)_k" of the supplemental material, for `q = exp(2πi / (k + 2))`:

* `qNum k n = [n] = sin(π n / (k + 2)) / sin(π / (k + 2))` (equation `eq:q_number`) and
  `qFact k n = [n]!`;
* `IsLevelTriad k a b c`: the fusion constraints of level `k`;
* `qSixJ`: the `q`-deformed 6-j symbol by the Racah formula (equation `eq:Racah`);
* `qF`: the `F`-matrices (equation `eq:F-matrices`).

As in `TauCeti.SU2.sixJ`, a spin `j` is given by its double `2 j : ℕ`, so that the constraint
`j₁ + j₂ + j₃ ≤ k` reads `a + b + c ≤ 2 k`. The last factor of the denominator of `eq:Racah` is
printed as `[j - j₃ - j₄ - j₆]!`; the triangle in question is `(j₃, j₄, j₅)`, as in the
definition of `max` below that equation, and `j₅` is used here.

For fixed spins `[n] → n` (`tendsto_qNum`), hence `qSixJ k → TauCeti.SU2.sixJ`
(`tendsto_qSixJ`) and `qF k → suF` (`tendsto_qF`), the `F`-matrices of `SU(2)` (equation
`eq:F_SU(2)` there).

This file states no gauge theory; it belongs next to `TauCeti.SU2.sixJ`.
-/

open Finset Filter Topology TauCeti.SU2

namespace LGT.QDeformed

/-- The `q`-number `[n]` at level `k`. -/
noncomputable def qNum (k n : ℕ) : ℝ :=
  Real.sin (Real.pi / (k + 2) * n) / Real.sin (Real.pi / (k + 2))

/-- The `q`-factorial `[n]! = [1] [2] ⋯ [n]`. -/
noncomputable def qFact (k n : ℕ) : ℝ := ∏ i ∈ range n, qNum k (i + 1)

/-- The fusion constraints of `SU(2)_k` for the doubled spins `a, b, c`. -/
def IsLevelTriad (k a b c : ℕ) : Prop := IsTriad a b c ∧ a + b + c ≤ 2 * k

instance (k a b c : ℕ) : Decidable (IsLevelTriad k a b c) := by
  unfold IsLevelTriad; infer_instance

/-- `Δ` in arXiv:2304.02527, without the fusion constraint. -/
noncomputable def qDelta (k a b c : ℕ) : ℝ :=
  qFact k ((a + b - c) / 2) * qFact k ((a + c - b) / 2) * qFact k ((b + c - a) / 2) /
    qFact k ((a + b + c) / 2 + 1)

/-- The square root of `Δ` in arXiv:2304.02527, without the fusion constraint. -/
noncomputable def qTriangle (k a b c : ℕ) : ℝ := Real.sqrt (qDelta k a b c)

/-- The summand of the `q`-deformed Racah formula. -/
noncomputable def qSixJTerm (k a b c d e f z : ℕ) : ℝ :=
  if (a + b + c) / 2 ≤ z ∧ (a + e + f) / 2 ≤ z ∧ (d + b + f) / 2 ≤ z ∧
      (d + e + c) / 2 ≤ z ∧ z ≤ (b + c + e + f) / 2 ∧ z ≤ (c + a + f + d) / 2 then
    (-1) ^ z * qFact k (z + 1) /
      (qFact k (z - (a + b + c) / 2) * qFact k (z - (a + e + f) / 2) *
        qFact k (z - (d + b + f) / 2) * qFact k (z - (d + e + c) / 2) *
        qFact k ((a + b + d + e) / 2 - z) * qFact k ((b + c + e + f) / 2 - z) *
        qFact k ((c + a + f + d) / 2 - z))
  else 0

/-- **The `q`-deformed 6-j symbol** `{a b c; d e f}` of `SU(2)_k`, arXiv:2304.02527, equation
`eq:Racah`, for doubled spins. -/
noncomputable def qSixJ (k a b c d e f : ℕ) : ℝ :=
  if IsLevelTriad k a b c ∧ IsLevelTriad k a e f ∧ IsLevelTriad k d b f ∧
      IsLevelTriad k d e c then
    qTriangle k a b c * qTriangle k a e f * qTriangle k d b f * qTriangle k d e c *
      ∑ z ∈ range ((a + b + d + e) / 2 + 1), qSixJTerm k a b c d e f z
  else 0

/-- **The `F`-matrix** `F^{a b c}_{d e f}` of `SU(2)_k`, arXiv:2304.02527, equation
`eq:F-matrices`, for doubled spins. -/
noncomputable def qF (k a b c d e f : ℕ) : ℝ :=
  (-1) ^ ((a + b + d + e) / 2) * Real.sqrt (qNum k (c + 1) * qNum k (f + 1)) *
    qSixJ k a b c d e f

/-- **The `F`-matrix** `F^{a b c}_{d e f}` of `SU(2)`, arXiv:2304.02527, equation `eq:F_SU(2)`, for
doubled spins. -/
noncomputable def suF (a b c d e f : ℕ) : ℝ :=
  (-1) ^ ((a + b + d + e) / 2) * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) *
    sixJ a b c d e f

/-! ### The limit -/

theorem qNum_eq_sinc (k n : ℕ) :
    qNum k n = n * Real.sinc (Real.pi / (k + 2) * n) / Real.sinc (Real.pi / (k + 2)) := by
  have hx : Real.pi / ((k : ℝ) + 2) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qNum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [qNum, Real.sinc_of_ne_zero hx, Real.sinc_of_ne_zero (mul_ne_zero hx hn')]
  field_simp

/-- For fixed `n` the `q`-number `[n]` tends to `n`. -/
theorem tendsto_qNum (n : ℕ) : Tendsto (fun k ↦ qNum k n) atTop (𝓝 n) := by
  have hx : Tendsto (fun k : ℕ ↦ Real.pi / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun k : ℕ ↦ Real.sinc (Real.pi / ((k : ℝ) + 2))) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp hx
    rwa [Real.sinc_zero] at this
  have h2 : Tendsto (fun k : ℕ ↦ Real.sinc (Real.pi / ((k : ℝ) + 2) * n)) atTop (𝓝 1) := by
    have h0 := hx.mul_const (n : ℝ)
    rw [zero_mul] at h0
    have := (Real.continuous_sinc.tendsto 0).comp h0
    rwa [Real.sinc_zero] at this
  have h := (h2.const_mul (n : ℝ)).div h1 one_ne_zero
  rw [mul_one, div_one] at h
  exact h.congr fun k ↦ (qNum_eq_sinc k n).symm

theorem tendsto_qFact (n : ℕ) : Tendsto (fun k ↦ qFact k n) atTop (𝓝 (n.factorial : ℝ)) := by
  have h := tendsto_finsetProd (range n) fun i _ ↦ tendsto_qNum (i + 1)
  rwa [← Nat.cast_prod, prod_range_add_one_eq_factorial] at h

theorem tendsto_qTriangle (a b c : ℕ) :
    Tendsto (fun k ↦ qTriangle k a b c) atTop (𝓝 (triangleCoefficient a b c)) := by
  rw [triangleCoefficient_def]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  unfold qDelta
  push_cast
  exact (((tendsto_qFact _).mul (tendsto_qFact _)).mul (tendsto_qFact _)).div (tendsto_qFact _)
    (by positivity)

theorem tendsto_qSixJTerm (a b c d e f z : ℕ) :
    Tendsto (fun k ↦ qSixJTerm k a b c d e f z) atTop (𝓝 (sixJTerm a b c d e f z)) := by
  rw [sixJTerm_def]
  unfold qSixJTerm
  split_ifs
  · push_cast
    exact (tendsto_const_nhds.mul (tendsto_qFact _)).div
      ((((((tendsto_qFact _).mul (tendsto_qFact _)).mul (tendsto_qFact _)).mul
        (tendsto_qFact _)).mul (tendsto_qFact _)).mul (tendsto_qFact _) |>.mul (tendsto_qFact _))
      (by positivity)
  · exact tendsto_const_nhds

theorem eventually_isLevelTriad_iff (a b c : ℕ) :
    ∀ᶠ k in atTop, (IsLevelTriad k a b c ↔ IsTriad a b c) := by
  filter_upwards [eventually_ge_atTop (a + b + c)] with k hk
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

/-- **The 6-j symbols of `SU(2)_k` tend to those of `SU(2)`** as `k → ∞`, for fixed spins. -/
theorem tendsto_qSixJ (a b c d e f : ℕ) :
    Tendsto (fun k ↦ qSixJ k a b c d e f) atTop (𝓝 (sixJ a b c d e f)) := by
  have hev := (eventually_isLevelTriad_iff a b c).and ((eventually_isLevelTriad_iff a e f).and
    ((eventually_isLevelTriad_iff d b f).and (eventually_isLevelTriad_iff d e c)))
  rw [sixJ_def]
  split_ifs with h
  · have hlim := (((tendsto_qTriangle a b c).mul (tendsto_qTriangle a e f)).mul
      (tendsto_qTriangle d b f)).mul (tendsto_qTriangle d e c) |>.mul
      (tendsto_finsetSum (range ((a + b + d + e) / 2 + 1)) fun z _ ↦
        tendsto_qSixJTerm a b c d e f z)
    refine hlim.congr' ?_
    filter_upwards [hev] with k hk
    rw [qSixJ, ite_eq_left ⟨hk.1.2 h.1, hk.2.1.2 h.2.1, hk.2.2.1.2 h.2.2.1, hk.2.2.2.2 h.2.2.2⟩]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    rw [qSixJ, ite_eq_right]
    exact fun h' ↦ h ⟨hk.1.1 h'.1, hk.2.1.1 h'.2.1, hk.2.2.1.1 h'.2.2.1, hk.2.2.2.1 h'.2.2.2⟩

/-- **The `F`-matrices of `SU(2)_k` tend to those of `SU(2)`** as `k → ∞`, for fixed spins. -/
theorem tendsto_qF (a b c d e f : ℕ) :
    Tendsto (fun k ↦ qF k a b c d e f) atTop (𝓝 (suF a b c d e f)) :=
  (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp
    ((tendsto_qNum _).mul (tendsto_qNum _)))).mul (tendsto_qSixJ a b c d e f)

/-! ### Elementary properties at a fixed level -/

theorem sin_level_pos (k : ℕ) : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem qNum_pos {k n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ k + 1) : 0 < qNum k n := by
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (sin_level_pos k)
  · have : (0 : ℝ) < n := by exact_mod_cast h1
    positivity
  · have : (n : ℝ) ≤ k + 1 := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem qNum_nonneg {k n : ℕ} (h : n ≤ k + 2) : 0 ≤ qNum k n := by
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) (sin_level_pos k).le
  have : (n : ℝ) ≤ k + 2 := by exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem qNum_one (k : ℕ) : qNum k 1 = 1 := by
  rw [qNum, Nat.cast_one, mul_one, div_self (sin_level_pos k).ne']

theorem qFact_zero (k : ℕ) : qFact k 0 = 1 := prod_range_zero _

theorem qFact_succ (k n : ℕ) : qFact k (n + 1) = qFact k n * qNum k (n + 1) :=
  prod_range_succ _ _

theorem qFact_one (k : ℕ) : qFact k 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, qFact_succ, qFact_zero, zero_add, qNum_one, one_mul]

theorem qFact_pos {k n : ℕ} (h : n ≤ k + 1) : 0 < qFact k n :=
  prod_pos fun i hi ↦ qNum_pos (by omega) (by have := mem_range.mp hi; omega)

/-- The identity `[u + w] [v + w] = [u] [v] + [w] [u + v + w]` of `q`-numbers. -/
theorem qNum_mul_qNum (k u v w : ℕ) :
    qNum k (u + w) * qNum k (v + w) = qNum k u * qNum k v + qNum k w * qNum k (u + v + w) := by
  have key (x y z : ℝ) : Real.sin (x + z) * Real.sin (y + z) =
      Real.sin x * Real.sin y + Real.sin z * Real.sin (x + y + z) := by
    rw [Real.sin_add x z, Real.sin_add y z, Real.sin_add (x + y) z, Real.sin_add x y,
      Real.cos_add x y]
    linear_combination (Real.sin x * Real.sin y) * Real.sin_sq_add_cos_sq z
  simp only [qNum, div_mul_div_comm, ← add_div, Nat.cast_add, mul_add, key]

end LGT.QDeformed
