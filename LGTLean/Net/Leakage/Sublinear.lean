/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Existence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Explicit leakage bounds for rates `χ (n + 1)^r`, `r < 1`

Let `W` be symmetric, change a quantum number by at most one, and have norm at most
`χ (n + 1)^r`, `0 ≤ r < 1`, on the subspace `F n` of quantum numbers at most `n`; let `V` be the
unitary group of a part `H_R` that preserves the quantum number. This is the common structure
`eq:conditions_ham_general` of Tong, Albert, McClean, Preskill and Su (arXiv:2110.06942,
`main_quantum.tex`, lines 598–609), with `r = 1/2` for a bosonic mode and `r = 0` for a gauge link.
The hypotheses determine the evolution `U` (`ManyBody.UnitaryFlow.exists_isEvolution_rpow`), and
the leakage out of `F (k + m)` of a state of `F k` is bounded as follows, `M = m + 1` being the
least number of steps that leave `F (k + m)`.

* `ManyBody.UnitaryFlow.IsEvolution.leakage_short_time` — the short-time bound of the source
  (lemma `lem:short_time_bound`, lines 698–705) with its constant: for `2 χ |t| (k+1)^r ≤ 1` the
  leakage is at most `1 / (2^{M-1} (M!)^{1-r})`.
* `ManyBody.UnitaryFlow.IsEvolution.leakage_long_time` — for all times with
  `e² χ |t| ≤ (k + M)^{1-r} - k^{1-r}` the leakage is at most `2 e^{-M}`. This is an explicit form
  of theorem `thm:long_time_bound2` of the source (lines 898–904), whose bound is
  `poly · exp(-Ω((Λ^{1-r} - Λ₀^{1-r}) / (2 (1-r) χ t + 1)))` with unspecified polynomial and
  constant: the threshold has the same form, no prefactor is lost, and the exponent
  `M = Λ - Λ₀` is at least `Λ^{1-r} - Λ₀^{1-r}`.

Both are read off from one Dyson expansion valid at all times. The source instead divides the time
into short pieces; its theorem `thm:long_time_bound` (lines 825–836) is false for `r > 0` as
printed, see `LGTLean.Net.Leakage.Counterexample` and
`docs/paper-gaps/tamps22_long_time_leakage.tex`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology Finset
open scoped InnerProductSpace Nat

noncomputable section

namespace ManyBody

namespace Leakage

/-- If from the term `N` on the bounds of the Dyson terms decrease by a factor `q < 1` in every
step, their sum from `N` on is at most the `N`-th one divided by `1 - q`. -/
theorem tsum_stepBound_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {t q : ℝ} {N : ℕ} (hq0 : 0 ≤ q)
    (hq : q < 1) (h : ∀ n, N ≤ n → c n * |t| / (n + 1) ≤ q) :
    ∑' n, stepBound c t (n + N) ≤ stepBound c t N / (1 - q) := by
  have hstep : ∀ n, stepBound c t (n + N) ≤ stepBound c t N * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : stepBound c t (n + 1 + N) =
          c (n + N) * |t| / ((n + N : ℕ) + 1) * stepBound c t (n + N) := by
        rw [show n + 1 + N = (n + N) + 1 by ring]
        simp only [stepBound, prod_range_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [this]
      calc _ ≤ q * (stepBound c t N * q ^ n) :=
            mul_le_mul (h _ (Nat.le_add_left _ _)) ih (stepBound_nonneg hc _ _) hq0
        _ = _ := by ring
  have hgeo : HasSum (fun n ↦ stepBound c t N * q ^ n) (stepBound c t N / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq).mul_left _
  have hs : Summable fun n ↦ stepBound c t (n + N) :=
    Summable.of_nonneg_of_le (fun n ↦ stepBound_nonneg hc _ _) hstep hgeo.summable
  exact (hs.tsum_le_tsum hstep hgeo.summable).trans hgeo.tsum_eq.le

variable {χ r : ℝ}

/-- The rates `χ (n + 1)^r` with `r < 1` have an entire Dyson series from every level. -/
theorem summable_stepBound_rpow (hχ : 0 ≤ χ) (hr1 : r < 1) (m : ℕ) (t : ℝ) :
    Summable (stepBound (fun j ↦ χ * ((m + j : ℕ) + 1 : ℝ) ^ r) t) := by
  refine summable_stepBound (c := fun n ↦ χ * ((n : ℝ) + 1) ^ r) (fun n ↦ by positivity) ?_ m t
  have h1 : Tendsto (fun n : ℕ ↦ χ * ((n : ℝ) + 1) ^ (-(1 - r))) atTop (𝓝 (χ * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 hr1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul χ
  rw [mul_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [mul_div_assoc]
  congr 1
  rw [neg_sub, Real.rpow_sub_one (by positivity)]

/-- The bound of the `n`-th Dyson term from level `k`, with every rate replaced by the largest. -/
theorem stepBound_rpow_le (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (k : ℕ) (t : ℝ) (n : ℕ) :
    stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t n ≤
      (χ * |t| * ((k + n : ℕ) : ℝ) ^ r) ^ n / n ! := by
  rw [stepBound]
  have : ∏ j ∈ range n, χ * ((k + j : ℕ) + 1 : ℝ) ^ r ≤ (χ * ((k + n : ℕ) : ℝ) ^ r) ^ n := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_).trans_eq
      (by rw [prod_const, card_range])
    have : k + j + 1 ≤ k + n := by have := mem_range.1 hj; omega
    gcongr
    exact_mod_cast this
  calc _ ≤ (χ * ((k + n : ℕ) : ℝ) ^ r) ^ n * |t| ^ n / n ! := by gcongr
    _ = _ := by rw [← mul_pow]; ring_nf

/-- The bound of the `n`-th Dyson term from level `k`, compared with `(n!)^{1-r}`: the step used
for the short-time bound in arXiv:2110.06942, `eq:dyson_truncation_err` (lines 757–770). -/
theorem stepBound_rpow_le' (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (k : ℕ) (t : ℝ) (n : ℕ) :
    stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t n ≤
      (χ * |t| * ((k : ℝ) + 1) ^ r) ^ n / (n ! : ℝ) ^ (1 - r) := by
  rw [stepBound]
  have h1 : ∏ j ∈ range n, χ * ((k + j : ℕ) + 1 : ℝ) ^ r ≤
      (χ * ((k : ℝ) + 1) ^ r) ^ n * (n ! : ℝ) ^ r := by
    have h2 : (n ! : ℝ) ^ r = ∏ j ∈ range n, ((j : ℝ) + 1) ^ r := by
      rw [Real.finsetProd_rpow _ _ fun j _ ↦ by positivity, ← prod_range_add_one_eq_factorial]
      push_cast
      rfl
    rw [h2, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have : ((k + j : ℕ) : ℝ) + 1 ≤ (k + 1) * (j + 1) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) j)]
    gcongr
  have h3 : (n ! : ℝ) = (n ! : ℝ) ^ r * (n ! : ℝ) ^ (1 - r) := by
    rw [← Real.rpow_add (by positivity)]; simp
  calc _ ≤ (χ * ((k : ℝ) + 1) ^ r) ^ n * (n ! : ℝ) ^ r * |t| ^ n / n ! := by gcongr
    _ = (χ * |t| * ((k : ℝ) + 1) ^ r) ^ n * (n ! : ℝ) ^ r /
          ((n ! : ℝ) ^ r * (n ! : ℝ) ^ (1 - r)) := by
        rw [← h3, mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by
        have : (n ! : ℝ) ^ r ≠ 0 := by positivity
        field_simp

/-- `Λ - k ≥ Λ^r (Λ^{1-r} - k^{1-r})` for `0 ≤ k ≤ Λ` and `0 ≤ r < 1`. -/
theorem rpow_mul_sub_le (hr0 : 0 ≤ r) (hr1 : r < 1) {k L : ℝ} (hk : 0 ≤ k) (hkL : k ≤ L) :
    L ^ r * (L ^ (1 - r) - k ^ (1 - r)) ≤ L - k := by
  have hs : 0 < 1 - r := sub_pos.2 hr1
  have hL0 : 0 ≤ L := hk.trans hkL
  have h : ∀ x : ℝ, 0 ≤ x → x ^ r * x ^ (1 - r) = x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx
    · rw [Real.zero_rpow hs.ne', mul_zero]
    · rw [← Real.rpow_add hx]; simp
  rw [mul_sub, h L hL0]
  have : k ^ r * k ^ (1 - r) ≤ L ^ r * k ^ (1 - r) := by gcongr
  rw [h k hk] at this
  linarith

/-- The sum of the bounds from the term `M` on is at most `2 e^{-M}`, once
`e² χ |t| ≤ (k + M)^{1-r} - k^{1-r}`. -/
theorem tsum_stepBound_rpow_le_exp (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1) {k M : ℕ}
    (hM : 0 < M) {t : ℝ}
    (ht : Real.exp 2 * (χ * |t|) ≤ ((k + M : ℕ) : ℝ) ^ (1 - r) - (k : ℝ) ^ (1 - r)) :
    ∑' n, stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t (n + M) ≤ 2 * Real.exp (-M) := by
  have hs : 0 < 1 - r := sub_pos.2 hr1
  -- one step costs a factor `e^{-2} (n + 1)` from the term `M` on
  have key : ∀ n : ℕ, M ≤ n →
      χ * |t| * ((k + n : ℕ) : ℝ) ^ r ≤ Real.exp (-2) * n := by
    intro n hn
    have h1 : ((k + M : ℕ) : ℝ) ^ (1 - r) ≤ ((k + n : ℕ) : ℝ) ^ (1 - r) := by gcongr
    have h2 := rpow_mul_sub_le hr0 hr1 (Nat.cast_nonneg (α := ℝ) k)
      (L := ((k + n : ℕ) : ℝ)) (by exact_mod_cast Nat.le_add_right k n)
    have h3 : Real.exp 2 * (χ * |t|) * ((k + n : ℕ) : ℝ) ^ r ≤ n := by
      calc _ ≤ (((k + n : ℕ) : ℝ) ^ (1 - r) - (k : ℝ) ^ (1 - r)) * ((k + n : ℕ) : ℝ) ^ r := by
            gcongr; linarith
        _ = ((k + n : ℕ) : ℝ) ^ r * (((k + n : ℕ) : ℝ) ^ (1 - r) - (k : ℝ) ^ (1 - r)) :=
            mul_comm _ _
        _ ≤ ((k + n : ℕ) : ℝ) - k := h2
        _ = n := by push_cast; ring
    calc χ * |t| * ((k + n : ℕ) : ℝ) ^ r
        = Real.exp (-2) * (Real.exp 2 * (χ * |t|) * ((k + n : ℕ) : ℝ) ^ r) := by
          rw [show Real.exp (-2) * (Real.exp 2 * (χ * |t|) * ((k + n : ℕ) : ℝ) ^ r) =
            (Real.exp (-2) * Real.exp 2) * (χ * |t| * ((k + n : ℕ) : ℝ) ^ r) by ring,
            ← Real.exp_add]
          simp
      _ ≤ _ := by gcongr
  have hhalf : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 2])
  have hsum := tsum_stepBound_le (c := fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) (t := t) (N := M)
    (fun _ ↦ by positivity) (Real.exp_pos (-2)).le (by linarith) fun n hn ↦ by
      rw [div_le_iff₀ (by positivity)]
      have := key (n + 1) (by omega)
      push_cast at this ⊢
      calc _ = χ * |t| * ((k : ℝ) + (n + 1)) ^ r := by ring_nf
        _ ≤ _ := this
  refine hsum.trans ?_
  have hterm : stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t M ≤ Real.exp (-M) := by
    refine (stepBound_rpow_le hχ hr0 k t M).trans ?_
    calc (χ * |t| * ((k + M : ℕ) : ℝ) ^ r) ^ M / M ! ≤ (Real.exp (-2) * M) ^ M / M ! := by
          have := key M le_rfl
          have h0 : 0 ≤ χ * |t| * ((k + M : ℕ) : ℝ) ^ r := by positivity
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 this M) (by positivity)
      _ = Real.exp (-2) ^ M * ((M : ℝ) ^ M / M !) := by rw [mul_pow]; ring
      _ ≤ Real.exp (-2) ^ M * Real.exp M := by
          gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) _
      _ = Real.exp (-M) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-(M : ℝ)), stepBound_nonneg
    (c := fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) (fun _ ↦ by positivity) t M]

/-- The sum of the bounds from the term `M` on at short times. -/
theorem tsum_stepBound_rpow_le_short (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1) {k M : ℕ} {t : ℝ}
    (ht : 2 * (χ * |t| * ((k : ℝ) + 1) ^ r) ≤ 1) :
    ∑' n, stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t (n + M) ≤
      2 / (2 ^ M * (M ! : ℝ) ^ (1 - r)) := by
  have hs : 0 < 1 - r := sub_pos.2 hr1
  have hb : ∀ n, stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t (n + M) ≤
      1 / (2 ^ M * (M ! : ℝ) ^ (1 - r)) * (1 / 2) ^ n := by
    intro n
    refine (stepBound_rpow_le' hχ hr0 k t (n + M)).trans ?_
    have hf : (M ! : ℝ) ≤ ((n + M) ! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left M n)
    calc _ ≤ (1 / 2 : ℝ) ^ (n + M) / (M ! : ℝ) ^ (1 - r) := by
          gcongr
          linarith
      _ = _ := by rw [pow_add, one_div_pow, one_div_pow]; field_simp
  have hgeo : HasSum (fun n ↦ 1 / (2 ^ M * (M ! : ℝ) ^ (1 - r)) * (1 / 2 : ℝ) ^ n)
      (1 / (2 ^ M * (M ! : ℝ) ^ (1 - r)) * 2) := hasSum_geometric_two.mul_left _
  have hsumm : Summable fun n ↦ stepBound (fun j ↦ χ * ((k + j : ℕ) + 1 : ℝ) ^ r) t (n + M) :=
    Summable.of_nonneg_of_le (fun n ↦ stepBound_nonneg (fun _ ↦ by positivity) _ _) hb hgeo.summable
  refine (hsumm.tsum_le_tsum hb hgeo.summable).trans (hgeo.tsum_eq.le.trans (le_of_eq ?_))
  ring

end Leakage

namespace UnitaryFlow

open Leakage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℕ → Submodule ℂ E} [∀ n, (F n).HasOrthogonalProjection] {V U : UnitaryFlow E}
  {W : E →ₗ[ℂ] E} {χ r : ℝ}

/-- **The hypotheses of the source determine an evolution.** For a flow `V` that preserves the
quantum number and a symmetric `W` that changes it by at most one with rates `χ (n + 1)^r`,
`r < 1`, there is exactly one unitary group generated by `H_R + W`. -/
theorem exists_isEvolution_rpow (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hV : ∀ n, V.Preserves (F n))
    (hW : IsSymmetricStep F (fun n ↦ χ * ((n : ℝ) + 1) ^ r) W) (hχ : 0 ≤ χ) (hr1 : r < 1) :
    ∃! U : UnitaryFlow E, IsEvolution F V W U := by
  have hc : ∀ n : ℕ, 0 ≤ χ * ((n : ℝ) + 1) ^ r := fun n ↦ by positivity
  obtain ⟨U, hU, -⟩ := exists_isEvolution hmono hdense hV hW hc
    (summable_stepBound_rpow hχ hr1)
  exact ⟨U, hU, fun U' hU' ↦ hU'.unique hU hmono hdense hV hW hc
    (summable_stepBound_rpow hχ hr1)⟩

namespace IsEvolution

/-- **Short-time leakage bound** (arXiv:2110.06942, `lem:short_time_bound`, lines 698–705). For
`2 χ |t| (k + 1)^r ≤ 1`, a state of quantum number at most `k` has, after the time `t`, a part of
norm at most `1 / (2^m ((m+1)!)^{1-r})` of quantum number larger than `k + m`. -/
theorem leakage_short_time (h : IsEvolution F V W U) (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hV : ∀ n, V.Preserves (F n))
    (hW : IsSymmetricStep F (fun n ↦ χ * ((n : ℝ) + 1) ^ r) W) (hχ : 0 ≤ χ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {k : ℕ} {x : E} (hx : x ∈ F k) (m : ℕ) {t : ℝ}
    (ht : 2 * (χ * |t| * ((k : ℝ) + 1) ^ r) ≤ 1) :
    ‖U t x - (F (k + m)).starProjection (U t x)‖ ≤
      1 / (2 ^ m * ((m + 1)! : ℝ) ^ (1 - r)) * ‖x‖ := by
  refine (h.norm_sub_starProjection_le_tsum hmono hdense hV hW (fun n ↦ by positivity)
    (summable_stepBound_rpow hχ hr1) hx m t).trans
    (mul_le_mul_of_nonneg_right ((tsum_stepBound_rpow_le_short hχ hr0 hr1 ht).trans
      (le_of_eq ?_)) (norm_nonneg _))
  rw [pow_succ]
  field_simp

/-- **Long-time leakage bound**, an explicit form of `thm:long_time_bound2` of arXiv:2110.06942
(lines 898–904). For all times with `e² χ |t| ≤ (k + m + 1)^{1-r} - k^{1-r}`, a state of quantum
number at most `k` has, after the time `t`, a part of norm at most `2 e^{-(m+1)}` of quantum number
larger than `k + m`. -/
theorem leakage_long_time (h : IsEvolution F V W U) (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hV : ∀ n, V.Preserves (F n))
    (hW : IsSymmetricStep F (fun n ↦ χ * ((n : ℝ) + 1) ^ r) W) (hχ : 0 ≤ χ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {k : ℕ} {x : E} (hx : x ∈ F k) (m : ℕ) {t : ℝ}
    (ht : Real.exp 2 * (χ * |t|) ≤ ((k + (m + 1) : ℕ) : ℝ) ^ (1 - r) - (k : ℝ) ^ (1 - r)) :
    ‖U t x - (F (k + m)).starProjection (U t x)‖ ≤ 2 * Real.exp (-(m + 1 : ℕ)) * ‖x‖ :=
  (h.norm_sub_starProjection_le_tsum hmono hdense hV hW (fun n ↦ by positivity)
    (summable_stepBound_rpow hχ hr1) hx m t).trans
    (mul_le_mul_of_nonneg_right (tsum_stepBound_rpow_le_exp hχ hr0 hr1 m.succ_pos ht)
      (norm_nonneg _))

end IsEvolution

end UnitaryFlow

end ManyBody

end
