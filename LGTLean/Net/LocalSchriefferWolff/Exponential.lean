/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Potential
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Conjugation of a potential by the exponential of a potential

Let `Q`, `Φ` be potentials on a net of local algebras in a Banach algebra
(`LGTLean.Net.LocalSchriefferWolff.Potential`). The nested commutators satisfy, for
`0 ≤ κ' < κ`,
```
‖[Q, [Q, … [Q, Φ]]]‖_{κ'} ≤ m! r^m ‖Φ‖_κ,        r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ'),
```
as one gives up the rate `(κ - κ') / m` in each of the `m` commutators
(`NormLE.iterate_adPot`). Hence, for `r < 1`, the operator `e^Q Φ e^{-Q} - Φ` has a potential of
norm at most `r / (1 - r) ‖Φ‖_κ` (`NormLE.adSeries`). The set of sites may be infinite, and the
norms may contain a further weight, such as an exponential or a power of the diameter.

**An infinite set of sites.** The term `(ad_Q^m Φ)_Z` involves only the terms of `Q` and `Φ` on
subsets of `Z`, so that the potential `e^Q Φ e^{-Q}` is given on every finite region by a convergent
series, without a condition on `Q` and `Φ`. For every finite region `Λ`,
`(e^Q Φ e^{-Q})_Λ = e^{Q_Λ} Φ_Λ e^{-Q_Λ}` (`totalOn_conjPot`).

**Comparison with the source.** The key lemma of arXiv:1509.05386, `lem: main` (line 993), bounds
the same potential by `18 / ((κ - κ') κ') ‖Q‖_κ ‖Φ‖_κ` under `3 ‖Q‖_κ ≤ κ - κ'`, by a cluster
expansion. The bound here, `8 e^{-κ'} / (κ - κ') ‖Q‖_κ ‖Φ‖_κ` for `8 e^{-κ'} ‖Q‖_κ ≤ κ - κ'`
(`NormLE.conjPot_sub`), is smaller for every `κ' > 0`, as `8 e^{-κ'} < 3 / κ'`, and stays
finite at `κ' = 0`. It is the absence of the factor `1 / κ'` and the freedom in the choice of
the decay rates that remove the logarithms of the source in the final theorem.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.Potential.adSeries` — `Σ_m a_m ad_Q^m Φ`, for coefficients with `|a_m| ≤ 1 / m!`.
* `ManyBody.Potential.conjPot` — the potential of `e^Q Φ e^{-Q}`.

## Main results

* `ManyBody.Potential.NormLE.iterate_adPot` — nested commutators.
* `ManyBody.Potential.NormLE.adSeries` — series of nested commutators.
* `ManyBody.Potential.totalOn_conjPot` — `(e^Q Φ e^{-Q})_Λ = e^{Q_Λ} Φ_Λ e^{-Q_Λ}`.
-/

open Finset NormedSpace

namespace ManyBody

/-! ### Power series of a bounded operator applied to a vector -/

section Series

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : ℕ → ℝ}

theorem norm_iterate_le (T : F →L[ℝ] F) (m : ℕ) (x : F) : ‖(⇑T)^[m] x‖ ≤ ‖T‖ ^ m * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc _ ≤ ‖T‖ * ‖(⇑T)^[m] x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ m * ‖x‖) := by gcongr
      _ = _ := by ring

theorem summable_smul_iterate [CompleteSpace F] (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹)
    (T : F →L[ℝ] F) (x : F) : Summable fun m ↦ a m • (⇑T)^[m] x := by
  refine Summable.of_norm_bounded (g := fun m ↦ ‖T‖ ^ m / m.factorial * ‖x‖)
    ((Real.summable_pow_div_factorial ‖T‖).mul_right _) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ (m.factorial : ℝ)⁻¹ * (‖T‖ ^ m * ‖x‖) := by
        gcongr
        exacts [ha m, norm_iterate_le T m x]
    _ = _ := by ring

theorem abs_inv_factorial_le (m : ℕ) : |(m.factorial : ℝ)⁻¹| ≤ (m.factorial : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]

theorem abs_inv_factorial_succ_le (m : ℕ) :
    |((m + 1).factorial : ℝ)⁻¹| ≤ (m.factorial : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact m.le_succ

theorem exp_apply_eq_tsum [CompleteSpace F] (T : F →L[ℝ] F) (x : F) :
    exp T x = ∑' m, (m.factorial : ℝ)⁻¹ • (⇑T)^[m] x := by
  have h := (ContinuousLinearMap.apply ℝ F x).hasSum (expSeries_hasSum_exp (𝕂 := ℝ) T)
  refine (h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_))
  have h1 : (T ^ m) x = (⇑T)^[m] x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ← ih, pow_succ']; rfl
  simp [expSeries_apply_eq, h1]

/-- `Σ_m T^m x / m! = x + Σ_m T^m (T x) / (m + 1)!`. -/
theorem tsum_inv_factorial_eq_add [CompleteSpace F] (T : F →L[ℝ] F) (x : F) :
    ∑' m, (m.factorial : ℝ)⁻¹ • (⇑T)^[m] x =
      x + ∑' m, ((m + 1).factorial : ℝ)⁻¹ • (⇑T)^[m] (T x) := by
  rw [(summable_smul_iterate abs_inv_factorial_le T x).tsum_eq_zero_add]
  simp [Function.iterate_succ_apply]

/-- **Conjugation by an exponential** is the exponential of the commutator:
`e^S X e^{-S} = Σ_m ad_S^m X / m!`. -/
theorem exp_mul_mul_exp_neg_eq_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (S X : A) :
    exp S * X * exp (-S) = ∑' m, (m.factorial : ℝ)⁻¹ • (fun Y ↦ ⁅S, Y⁆)^[m] X := by
  let _ : NormedAlgebra ℚ (A →L[ℝ] A) := NormedAlgebra.restrictScalars ℚ ℝ _
  set L : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A S
  set R : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip (-S)
  have hLR : Commute L R := by
    ext Y
    simp [L, R, mul_assoc]
  have hL : ∀ Y, exp L Y = exp S * Y := fun Y ↦ by
    have h := (expSeries_hasSum_exp (𝕂 := ℝ) S).mul_right Y
    rw [exp_apply_eq_tsum, ← h.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have h1 : ∀ m : ℕ, (⇑L)^[m] Y = S ^ m * Y := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]; rfl
    rw [h1, expSeries_apply_eq, smul_mul_assoc]
  have hR : ∀ Y, exp R Y = Y * exp (-S) := fun Y ↦ by
    have h := (expSeries_hasSum_exp (𝕂 := ℝ) (-S)).mul_left Y
    rw [exp_apply_eq_tsum, ← h.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have h1 : ∀ m : ℕ, (⇑R)^[m] Y = Y * (-S) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ, ← mul_assoc]; rfl
    rw [h1, expSeries_apply_eq, mul_smul_comm]
  have h := congrArg (fun T : A →L[ℝ] A ↦ T X) (exp_add_of_commute hLR)
  have hfun : (⇑(L + R) : A → A) = fun Y ↦ ⁅S, Y⁆ := by
    funext Y
    simp [L, R, Ring.lie_def, sub_eq_add_neg]
  change exp (L + R) X = exp L (exp R X) at h
  rw [hL, hR] at h
  rw [mul_assoc, ← h, exp_apply_eq_tsum, hfun]

end Series

namespace Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] {u : Finset V → ℝ}

/-! ### Nested commutators -/

section Iterate

variable {κ κ' q p : ℝ} {Q Φ : Finset V → A}

/-- **Nested commutators of a potential**: for `0 ≤ κ' < κ`,
`‖ad_Q^m Φ‖_{κ'} ≤ m! r^m ‖Φ‖_κ` with `r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ')`. -/
theorem NormLE.iterate_adPot (hQ : NormLE κ Q q u) (hΦ : NormLE κ Φ p u) (hu : IsWeight u)
    (hκ' : 0 ≤ κ') (h : κ' < κ) (m : ℕ) :
    NormLE κ' ((Potential.adPot Q)^[m] Φ)
      (m.factorial * (4 * Real.exp (-κ') * q / (κ - κ')) ^ m * p) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := hQ.nonneg
  have hΦ0 := hΦ.nonneg
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using hΦ.mono_rate hu h.le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := (κ - κ') / m with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := 4 * Real.exp (-κ') / (Real.exp 1 * s) * q with hC
  have hC0 : 0 ≤ C := by positivity
  have hstep : ∀ j ≤ m, NormLE (κ - j * s) ((Potential.adPot Q)^[j] Φ) (C ^ j * p) u := by
    intro j
    induction j with
    | zero => simpa using hΦ
    | succ j ih =>
      intro hj
      have h1 : κ' ≤ κ - (j + 1 : ℕ) * s := by
        have h2 : ((j + 1 : ℕ) : ℝ) * s ≤ m * s := by gcongr
        have h3 : (m : ℝ) * s = κ - κ' := by rw [hs]; field_simp
        linarith
      have h2 : κ - (j + 1 : ℕ) * s < κ - j * s := by push_cast; nlinarith
      have h3 : κ - j * s ≤ κ := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [Function.iterate_succ_apply']
      refine ((hQ.mono_rate hu h3).adPot (ih (Nat.le_of_succ_le hj)) hu (hκ'.trans h1) h2).mono ?_
      have h4 : κ - j * s - (κ - (j + 1 : ℕ) * s) = s := by push_cast; ring
      rw [h4]
      calc _ ≤ 4 * Real.exp (-κ') / (Real.exp 1 * s) * (q * (C ^ j * p)) := by gcongr
        _ = _ := by rw [hC]; ring
  have h1 := hstep m le_rfl
  have h2 : κ - m * s = κ' := by rw [hs]; field_simp; ring
  rw [h2] at h1
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ hΦ0)
  have h3 : C = m * Real.exp (-1) * (4 * Real.exp (-κ') * q / (κ - κ')) := by
    rw [hC, hs, Real.exp_neg 1]
    field_simp
  rw [h3, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h4 := Real.pow_div_factorial_le_exp (m : ℝ) hm'.le m
  rw [div_le_iff₀ (by positivity)] at h4
  rw [mul_pow, ← Real.exp_natCast_mul]
  calc (m : ℝ) ^ m * Real.exp (m * -1)
      ≤ Real.exp m * m.factorial * Real.exp (m * -1) := by gcongr
    _ = m.factorial * (Real.exp m * Real.exp (m * -1)) := by ring
    _ = m.factorial := by rw [← Real.exp_add]; simp

/-- The nested commutators in a finite region are bounded by the terms in that region. -/
theorem sum_norm_iterate_adPot_le (Q Φ : Finset V → A) (Λ : Finset V) (m : ℕ) :
    ∑ Z ∈ Λ.powerset, ‖(adPot Q)^[m] Φ Z‖ ≤
      (2 * ∑ Z ∈ Λ.powerset, ‖Q Z‖) ^ m * ∑ Z ∈ Λ.powerset, ‖Φ Z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set Ψ := (adPot Q)^[m] Φ
    calc _ ≤ ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2, 2 * (‖Q p.1‖ * ‖Ψ p.2‖) :=
          (sum_le_sum fun Z _ ↦ norm_adPot_le Q Ψ Z).trans_eq
            (sum_powerset_pairs Λ fun _ p ↦ 2 * (‖Q p.1‖ * ‖Ψ p.2‖))
      _ ≤ ∑ p ∈ Λ.powerset ×ˢ Λ.powerset, 2 * (‖Q p.1‖ * ‖Ψ p.2‖) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (2 * ∑ Z ∈ Λ.powerset, ‖Q Z‖) * ∑ Z ∈ Λ.powerset, ‖Ψ Z‖ := by
          rw [← mul_sum, sum_product, mul_assoc, sum_mul_sum]
      _ ≤ (2 * ∑ Z ∈ Λ.powerset, ‖Q Z‖) *
            ((2 * ∑ Z ∈ Λ.powerset, ‖Q Z‖) ^ m * ∑ Z ∈ Λ.powerset, ‖Φ Z‖) := by gcongr
      _ = _ := by ring

end Iterate

/-! ### Series of nested commutators -/

variable [NormedAlgebra ℂ A]

section Series

/-- **The series `Σ_m a_m ad_Q^m Φ`** of nested commutators of potentials. -/
noncomputable def adSeries (a : ℕ → ℝ) (Q Φ : Finset V → A) : Finset V → A :=
  ∑' m, a m • (adPot Q)^[m] Φ

/-- **The potential of `e^Q Φ e^{-Q}`**: `Σ_m ad_Q^m Φ / m!`. Source: arXiv:1509.05386, lines
660–664. -/
noncomputable def conjPot (Q Φ : Finset V → A) : Finset V → A :=
  adSeries (fun m ↦ (m.factorial : ℝ)⁻¹) Q Φ

variable [CompleteSpace A] {a b : ℕ → ℝ} {Q Φ Ψ : Finset V → A}

theorem hasSum_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A) :
    HasSum (fun m ↦ a m • (adPot Q)^[m] Φ) (adSeries a Q Φ) := by
  refine Summable.hasSum (Pi.summable.mpr fun Z ↦ ?_)
  refine Summable.of_norm_bounded (g := fun m ↦ (2 * ∑ W ∈ Z.powerset, ‖Q W‖) ^ m / m.factorial *
    ∑ W ∈ Z.powerset, ‖Φ W‖) ((Real.summable_pow_div_factorial _).mul_right _) fun m ↦ ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  calc _ ≤ (m.factorial : ℝ)⁻¹ * ((2 * ∑ W ∈ Z.powerset, ‖Q W‖) ^ m * ∑ W ∈ Z.powerset, ‖Φ W‖) :=
        mul_le_mul (ha m) ((single_le_sum (f := fun W ↦ ‖(adPot Q)^[m] Φ W‖)
          (fun W _ ↦ norm_nonneg _) (mem_powerset_self Z)).trans
            (sum_norm_iterate_adPot_le Q Φ Z m)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem hasSum_adSeries_apply (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A)
    (Z : Finset V) : HasSum (fun m ↦ a m • (adPot Q)^[m] Φ Z) (adSeries a Q Φ Z) :=
  Pi.hasSum.mp (hasSum_adSeries ha Q Φ) Z

/-- On the empty region the series consists of its term of order zero. -/
theorem adSeries_empty (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A) :
    adSeries a Q Φ ∅ = a 0 • Φ ∅ := by
  rw [← (hasSum_adSeries_apply ha Q Φ ∅).tsum_eq, tsum_eq_single 0]
  · rfl
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Function.iterate_succ_apply', adPot_empty, smul_zero]

/-- A conjugation does not change the term on the empty region. -/
theorem conjPot_empty (Q Φ : Finset V → A) : conjPot Q Φ ∅ = Φ ∅ := by
  rw [conjPot, adSeries_empty abs_inv_factorial_le]
  simp

/-- **The norm of a series of nested commutators that starts at order `k`**: for
`0 ≤ κ' < κ` and `4 e^{-κ'} ‖Q‖_κ / (κ - κ') ≤ r < 1`,
`‖Σ_{m ≥ k} a_m ad_Q^m Φ‖_{κ'} ≤ r^k / (1 - r) ‖Φ‖_κ`. -/
theorem NormLE.adSeries_pow (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) {k : ℕ}
    (ha0 : ∀ m < k, a m = 0) {κ κ' q p r : ℝ} (hQ : NormLE κ Q q u) (hΦ : NormLE κ Φ p u)
    (hu : IsWeight u) (hκ' : 0 ≤ κ') (h : κ' < κ) (hr : 4 * Real.exp (-κ') * q / (κ - κ') ≤ r)
    (hr1 : r < 1) : NormLE κ' (Potential.adSeries a Q Φ) (r ^ k / (1 - r) * p) u := by
  intro x Λ
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 : 0 ≤ q := @NormLE.nonneg _ _ _ _ _ _ _ _ ⟨x⟩ hQ
  have hΦ0 : 0 ≤ p := @NormLE.nonneg _ _ _ _ _ _ _ _ ⟨x⟩ hΦ
  have hq0 : 0 ≤ 4 * Real.exp (-κ') * q / (κ - κ') := by positivity
  have hr0 : 0 ≤ r := hq0.trans hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hu0 := hu.nonneg
  -- the partial sum over the regions in `Λ` that contain `x`
  set ν : (Finset V → A) → ℝ := fun Ψ ↦
    ∑ Z ∈ Λ.powerset with x ∈ Z, u Z * (Real.exp (κ' * #Z) * ‖Ψ Z‖) with hν
  have hterm : ∀ m, ν (a m • (Potential.adPot Q)^[m] Φ) ≤ (if m < k then 0 else r ^ m) * p := by
    intro m
    split_ifs with hm
    · simp [hν, ha0 m hm]
    have h1 : ν (a m • (Potential.adPot Q)^[m] Φ) = |a m| * ν ((Potential.adPot Q)^[m] Φ) := by
      simp only [hν, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_sum]
      exact sum_congr rfl fun Z _ ↦ by ring
    rw [h1]
    calc _ ≤ (m.factorial : ℝ)⁻¹ * (m.factorial *
          (4 * Real.exp (-κ') * q / (κ - κ')) ^ m * p) := by
          have h3 : 0 ≤ ν ((Potential.adPot Q)^[m] Φ) :=
            sum_nonneg fun Z _ ↦ mul_nonneg (hu0 Z) (by positivity)
          exact mul_le_mul (ha m) (hQ.iterate_adPot hΦ hu hκ' h m x Λ) h3 (by positivity)
      _ = (4 * Real.exp (-κ') * q / (κ - κ')) ^ m * p := by
          have : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ _ := by gcongr
  have hgeo : HasSum (fun m : ℕ ↦ (if m < k then 0 else r ^ m) * p) (r ^ k / (1 - r) * p) := by
    refine HasSum.mul_right _ ?_
    rw [← hasSum_nat_add_iff' k, sum_eq_zero fun m hm ↦ ite_eq_left (mem_range.mp hm), sub_zero]
    simp only [Nat.not_lt.mpr (Nat.le_add_left k _), ite_false, pow_add, div_eq_mul_inv]
    rw [mul_comm]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right _
  -- the partial sums are bounded, and `ν` is continuous
  have hcont : Continuous ν := by
    simp only [hν]
    fun_prop
  refine le_of_tendsto ((hcont.tendsto _).comp (hasSum_adSeries ha Q Φ))
    (Filter.Eventually.of_forall fun s ↦ ?_)
  calc ν (∑ m ∈ s, a m • (Potential.adPot Q)^[m] Φ)
      ≤ ∑ m ∈ s, ν (a m • (Potential.adPot Q)^[m] Φ) := by
        simp only [hν]
        rw [sum_comm]
        refine sum_le_sum fun Z _ ↦ ?_
        rw [← mul_sum, ← mul_sum, Finset.sum_apply]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le) (hu0 Z)
    _ ≤ ∑ m ∈ s, (if m < k then 0 else r ^ m) * p := sum_le_sum fun m _ ↦ hterm m
    _ ≤ _ := sum_le_hasSum s (fun m _ ↦ by split_ifs <;> positivity) hgeo

/-- **The norm of a series of nested commutators without the term of order zero**: for
`0 ≤ κ' < κ` and `4 e^{-κ'} ‖Q‖_κ / (κ - κ') ≤ r < 1`,
`‖Σ_{m ≥ 1} a_m ad_Q^m Φ‖_{κ'} ≤ r / (1 - r) ‖Φ‖_κ`. Source, with another constant:
arXiv:1509.05386, `lem: main`, line 993. -/
theorem NormLE.adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (ha0 : a 0 = 0) {κ κ' q p r : ℝ}
    (hQ : NormLE κ Q q u) (hΦ : NormLE κ Φ p u) (hu : IsWeight u) (hκ' : 0 ≤ κ') (h : κ' < κ)
    (hr : 4 * Real.exp (-κ') * q / (κ - κ') ≤ r) (hr1 : r < 1) :
    NormLE κ' (Potential.adSeries a Q Φ) (r / (1 - r) * p) u := by
  have h1 := NormLE.adSeries_pow ha (k := 1)
    (fun m hm ↦ by rw [Nat.lt_one_iff.mp hm, ha0]) hQ hΦ hu hκ' h hr hr1
  rwa [pow_one] at h1

/-- The norm of a series of nested commutators that starts at order `k`, for `localNorm`. -/
theorem localNorm_adSeries_le_pow (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) {k : ℕ}
    (ha0 : ∀ m < k, a m = 0) {κ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A) {r : ℝ}
    (hr : 4 * Real.exp (-κ') * localNorm κ Q u / (κ - κ') ≤ r) (hr1 : r < 1)
    (hu : IsWeight u := by region_weight) (hQ : HasFiniteNorm κ Q u := by finite_norm)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) :
    localNorm κ' (adSeries a Q Φ) u ≤ r ^ k / (1 - r) * localNorm κ Φ u := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := localNorm_nonneg κ Q hu
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  exact (NormLE.adSeries_pow ha ha0 (hQ.normLE hu) (hΦ.normLE hu) hu hκ' h hr hr1).localNorm_le
    (mul_nonneg (div_nonneg (pow_nonneg hr0 k) (sub_pos.mpr hr1).le) (localNorm_nonneg κ Φ hu)) hu

theorem adSeries_sub (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹)
    (hb : ∀ m, |b m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A) :
    adSeries a Q Φ - adSeries b Q Φ = adSeries (fun m ↦ a m - b m) Q Φ := by
  have h := (hasSum_adSeries ha Q Φ).sub (hasSum_adSeries hb Q Φ)
  simp only [← sub_smul] at h
  exact h.tsum_eq.symm

/-- `e^Q Φ e^{-Q} - Φ = Σ_{m ≥ 1} ad_Q^m Φ / m!`. -/
theorem conjPot_sub (Q Φ : Finset V → A) :
    conjPot Q Φ - Φ = adSeries (fun m ↦ if m = 0 then 0 else (m.factorial : ℝ)⁻¹) Q Φ := by
  have h0 : HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℝ) else 0) • (adPot Q)^[m] Φ) Φ := by
    have h := hasSum_ite_eq (0 : ℕ) Φ
    refine h.congr_fun fun m ↦ ?_
    split_ifs with hm
    · simp [hm]
    · simp
  have h := (hasSum_adSeries abs_inv_factorial_le Q Φ).sub h0
  simp only [← sub_smul] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  by_cases hm : m = 0 <;> simp [hm]

/-- **Conjugation by the exponential of a potential changes a potential little**: for
`0 ≤ κ' < κ` and `4 e^{-κ'} ‖Q‖_κ / (κ - κ') ≤ r < 1`,
`‖e^Q Φ e^{-Q} - Φ‖_{κ'} ≤ r / (1 - r) ‖Φ‖_κ`; compare arXiv:1509.05386, `lem: main`. -/
theorem NormLE.conjPot_sub {κ κ' q p r : ℝ} (hQ : NormLE κ Q q u) (hΦ : NormLE κ Φ p u)
    (hu : IsWeight u) (hκ' : 0 ≤ κ') (h : κ' < κ) (hr : 4 * Real.exp (-κ') * q / (κ - κ') ≤ r)
    (hr1 : r < 1) : NormLE κ' (conjPot Q Φ - Φ) (r / (1 - r) * p) u := by
  rw [Potential.conjPot_sub]
  refine NormLE.adSeries (fun m ↦ ?_) (by simp) hQ hΦ hu hκ' h hr hr1
  split_ifs
  · simp
  · exact abs_inv_factorial_le m

/-! ### Locality, operators and adjoints -/

variable {𝔄 : LocalNet ℂ V A}

omit [CompleteSpace A] in
theorem IsLocal.iterate_adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) (m : ℕ) :
    IsLocal 𝔄 ((Potential.adPot Q)^[m] Φ) := by
  induction m with
  | zero => exact hΦ
  | succ m ih => rw [Function.iterate_succ_apply']; exact hQ.adPot ih

/-- The series is local if the local algebras are closed. -/
theorem IsLocal.adSeries (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) :
    IsLocal 𝔄 (Potential.adSeries a Q Φ) := fun Z ↦ by
  refine (hcl Z).mem_of_tendsto (hasSum_adSeries_apply ha Q Φ Z) (Filter.Eventually.of_forall
    fun s ↦ sum_mem fun m _ ↦ ?_)
  rw [← Complex.coe_smul]
  exact (𝔄.region Z).smul_mem (hQ.iterate_adPot hΦ m Z) _

theorem IsLocal.conjPot (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) : IsLocal 𝔄 (Potential.conjPot Q Φ) :=
  IsLocal.adSeries hcl abs_inv_factorial_le hQ hΦ

omit [CompleteSpace A] in
theorem totalOn_iterate_adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) (m : ℕ) :
    totalOn Λ ((adPot Q)^[m] Φ) = (fun Y ↦ ⁅totalOn Λ Q, Y⁆)^[m] (totalOn Λ Φ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      totalOn_adPot hQ (hQ.iterate_adPot hΦ m), ih]

/-- The series of nested commutators of the operators converges to the operator of the series, in
every finite region. -/
theorem hasSum_totalOn_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) :
    HasSum (fun m ↦ a m • (fun Y ↦ ⁅totalOn Λ Q, Y⁆)^[m] (totalOn Λ Φ))
      (totalOn Λ (adSeries a Q Φ)) := by
  have h := hasSum_sum (s := Λ.powerset) fun Z _ ↦ hasSum_adSeries_apply ha Q Φ Z
  simp only [← smul_sum] at h
  refine h.congr_fun fun m ↦ ?_
  rw [← totalOn_iterate_adPot hQ hΦ]
  rfl

/-- The operator of the series is the series of nested commutators of the operators. -/
theorem totalOn_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) :
    totalOn Λ (adSeries a Q Φ) = ∑' m, a m • (fun Y ↦ ⁅totalOn Λ Q, Y⁆)^[m] (totalOn Λ Φ) :=
  (hasSum_totalOn_adSeries ha hQ hΦ Λ).tsum_eq.symm

/-- **The operator of `conjPot Q Φ`** in the finite region `Λ` is `e^{Q_Λ} Φ_Λ e^{-Q_Λ}`. -/
theorem totalOn_conjPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) :
    totalOn Λ (conjPot Q Φ) = exp (totalOn Λ Q) * totalOn Λ Φ * exp (-totalOn Λ Q) := by
  rw [conjPot, totalOn_adSeries abs_inv_factorial_le hQ hΦ, exp_mul_mul_exp_neg_eq_tsum]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem SupportedOn.iterate_adPot {P R : Finset V → Prop} (hQ : SupportedOn P Q)
    (hΦ : SupportedOn R Φ) (h : ∀ Z₁ Z₂, P Z₁ → R Z₂ → ¬Disjoint Z₁ Z₂ → R (Z₁ ∪ Z₂)) (m : ℕ) :
    SupportedOn R ((Potential.adPot Q)^[m] Φ) := by
  induction m with
  | zero => exact hΦ
  | succ m ih => rw [Function.iterate_succ_apply']; exact hQ.adPot ih h

/-- The series preserves supports that are preserved by unions with the regions of `Q`. -/
theorem SupportedOn.adSeries {P R : Finset V → Prop} (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹)
    (hQ : SupportedOn P Q) (hΦ : SupportedOn R Φ)
    (h : ∀ Z₁ Z₂, P Z₁ → R Z₂ → ¬Disjoint Z₁ Z₂ → R (Z₁ ∪ Z₂)) :
    SupportedOn R (Potential.adSeries a Q Φ) := fun Z hZ ↦ by
  rw [← (hasSum_adSeries_apply ha Q Φ Z).tsum_eq]
  simp [fun m ↦ hQ.iterate_adPot hΦ h m Z hZ]

theorem SupportedOn.conjPot {P R : Finset V → Prop} (hQ : SupportedOn P Q)
    (hΦ : SupportedOn R Φ) (h : ∀ Z₁ Z₂, P Z₁ → R Z₂ → ¬Disjoint Z₁ Z₂ → R (Z₁ ∪ Z₂)) :
    SupportedOn R (Potential.conjPot Q Φ) :=
  hQ.adSeries abs_inv_factorial_le hΦ h

variable [StarRing A] [ContinuousStar A] [StarModule ℂ A]

omit [NormedAlgebra ℂ A] [CompleteSpace A] [ContinuousStar A] [StarModule ℂ A] in
theorem star_iterate_adPot (hQ : star Q = -Q) (hΦ : star Φ = Φ) (m : ℕ) :
    star ((adPot Q)^[m] Φ) = (adPot Q)^[m] Φ := by
  induction m with
  | zero => exact hΦ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set Ψ := (adPot Q)^[m] Φ
    funext Z
    simp only [Pi.star_apply, adPot, star_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    have h1 : star (Q p.1) = -Q p.1 := congrFun hQ p.1
    have h2 : star (Ψ p.2) = Ψ p.2 := congrFun ih p.2
    rw [Ring.lie_def, star_sub, star_mul, star_mul, h1, h2]
    noncomm_ring

/-- For skew-adjoint `Q` and self-adjoint `Φ` the terms of the series are self-adjoint. -/
theorem star_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : star Q = -Q)
    (hΦ : star Φ = Φ) : star (adSeries a Q Φ) = adSeries a Q Φ := by
  funext Z
  have h := (hasSum_adSeries_apply ha Q Φ Z).star
  rw [Pi.star_apply, ← h.tsum_eq, ← (hasSum_adSeries_apply ha Q Φ Z).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have h1 : star ((adPot Q)^[m] Φ Z) = (adPot Q)^[m] Φ Z :=
    congrFun (star_iterate_adPot hQ hΦ m) Z
  rw [← Complex.coe_smul, star_smul, h1, Complex.star_def, Complex.conj_ofReal]

end Series

end Potential

end ManyBody
