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
(`localNorm_iterate_adPot_le`). Hence, for `r < 1`, the operator `e^Q Φ e^{-Q} - Φ` has a
potential of norm at most `r / (1 - r) ‖Φ‖_κ` (`localNorm_adSeries_le`).

**Comparison with the source.** The key lemma of arXiv:1509.05386, `lem: main` (line 993), bounds
the same potential by `18 / ((κ - κ') κ') ‖Q‖_κ ‖Φ‖_κ` under `3 ‖Q‖_κ ≤ κ - κ'`, by a cluster
expansion. The bound here, `8 e^{-κ'} / (κ - κ') ‖Q‖_κ ‖Φ‖_κ` for `8 e^{-κ'} ‖Q‖_κ ≤ κ - κ'`
(`localNorm_conjPot_sub_le`), is smaller for every `κ' > 0`, as `8 e^{-κ'} < 3 / κ'`, and stays
finite at `κ' = 0`. It is the absence of the factor `1 / κ'` and the freedom in the choice of
the decay rates that remove the logarithms of the source in the final theorem.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.Potential.adSeries` — `Σ_m a_m ad_Q^m Φ`, for coefficients with `|a_m| ≤ 1 / m!`.
* `ManyBody.Potential.conjPot` — the potential of `e^Q Φ e^{-Q}`.

## Main results

* `ManyBody.Potential.localNorm_iterate_adPot_le` — nested commutators.
* `ManyBody.Potential.localNorm_adSeries_le` — series of nested commutators.
* `ManyBody.Potential.total_conjPot` — `Σ_Z (e^Q Φ e^{-Q})_Z = e^{Σ_Z Q_Z} (Σ_Z Φ_Z) e^{-Σ_Z Q_Z}`.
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

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [NormedRing A]

/-! ### Nested commutators -/

section Iterate

variable {κ κ' : ℝ}

/-- **Nested commutators of a potential**: for `0 ≤ κ' < κ`,
`‖ad_Q^m Φ‖_{κ'} ≤ m! r^m ‖Φ‖_κ` with `r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ')`. -/
theorem localNorm_iterate_adPot_le (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A) (m : ℕ) :
    localNorm κ' ((adPot Q)^[m] Φ) ≤
      m.factorial * (4 * Real.exp (-κ') * localNorm κ Q / (κ - κ')) ^ m * localNorm κ Φ := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := localNorm_nonneg κ Q
  have hΦ0 := localNorm_nonneg κ Φ
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using localNorm_mono h.le Φ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := (κ - κ') / m with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := 4 * Real.exp (-κ') / (Real.exp 1 * s) * localNorm κ Q with hC
  have hC0 : 0 ≤ C := by positivity
  have hstep : ∀ j ≤ m, localNorm (κ - j * s) ((adPot Q)^[j] Φ) ≤ C ^ j * localNorm κ Φ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 : κ' ≤ κ - (j + 1 : ℕ) * s := by
        have h2 : ((j + 1 : ℕ) : ℝ) * s ≤ m * s := by gcongr
        have h3 : (m : ℝ) * s = κ - κ' := by rw [hs]; field_simp
        linarith
      have h2 : κ - (j + 1 : ℕ) * s < κ - j * s := by push_cast; nlinarith
      have h3 : κ - j * s ≤ κ := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [Function.iterate_succ_apply']
      refine (localNorm_adPot_le (hκ'.trans h1) h2 Q _).trans ?_
      have h4 : κ - j * s - (κ - (j + 1 : ℕ) * s) = s := by push_cast; ring
      rw [h4]
      calc _ ≤ 4 * Real.exp (-κ') / (Real.exp 1 * s) *
            (localNorm κ Q * (C ^ j * localNorm κ Φ)) := by
            have h5 := localNorm_nonneg (κ - j * s) Q
            have h6 := localNorm_nonneg (κ - j * s) ((adPot Q)^[j] Φ)
            gcongr
            · exact localNorm_mono h3 Q
            · exact ih (Nat.le_of_succ_le hj)
        _ = _ := by rw [hC]; ring
  have h1 := hstep m le_rfl
  have h2 : κ - m * s = κ' := by rw [hs]; field_simp; ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hΦ0)
  have h3 : C = m * Real.exp (-1) * (4 * Real.exp (-κ') * localNorm κ Q / (κ - κ')) := by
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

end Iterate

/-! ### Series of nested commutators -/

variable [NormedAlgebra ℂ A]

section Series

/-- The commutator with a potential, as a bounded operator on potentials. -/
noncomputable def adCLM (Q : Finset V → A) : (Finset V → A) →L[ℝ] (Finset V → A) :=
  ContinuousLinearMap.pi fun Z ↦
    ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z,
      (ContinuousLinearMap.mul ℝ A (Q p.1) - (ContinuousLinearMap.mul ℝ A).flip (Q p.1)).comp
        (ContinuousLinearMap.proj p.2)

theorem coe_adCLM (Q : Finset V → A) : ⇑(adCLM Q) = adPot Q := by
  funext Φ Z
  simp [adCLM, adPot, Ring.lie_def]

/-- **The series `Σ_m a_m ad_Q^m Φ`** of nested commutators of potentials. -/
noncomputable def adSeries (a : ℕ → ℝ) (Q Φ : Finset V → A) : Finset V → A :=
  ∑' m, a m • (adPot Q)^[m] Φ

/-- **The potential of `e^Q Φ e^{-Q}`**: `Σ_m ad_Q^m Φ / m!`. Source: arXiv:1509.05386, lines
667–671. -/
noncomputable def conjPot (Q Φ : Finset V → A) : Finset V → A :=
  adSeries (fun m ↦ (m.factorial : ℝ)⁻¹) Q Φ

variable [CompleteSpace A] {a b : ℕ → ℝ} {Q Φ Ψ : Finset V → A}

theorem hasSum_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A) :
    HasSum (fun m ↦ a m • (adPot Q)^[m] Φ) (adSeries a Q Φ) := by
  have h := summable_smul_iterate ha (adCLM Q) Φ
  rw [coe_adCLM] at h
  exact h.hasSum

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
`0 ≤ κ' < κ` and `r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ') < 1`,
`‖Σ_{m ≥ k} a_m ad_Q^m Φ‖_{κ'} ≤ r^k / (1 - r) ‖Φ‖_κ`. -/
theorem localNorm_adSeries_le_pow (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) {k : ℕ}
    (ha0 : ∀ m < k, a m = 0) {κ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A) {r : ℝ}
    (hr : 4 * Real.exp (-κ') * localNorm κ Q / (κ - κ') ≤ r) (hr1 : r < 1) :
    localNorm κ' (adSeries a Q Φ) ≤ r ^ k / (1 - r) * localNorm κ Φ := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := localNorm_nonneg κ Q
  have hΦ0 := localNorm_nonneg κ Φ
  have hq0 : 0 ≤ 4 * Real.exp (-κ') * localNorm κ Q / (κ - κ') := by positivity
  have hr0 : 0 ≤ r := hq0.trans hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine localNorm_le (by positivity) fun x ↦ ?_
  have hterm : ∀ m, siteNorm κ' (a m • (adPot Q)^[m] Φ) x ≤
      (if m < k then 0 else r ^ m) * localNorm κ Φ := by
    intro m
    split_ifs with hm
    · simp [ha0 m hm, siteNorm]
    have h1 : siteNorm κ' (a m • (adPot Q)^[m] Φ) x = |a m| * siteNorm κ' ((adPot Q)^[m] Φ) x := by
      simp only [siteNorm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_sum]
      exact sum_congr rfl fun Z _ ↦ by ring
    rw [h1]
    calc _ ≤ (m.factorial : ℝ)⁻¹ * (m.factorial *
          (4 * Real.exp (-κ') * localNorm κ Q / (κ - κ')) ^ m * localNorm κ Φ) := by
          have h3 := siteNorm_nonneg κ' ((adPot Q)^[m] Φ) x
          gcongr
          · exact ha m
          · exact (siteNorm_le_localNorm _ _ _).trans (localNorm_iterate_adPot_le hκ' h Q Φ m)
      _ = (4 * Real.exp (-κ') * localNorm κ Q / (κ - κ')) ^ m * localNorm κ Φ := by
          have : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ _ := by gcongr
  have hgeo : HasSum (fun m : ℕ ↦ (if m < k then 0 else r ^ m) * localNorm κ Φ)
      (r ^ k / (1 - r) * localNorm κ Φ) := by
    refine HasSum.mul_right _ ?_
    rw [← hasSum_nat_add_iff' k, sum_eq_zero fun m hm ↦ ite_eq_left (mem_range.mp hm), sub_zero]
    simp only [Nat.not_lt.mpr (Nat.le_add_left k _), ite_false, pow_add, div_eq_mul_inv]
    rw [mul_comm]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right _
  -- the partial sums are bounded, and the norm at a site is continuous
  have hcont : Continuous fun Ψ : Finset V → A ↦ siteNorm κ' Ψ x := by
    unfold siteNorm
    fun_prop
  refine le_of_tendsto ((hcont.tendsto _).comp (hasSum_adSeries ha Q Φ))
    (Filter.Eventually.of_forall fun s ↦ ?_)
  calc siteNorm κ' (∑ m ∈ s, a m • (adPot Q)^[m] Φ) x
      ≤ ∑ m ∈ s, siteNorm κ' (a m • (adPot Q)^[m] Φ) x := by
        simp only [siteNorm]
        rw [sum_comm]
        refine sum_le_sum fun Z _ ↦ ?_
        rw [← mul_sum, Finset.sum_apply]
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ m ∈ s, (if m < k then 0 else r ^ m) * localNorm κ Φ := sum_le_sum fun m _ ↦ hterm m
    _ ≤ _ := sum_le_hasSum s (fun m _ ↦ by split_ifs <;> positivity) hgeo

/-- **The norm of a series of nested commutators without the term of order zero**: for
`0 ≤ κ' < κ` and `r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ') < 1`,
`‖Σ_{m ≥ 1} a_m ad_Q^m Φ‖_{κ'} ≤ r / (1 - r) ‖Φ‖_κ`. Source, with another constant:
arXiv:1509.05386, `lem: main`, line 993. -/
theorem localNorm_adSeries_le (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (ha0 : a 0 = 0) {κ κ' : ℝ}
    (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A) {r : ℝ}
    (hr : 4 * Real.exp (-κ') * localNorm κ Q / (κ - κ') ≤ r) (hr1 : r < 1) :
    localNorm κ' (adSeries a Q Φ) ≤ r / (1 - r) * localNorm κ Φ := by
  have h1 := localNorm_adSeries_le_pow ha (k := 1)
    (fun m hm ↦ by rw [Nat.lt_one_iff.mp hm, ha0]) hκ' h Q Φ hr hr1
  rwa [pow_one] at h1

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
`0 ≤ κ' < κ` and `r = 4 e^{-κ'} ‖Q‖_κ / (κ - κ') < 1`,
`‖e^Q Φ e^{-Q} - Φ‖_{κ'} ≤ r / (1 - r) ‖Φ‖_κ`; compare arXiv:1509.05386, `lem: main`. -/
theorem localNorm_conjPot_sub_le {κ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A)
    {r : ℝ} (hr : 4 * Real.exp (-κ') * localNorm κ Q / (κ - κ') ≤ r) (hr1 : r < 1) :
    localNorm κ' (conjPot Q Φ - Φ) ≤ r / (1 - r) * localNorm κ Φ := by
  rw [conjPot_sub]
  refine localNorm_adSeries_le (fun m ↦ ?_) (by simp) hκ' h Q Φ hr hr1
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
theorem total_iterate_adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) (m : ℕ) :
    total ((adPot Q)^[m] Φ) = (fun Y ↦ ⁅total Q, Y⁆)^[m] (total Φ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      total_adPot hQ (hQ.iterate_adPot hΦ m), ih]

/-- The series of nested commutators of the operators converges to the operator of the series. -/
theorem hasSum_total_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) :
    HasSum (fun m ↦ a m • (fun Y ↦ ⁅total Q, Y⁆)^[m] (total Φ)) (total (adSeries a Q Φ)) := by
  have h := hasSum_sum (s := (univ : Finset (Finset V)))
    fun Z _ ↦ hasSum_adSeries_apply ha Q Φ Z
  simp only [← smul_sum] at h
  refine h.congr_fun fun m ↦ ?_
  rw [← total_iterate_adPot hQ hΦ]
  rfl

/-- The operator of the series is the series of nested commutators of the operators. -/
theorem total_adSeries (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) :
    total (adSeries a Q Φ) = ∑' m, a m • (fun Y ↦ ⁅total Q, Y⁆)^[m] (total Φ) :=
  (hasSum_total_adSeries ha hQ hΦ).tsum_eq.symm

/-- **The operator of `conjPot Q Φ`** is `e^{Σ_Z Q_Z} (Σ_Z Φ_Z) e^{-Σ_Z Q_Z}`. -/
theorem total_conjPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) :
    total (conjPot Q Φ) = exp (total Q) * total Φ * exp (-total Q) := by
  rw [conjPot, total_adSeries abs_inv_factorial_le hQ hΦ, exp_mul_mul_exp_neg_eq_tsum]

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
