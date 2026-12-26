/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CubicDimer.Count
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The rate of the fragmentation of the cubic dimer model

In the sector of the cubic dimer model with maximal winding along `z` and winding zero otherwise,
on a lattice with `L³` sites and `L` even, arXiv:2508.03802v1, `arXiv.tex`, takes as the largest
fragment the stacks of layers with winding zero (lines 616-624), whose number is `N_largest = n₀^L`
(`card_zeroStacks`; that they form one fragment is `reflTransGen_isFlip_iff`), and compares it with
the dimension `N_total` of the sector. Its equation `eq:upper` (lines 641-646) reads `lim N_largest / N_total < lim e^{-L ln(5) / 2}`. Both limits are
zero, and what the argument of the source gives is a claim on the rate:
```
-(1 / L) ln (N_largest / N_total) ≥ ln(5) / 2 = 0.804…   for large L.
```
It is derived from the approximation that the four windings `(±1, 0)`, `(0, ±1)` of a layer have in
the limit as many states as the winding zero (lines 633-638).

* **Without hypotheses**, the rate differs from `ln (Z / n₀)` by at most `2 ln(L³ + 1) / L`, where
  `Z` is the number of states of a layer (`abs_rate_sub_log_le`).
* **Conditional on the limit of the windings of a layer** (`WindingLimit`), the winding `(1, 0)` has
  in the limit the part `e^{-π / 2} = 0.207…` of the number of states with winding zero
  (`tendsto_card_winding_one_div`), and the rate converges to `ln θ² = 0.700…` with
  `θ = Σ_{w ∈ ℤ} e^{-π w² / 2}` (`tendsto_rate`). This is less than `ln(5) / 2`
  (`log_theta_sq_lt`), so the claim fails: `N_largest / N_total` is larger than `e^{-L ln(5) / 2}`
  by a factor that grows exponentially (`exists_exp_mul_le_ratio`).

The hypothesis `WindingLimit` is a theorem in the literature and not proved here: the windings of
dimers on a large torus are asymptotically a discrete Gaussian, arXiv:1310.2603v2 (Kenyon, Sun,
Wilson, *On the asymptotics of dimers on tori*), `torus.tex`, Theorem `t:gaussian.intro`, line 899.
For the `L × L` torus the covariance of this theorem has the determinant one and is invariant under
quarter turns and reflections, so it is the identity, and the symmetry under reversing all fluxes
gives the center zero.

The conclusion of the source that the fragmentation is weak, in the sense that the entropy per site
of the largest fragment is that of the sector, is not affected.
-/

open Filter Topology Finset Real

namespace LGT.CubicDimer

/-- The even lengths `L = 2, 4, 6, …`. -/
abbrev size (k : ℕ) : ℕ := 2 * (k + 1)

/-- The constant `θ = Σ_{w ∈ ℤ} e^{-π w² / 2}`. -/
noncomputable def theta : ℝ := ∑' w : ℤ, exp (-(π / 2) * (w : ℝ) ^ 2)

/-- **Hypothesis: the limit of the windings of a layer.** The part of the states of the `L × L`
layer with the winding `w` converges to `e^{-π |w|² / 2} / θ²`. A layer with the winding `w` has the
total flux `2 L w` in the normalization of `flux`. This is Theorem `t:gaussian.intro` of
arXiv:1310.2603v2 for the unweighted square lattice; it is not proved here. -/
def WindingLimit : Prop :=
  ∀ w : Fin 2 → ℤ, Tendsto (fun k ↦
    (Nat.card {e : Layer (size k) (size k) 1 // flux e.val = fun i ↦ 2 * size k * w i} : ℝ) /
      layerCount (size k) (size k)) atTop
    (𝓝 (exp (-(π / 2) * ((w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2)) / theta ^ 2))

/-- The part of the sector that the source takes as the largest fragment, `N_largest / N_total`. -/
noncomputable def ratio (k : ℕ) : ℝ :=
  (zeroCount (size k) (size k) : ℝ) ^ size k /
    Nat.card (MaximalSector (size k) (size k) (size k))

/-- The rate of the decay of `N_largest / N_total`. -/
noncomputable def rate (k : ℕ) : ℝ := -log (ratio k) / size k

/-! ### The rate without hypotheses -/

/-- The rate is `ln (Z / n₀)` up to a correction of the order `ln L / L`. -/
theorem abs_rate_sub_log_le {k : ℕ} (h : 0 < zeroCount (size k) (size k)) :
    |rate k - log (layerCount (size k) (size k) / zeroCount (size k) (size k))| ≤
      2 * log ((size k : ℝ) ^ 3 + 1) / size k := by
  have hZ : 0 < layerCount (size k) (size k) :=
    h.trans_le (Nat.card_le_card_of_injective _ Subtype.val_injective)
  have h1 := card_maximalSector_le (a := size k) (b := size k) (m := k + 1)
  have h2 := layerCount_pow_le (a := size k) (b := size k) (m := k + 1)
  have e : 2 * ((k + 1) * (size k * size k)) + 1 = size k ^ 3 + 1 := by
    simp only [size]; ring
  rw [e] at h2
  change Nat.card (MaximalSector (size k) (size k) (size k)) ≤ _ ^ size k at h1
  change _ ^ size k ≤ _ * Nat.card (MaximalSector (size k) (size k) (size k)) at h2
  have hN : 0 < Nat.card (MaximalSector (size k) (size k) (size k)) :=
    Nat.pos_of_mul_pos_left ((pow_pos hZ _).trans_le h2)
  have hL : (0 : ℝ) < size k := by exact_mod_cast (show 0 < 2 * (k + 1) by omega)
  have hZ' : (0 : ℝ) < layerCount (size k) (size k) := by exact_mod_cast hZ
  have h' : (0 : ℝ) < zeroCount (size k) (size k) := by exact_mod_cast h
  have hN' : (0 : ℝ) < Nat.card (MaximalSector (size k) (size k) (size k)) := by exact_mod_cast hN
  have h3 := log_le_log hN' (by exact_mod_cast h1 : (_ : ℝ) ≤ layerCount _ _ ^ size k)
  have h4 := log_le_log (pow_pos hZ' (size k)) (by exact_mod_cast h2 :
    (_ : ℝ) ≤ ((size k : ℝ) ^ 3 + 1) ^ 2 * Nat.card (MaximalSector (size k) (size k) (size k)))
  rw [log_mul (by positivity) hN'.ne', log_pow, log_pow] at h4
  rw [log_pow] at h3
  have e2 : rate k - log (layerCount (size k) (size k) / zeroCount (size k) (size k)) =
      (log (Nat.card (MaximalSector (size k) (size k) (size k))) -
        size k * log (layerCount (size k) (size k))) / size k := by
    rw [rate, ratio, log_div (by positivity) hN'.ne', log_pow, log_div hZ'.ne' h'.ne']
    field_simp
    ring
  have h5 : 0 ≤ log ((size k : ℝ) ^ 3 + 1) := log_nonneg (by nlinarith [pow_pos hL 3])
  rw [e2, abs_div, abs_of_pos hL]
  gcongr
  rw [abs_le]
  rw [Nat.cast_ofNat] at h4
  constructor <;> linarith

theorem tendsto_size : Tendsto (fun k ↦ (size k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ show k ≤ size k by
    simp only [size]; omega) tendsto_id)

theorem tendsto_correction :
    Tendsto (fun k ↦ 2 * log ((size k : ℝ) ^ 3 + 1) / size k) atTop (𝓝 0) := by
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_size)).const_mul 6
  rw [mul_zero] at h
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) h
  · have h1 : (0 : ℝ) ≤ (size k : ℝ) ^ 3 := by positivity
    have : 0 ≤ log ((size k : ℝ) ^ 3 + 1) := log_nonneg (by linarith)
    positivity
  · have hL : (0 : ℝ) ≤ size k := Nat.cast_nonneg _
    have h1 : log ((size k : ℝ) ^ 3 + 1) ≤ 3 * log (size k + 1) := by
      rw [← log_rpow (by positivity)]
      refine log_le_log (by positivity) ?_
      norm_cast
      ring_nf
      omega
    simp only [Function.comp_apply, pow_one, one_mul]
    rw [add_neg_cancel_right, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hL

/-! ### The constant -/

theorem exp_neg_pi_div_two_le : exp (-(π / 2)) ≤ 0.2234 := by
  have h1 : (4.4766 : ℝ) ≤ exp (3 / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    have h2 : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
    rw [← exp_natCast_mul] at h2
    rw [← exp_natCast_mul]
    have e : ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) * 1 := by norm_num
    rw [e]
    exact le_trans (by norm_num) h2
  have h3 : exp (-(π / 2)) ≤ exp (-(3 / 2)) := exp_le_exp.2 (by linarith [pi_gt_three])
  refine h3.trans ?_
  rw [exp_neg]
  exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)

/-- The sum over the positive integers is at most a geometric series. -/
theorem hasSum_theta : ∃ S ≤ (0.23 : ℝ),
    HasSum (fun w : ℤ ↦ exp (-(π / 2) * (w : ℝ) ^ 2)) (1 + S + S) := by
  set q := exp (-(π / 2)) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q ≤ 0.2234 := exp_neg_pi_div_two_le
  have hq3 : q ^ 3 ≤ 0.2234 ^ 3 := pow_le_pow_left₀ hq0.le hq1 3
  have hlt : q ^ 3 < 1 := hq3.trans_lt (by norm_num)
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg hq0.le 3) hlt).mul_left q
  have hle (n : ℕ) : exp (-(π / 2) * ((n : ℝ) + 1) ^ 2) ≤ q * (q ^ 3) ^ n := by
    rw [hq, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    push_cast
    nlinarith [pi_pos]
  have hs : Summable fun n : ℕ ↦ exp (-(π / 2) * ((n : ℝ) + 1) ^ 2) :=
    hg.summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) hle
  refine ⟨_, (hasSum_le hle hs.hasSum hg).trans ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    norm_num at hq3
    linarith
  · refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ exp (-(π / 2) * (n : ℝ) ^ 2)) 1
        (g := 1 + ∑' n : ℕ, exp (-(π / 2) * ((n : ℝ) + 1) ^ 2))).1
      refine h1 ?_
      simpa using hs.hasSum
    · convert hs.hasSum using 3 with n
      push_cast
      ring

theorem summable_theta : Summable fun w : ℤ ↦ exp (-(π / 2) * (w : ℝ) ^ 2) := by
  obtain ⟨S, -, h⟩ := hasSum_theta
  exact h.summable

theorem theta_pos : 0 < theta :=
  summable_theta.tsum_pos (fun _ ↦ (exp_pos _).le) 0 (exp_pos _)

theorem theta_le : theta ≤ 1.46 := by
  obtain ⟨S, hS, h⟩ := hasSum_theta
  rw [theta, h.tsum_eq]
  linarith

/-- `ln θ² < ln(5) / 2`. -/
theorem log_theta_sq_lt : log (theta ^ 2) < log 5 / 2 := by
  have h1 : theta ^ 2 ≤ 1.46 ^ 2 := pow_le_pow_left₀ theta_pos.le theta_le 2
  have h2 : log ((theta ^ 2) ^ 2) < log 5 :=
    log_lt_log (by have := theta_pos; positivity) (by
      calc (theta ^ 2) ^ 2 ≤ (1.46 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ < 5 := by norm_num)
  rw [log_pow] at h2
  push_cast at h2
  linarith

/-! ### The rate under the hypothesis -/

theorem WindingLimit.tendsto_zeroCount_div (h : WindingLimit) :
    Tendsto (fun k ↦ (zeroCount (size k) (size k) : ℝ) / layerCount (size k) (size k)) atTop
      (𝓝 (theta ^ 2)⁻¹) := by
  have h0 := h 0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero] at h0
  norm_num at h0
  exact h0

/-- **Conditional on `WindingLimit`: the windings `(1, 0)` and `(0, 0)` do not have the same number
of states in the limit**, as the source assumes (`n₁ ≈ n₀`, lines 633-638); the quotient converges
to `e^{-π / 2} = 0.207…`. -/
theorem tendsto_card_winding_one_div (h : WindingLimit) :
    Tendsto (fun k ↦ (Nat.card {e : Layer (size k) (size k) 1 //
      flux e.val = fun i ↦ 2 * size k * (![1, 0] : Fin 2 → ℤ) i} : ℝ) /
        zeroCount (size k) (size k)) atTop (𝓝 (exp (-(π / 2)))) := by
  have hθ : 0 < theta ^ 2 := pow_pos theta_pos 2
  have h0 := h.tendsto_zeroCount_div
  have h1 := (h ![1, 0]).div h0 (inv_ne_zero hθ.ne')
  have e : exp (-(π / 2) * (((![1, 0] : Fin 2 → ℤ) 0 : ℝ) ^ 2 +
      ((![1, 0] : Fin 2 → ℤ) 1 : ℝ) ^ 2)) / theta ^ 2 / (theta ^ 2)⁻¹ = exp (-(π / 2)) := by
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hθ.ne']
    simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [h0.eventually_const_lt (inv_pos.2 hθ)] with k hk
  have hZ : (layerCount (size k) (size k) : ℝ) ≠ 0 := fun h' ↦ by simp [h'] at hk
  exact div_div_div_cancel_right₀ hZ _ _

/-- **Conditional on `WindingLimit`: the rate converges to `ln θ²`.** -/
theorem tendsto_rate (h : WindingLimit) : Tendsto rate atTop (𝓝 (log (theta ^ 2))) := by
  have hθ : 0 < theta ^ 2 := pow_pos theta_pos 2
  have h0 := h.tendsto_zeroCount_div
  have h1 : Tendsto (fun k ↦
      log ((layerCount (size k) (size k) : ℝ) / zeroCount (size k) (size k))) atTop
      (𝓝 (log (theta ^ 2))) := by
    have := (h0.inv₀ (inv_ne_zero hθ.ne')).log (by simpa using hθ.ne')
    simpa only [inv_div, inv_inv] using this
  have h2 : ∀ᶠ k in atTop, 0 < zeroCount (size k) (size k) := by
    filter_upwards [h0.eventually_const_lt (inv_pos.2 hθ)] with k hk
    refine Nat.pos_of_ne_zero fun h' ↦ ?_
    rw [h'] at hk
    simp at hk
  have h3 : Tendsto (fun k ↦ rate k -
      log ((layerCount (size k) (size k) : ℝ) / zeroCount (size k) (size k))) atTop (𝓝 0) :=
    squeeze_zero_norm' (h2.mono fun k hk ↦ abs_rate_sub_log_le hk) tendsto_correction
  simpa using h3.add h1

/-- **Conditional on `WindingLimit`: the upper bound of the source on `N_largest / N_total` fails.**
For large `L` the ratio exceeds `e^{-L ln(5) / 2}` by a factor that grows exponentially with `L`. -/
theorem exists_exp_mul_le_ratio (h : WindingLimit) :
    ∃ c > 0, ∀ᶠ k in atTop, exp (c * size k) * exp (-(size k * (log 5 / 2))) ≤ ratio k := by
  obtain ⟨r, hr1, hr2⟩ := exists_between log_theta_sq_lt
  have hθ : 0 < theta ^ 2 := pow_pos theta_pos 2
  refine ⟨log 5 / 2 - r, by linarith, ?_⟩
  filter_upwards [(tendsto_rate h).eventually_lt_const hr1,
    h.tendsto_zeroCount_div.eventually_const_lt (inv_pos.2 hθ)] with k hk h0
  have hL : (0 : ℝ) < size k := by exact_mod_cast (show 0 < 2 * (k + 1) by omega)
  have hpos : 0 < ratio k := by
    have h1 : 0 < zeroCount (size k) (size k) := by
      refine Nat.pos_of_ne_zero fun h' ↦ ?_
      rw [h'] at h0
      simp at h0
    have h2 : 0 < Nat.card (MaximalSector (size k) (size k) (size k)) := by
      have h3 := card_zeroStacks (a := size k) (b := size k) (n := size k)
      refine lt_of_lt_of_le (b := zeroCount (size k) (size k) ^ size k) (pow_pos h1 _) ?_
      rw [← h3]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [ratio]
    positivity
  rw [← exp_add, ← le_log_iff_exp_le hpos]
  rw [rate, div_lt_iff₀ hL] at hk
  linarith

end LGT.CubicDimer
