/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinClusters

/-!
# Comparison of two random cluster laws through a shell

Let `p ≤ p'` be two sets of probabilities for the random clusters of
`LGTLean/Net/SpinClusters.lean` that agree on a set `K` of elements (the elements inside a box), and
let `F` be a function of the open elements. The difference of the two means of `F` is
estimated without a coupling of the laws and without an exploration.

* `LGT.SpinClusters.outerValues K p η` — the probabilities `p` in `K`, and the values `η` outside
  `K` (`1` for the elements of `η`, `0` for the others). The mean of `F` for these probabilities is
  the conditional mean of `F` given `η`, and the mean of `F` is the mean of its conditional means
  (`LGT.SpinClusters.sum_mul_weight_eq_outer`).
* `LGT.SpinClusters.sum_shell_le` — if `H` with `0 ≤ H ≤ 1` depends on the elements of a set `Q`
  only, its two means differ by at most the sum over `i ∈ Q` of the differences of the
  probabilities that `i` is open. *Reason:* `|O ∩ Q| ± H(O)` is increasing.
* `LGT.SpinClusters.mean_sub_mean_le` — **let the conditional means of `F` given the elements
  outside `K` be in an interval of the length `ℓ`, and let them be determined by the elements of `Q`
  whenever these are in a set of good configurations. Then**

  `mean' F - mean F ≤ ℓ (∑_{i ∈ Q} (P'(i open) - P(i open)) + P'(Q is not good))`.

With `Q` a shell around the box `K` this bounds the influence of the boundary of a large box by the
influence in the small box `K`, times the influence of the boundary on the elements of the shell.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p p' : E → ℝ}

/-- The sum of the weights is positive. -/
theorem sum_weight_pos_of_mem (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    0 < ∑ O, weight S p O :=
  FactorClusters.sum_weight_pos_of_mem (f := rankFactor S) hp hp1

variable (S) in
/-- **The mean of a function of the open elements.** -/
def mean (p : E → ℝ) (F : Finset E → ℝ) : ℝ :=
  (∑ O, F O * weight S p O) / ∑ O, weight S p O

theorem mean_mul (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean S p F * ∑ O, weight S p O = ∑ O, F O * weight S p O :=
  div_mul_cancel₀ _ (sum_weight_pos_of_mem hp hp1).ne'

theorem mean_const (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (c : ℝ) :
    mean S p (fun _ ↦ c) = c := by
  rw [mean, ← mul_sum, mul_div_cancel_right₀ _ (sum_weight_pos_of_mem hp hp1).ne']

theorem mean_add (F G : Finset E → ℝ) :
    mean S p (fun O ↦ F O + G O) = mean S p F + mean S p G := by
  simp only [mean, add_mul, sum_add_distrib, add_div]

theorem mean_const_mul (c : ℝ) (F : Finset E → ℝ) :
    mean S p (fun O ↦ c * F O) = c * mean S p F := by
  simp only [mean, mul_assoc, ← mul_sum, mul_div_assoc]

theorem mean_sum {ι : Type*} (Q : Finset ι) (F : ι → Finset E → ℝ) :
    mean S p (fun O ↦ ∑ i ∈ Q, F i O) = ∑ i ∈ Q, mean S p (F i) := by
  simp only [mean, sum_mul]
  rw [sum_comm, sum_div]

theorem mean_mono (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F G : Finset E → ℝ}
    (h : ∀ O, F O ≤ G O) : mean S p F ≤ mean S p G :=
  div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦
    mul_le_mul_of_nonneg_right (h O) (weight_nonneg hp hp1 O)) (sum_weight_pos_of_mem hp hp1).le

/-- **The mean of an increasing function increases in the probabilities.** -/
theorem mean_le_mean (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {F : Finset E → ℝ} (hF : Monotone F) : mean S p F ≤ mean S p' F :=
  FactorClusters.mean_le_mean (f := rankFactor S) hp hp1 h hF

/-! ### Given values outside a set -/

variable (K : Finset E)

/-- The weight for given values outside `K`. -/
theorem weight_eq_outer (O : Finset E) : weight S p O =
    (∏ e ∈ Kᶜ, if e ∈ O then p e else 1 - p e) * weight S (outerValues K p (O \ K)) O :=
  FactorClusters.weight_eq_outer (f := rankFactor S) K O

theorem weight_outer_eq_zero {O η : Finset E} (hη : Disjoint η K) (h : O \ K ≠ η) :
    weight S (outerValues K p η) O = 0 :=
  FactorClusters.weight_outer_eq_zero (f := rankFactor S) K hη h

/-- **The mean is the mean of the conditional means** given the values outside `K`. -/
theorem sum_mul_weight_eq_outer (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    ∑ O, F O * weight S p O =
      ∑ O, mean S (outerValues K p (O \ K)) F * weight S p O :=
  FactorClusters.sum_mul_weight_eq_outer (f := rankFactor S) K hp hp1 F

theorem mean_eq_outer (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean S p F = mean S p fun O ↦ mean S (outerValues K p (O \ K)) F :=
  FactorClusters.mean_eq_outer (f := rankFactor S) K hp hp1 F

/-! ### The comparison -/

/-- The probability that an element is open. -/
def openProb (S : E → Finset V) (p : E → ℝ) (i : E) : ℝ := mean S p fun O ↦ if i ∈ O then 1 else 0

/-- **Functions of the elements of `Q`.** If `0 ≤ H ≤ 1` depends on `O ∩ Q` only, then
`|O ∩ Q| - H(O)` is increasing. -/
theorem sum_shell_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {Q : Finset E} {H : Finset E → ℝ} (hH0 : ∀ O, 0 ≤ H O) (hH1 : ∀ O, H O ≤ 1)
    (hHQ : ∀ O O', O ∩ Q = O' ∩ Q → H O = H O') :
    mean S p' H - mean S p H ≤ ∑ i ∈ Q, (openProb S p' i - openProb S p i) :=
  FactorClusters.sum_shell_le (f := rankFactor S) hp hp1 h hH0 hH1 hHQ

open scoped Classical in
/-- **The comparison through a shell.** See the module docstring. -/
theorem mean_sub_mean_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hK : ∀ e ∈ K, p e = p' e) {F : Finset E → ℝ} {c ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlow : ∀ η, c ≤ mean S (outerValues K p η) F)
    (hupp : ∀ η, mean S (outerValues K p η) F ≤ c + ℓ)
    {Q : Finset E} (hQK : Disjoint Q K) {good : Set (Finset E)}
    (hgood : ∀ η η', η ∩ Q ∈ good → η ∩ Q = η' ∩ Q →
      mean S (outerValues K p η) F = mean S (outerValues K p η') F) :
    mean S p' F - mean S p F ≤ ℓ * (∑ i ∈ Q, (openProb S p' i - openProb S p i) +
      mean S p' fun O ↦ if O ∩ Q ∈ good then 0 else 1) :=
  FactorClusters.mean_sub_mean_le (f := rankFactor S) K hp hp1 h hK hℓ hlow hupp hQK hgood

end LGT.SpinClusters

end
