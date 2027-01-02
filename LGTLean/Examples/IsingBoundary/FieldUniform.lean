/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingMixing
import LGTLean.Examples.IsingFieldTrace

/-!
# The partition function of an Ising model in a uniform field

On a finite graph with vertices `V` and bond parameters `0 ≤ t_e < 1` consider the Ising model in a
uniform field `h`, with the weight `∏_e (1 + t_e σ_{src e} σ_{dst e}) ∏_v e^{h σ_v}` and the
partition function `Z(h)`. Suppose that the covariances satisfy `∑_u (⟨σ_v σ_u⟩ − ⟨σ_v⟩ ⟨σ_u⟩) ≤ C`
for all `v` and all real fields. Since the derivative of `⟨σ_v⟩` in the field is this sum and
`⟨σ_v⟩ = 0` at zero field, one has `⟨σ_v⟩ ≤ C h` for `h > 0`, and integrating `(log Z)' = ∑_v ⟨σ_v⟩`
gives `Z(h) ≤ e^{|V| C h²} Z(0)`.

In the code, `φ x` is the one-site weight `e^{x σ}`, `W`, `Z`, `m` and `K` are local notations for
the weight, the partition function, the one-point function and the covariance.

## Main results

* `LGT.Ising.Boundary.partition_le`: the bound on the partition function.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {src dst : E → V} {t : E → ℝ} {C h : ℝ}

local notation "φ" => fun (x : ℝ) (_ : V) (s : ℤˣ) ↦ Real.exp (x * Ising.sgnR s)
local notation "W" => fun x ↦ fieldWeight src dst t ((φ) x)
local notation "Z" => fun x ↦ ∑ σ, (W) x σ
local notation "m" => fun x v ↦ fieldMean src dst t ((φ) x) (fun σ ↦ Ising.sgnR (σ v))
local notation "K" => fun x v u ↦ fieldMean src dst t ((φ) x)
  (fun σ ↦ Ising.sgnR (σ v) * Ising.sgnR (σ u)) - (m) x v * (m) x u

omit [DecidableEq V] in
private theorem deriv_weight (x : ℝ) (σ : V → ℤˣ) :
    HasDerivAt (fun y ↦ (W) y σ) ((∑ v, Ising.sgnR (σ v)) * (W) x σ) x := by
  classical
  have he (y) : (W) y σ = weight src dst t σ * Real.exp (y * ∑ v, Ising.sgnR (σ v)) := by
    simp only [fieldWeight, weight_apply, mul_sum, Real.exp_sum]
    congr 1
    exact prod_congr rfl fun e _ ↦ by rw [bond_apply]; rfl
  simp only [he]
  convert (((hasDerivAt_id' x).mul_const (∑ v, Ising.sgnR (σ v))).exp.const_mul
    (weight src dst t σ)) using 1
  ring

private theorem deriv_partition (x : ℝ) :
    HasDerivAt (Z) (∑ σ, (∑ v, Ising.sgnR (σ v)) * (W) x σ) x :=
  HasDerivAt.fun_sum fun _ _ ↦ deriv_weight _ _

private theorem spin_sum (x : ℝ) :
    ∑ v, (m) x v = (∑ σ, (∑ v, Ising.sgnR (σ v)) * (W) x σ) / (Z) x := by
  simp only [fieldMean, ← sum_div]
  rw [sum_comm]
  simp only [sum_mul]

variable (ht : ∀ e, 0 ≤ t e) (ht₁ : ∀ e, t e < 1)

include ht ht₁

private theorem partition_pos (x : ℝ) : 0 < (Z) x :=
  by
    classical
    exact sum_pos (fun σ _ ↦ fieldWeight_pos ht ht₁ (fun _ _ ↦ Real.exp_pos _) σ) univ_nonempty

private theorem deriv_log (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log ((Z) y)) (∑ v, (m) x v) x := by
  rw [spin_sum]
  exact (deriv_partition x).log (partition_pos (src := src) (dst := dst) ht ht₁ _).ne'

private theorem deriv_spin (x : ℝ) (v : V) :
    HasDerivAt (fun y ↦ (m) y v) (∑ u, (K) x v u) x := by
  have hz : (Z) x ≠ 0 := (partition_pos (src := src) (dst := dst) ht ht₁ _).ne'
  have he : ∑ u, (K) x v u =
      (∑ σ, Ising.sgnR (σ v) * ((∑ u, Ising.sgnR (σ u)) * (W) x σ)) / (Z) x -
      (m) x v * ((∑ σ, (∑ u, Ising.sgnR (σ u)) * (W) x σ) / (Z) x) := by
    rw [sum_sub_distrib, ← mul_sum, spin_sum]
    congr 1
    simp only [fieldMean, ← sum_div]
    rw [sum_comm]
    simp only [sum_mul, mul_sum, mul_assoc]
  rw [he]
  have h₁ : HasDerivAt (fun y ↦ ∑ σ, Ising.sgnR (σ v) * (W) y σ)
      (∑ σ, Ising.sgnR (σ v) * ((∑ u, Ising.sgnR (σ u)) * (W) x σ)) x :=
    HasDerivAt.fun_sum fun σ _ ↦ (deriv_weight x σ).const_mul _
  convert h₁.fun_div (deriv_partition x) hz using 1
  · rfl
  have hk (a b c d : ℝ) (hd : d ≠ 0) : a / d - b / d * (c / d) =
      (a * d - b * c) / d ^ 2 := by
    field_simp
  exact hk _ (∑ σ, Ising.sgnR (σ v) * (W) x σ) _ _ hz

private theorem spin_le (hcov : ∀ x : ℝ, ∀ v, ∑ u, (K) x v u ≤ C) (hh : 0 < h) (v : V) :
    (m) h v ≤ C * h := by
  classical
  obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (m) x v)
    (fun x ↦ ∑ u, (K) x v u) hh
    (fun x _ ↦ (deriv_spin ht ht₁ x v).continuousAt.continuousWithinAt)
    (fun x _ ↦ deriv_spin ht ht₁ x v)
  have hz : (m) 0 v = 0 := by
    simpa only [zero_mul, Real.exp_zero] using
      (fieldMean_one_val (src := src) (dst := dst) (t := t) v)
  rw [hz, sub_zero, sub_zero] at he
  exact (div_le_iff₀ hh).mp (he.ge.trans (hcov x v))

/-- Let `0 ≤ t_e < 1` and suppose that for every real field the sum over `u` of the covariances of
`σ_v` and `σ_u` is at most `C ≥ 0`, for every `v`. Then `Z(h) ≤ exp (|V| C h²) Z(0)` for `h > 0`,
where `Z(h)` is the partition function in the uniform field `h`. -/
theorem partition_le (hcov : ∀ x : ℝ, ∀ v, ∑ u, (K) x v u ≤ C)
    (hc : 0 ≤ C) (hh : 0 < h) :
    (Z) h ≤ Real.exp (Fintype.card V * C * h ^ 2) * (Z) 0 := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun y ↦ Real.log ((Z) y))
    (fun x ↦ ∑ v, (m) x v) hh
    (fun y _ ↦ (deriv_log ht ht₁ y).continuousAt.continuousWithinAt)
    (fun y _ ↦ deriv_log ht ht₁ y)
  rw [sub_zero] at he
  have hu := sum_le_sum (s := univ) fun v _ ↦ spin_le ht ht₁ hcov hx.1 v
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  have hp := (div_le_iff₀ hh).mp (he.ge.trans hu)
  rw [← Real.log_le_log_iff (partition_pos (src := src) (dst := dst) ht ht₁ _)
    (mul_pos (Real.exp_pos _) (partition_pos (src := src) (dst := dst) ht ht₁ _)),
    Real.log_mul (Real.exp_pos _).ne' (partition_pos (src := src) (dst := dst) ht ht₁ _).ne',
    Real.log_exp]
  linarith only [hp, mul_le_mul_of_nonneg_left hx.2.le
    (show 0 ≤ (Fintype.card V : ℝ) * C * h by positivity)]

end LGT.Ising.Boundary
