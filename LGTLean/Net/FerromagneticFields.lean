/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.AssociatedSpins

/-!
# Covariances of spin products in fields of one sign

Let `σ : V → {1, -1}` have the weight `∏_e (1 + t_e σ_{src e} σ_{dst e}) ∏_v φ_v(σ_v)` with
`0 ≤ t_e < 1`, which is an Ising ferromagnet with couplings `t_e = tanh β_e`, and with positive site
weights that favour the spin `1`: `φ_v(-1) ≤ φ_v(1)`. For `A ⊆ V` put `σ_A = ∏_{v ∈ A} σ_v`. Then

`0 ≤ Cov(σ_A, σ_B) ≤ ∑_{x ∈ A, y ∈ B} Cov(σ_x, σ_y)`.

For the lower bound the site weights are written as couplings of single spins, `φ_v(s) ∝ 1 + h_v s`
with `h_v ≥ 0`, so that the second Griffiths inequality applies. The upper bound is the one of
`LGTLean/Net/AssociatedSpins.lean`, which holds for fields of any sign. The covariance is
`LGT.Ising.fieldCovariance`.

## Main results

* `LGT.Ising.fieldCovariance.spin_nonneg`: the lower bound.
* `LGT.Ising.fieldCovariance.spin_bounds`: both bounds.
-/

open Finset
open scoped symmDiff

noncomputable section

namespace LGT.Ising.fieldCovariance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {src dst : E → V} {t : E → ℝ} {φ : V → ℤˣ → ℝ}

private def sets (src dst : E → V) : E ⊕ V → Finset V :=
  Sum.elim (fun e ↦ {src e} ∆ {dst e}) (fun x ↦ {x})

private def bias (φ : V → ℤˣ → ℝ) (x : V) : ℝ :=
  (φ x 1 - φ x (-1)) / (φ x 1 + φ x (-1))

private theorem mean_eq_coupled (src dst : E → V) (t : E → ℝ)
    (hφ : ∀ i x, 0 < φ i x) (f : (V → ℤˣ) → ℝ) :
    fieldMean src dst t φ f =
      coupledMean (sets src dst) (Sum.elim t (bias φ)) f := by
  let c (x : V) := (φ x 1 + φ x (-1)) / 2
  have hc : 0 < ∏ x, c x := prod_pos fun x _ ↦
    div_pos (add_pos (hφ x 1) (hφ x (-1))) (by norm_num)
  have he (σ : V → ℤˣ) (x : V) : φ x (σ x) = (1 + bias φ x * spin {x} σ) * c x := by
    have hz := add_pos (hφ x 1) (hφ x (-1))
    rcases Int.units_eq_one_or (σ x) with h | h <;>
      simp only [spin, prod_singleton, h, bias, c, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one] <;> field_simp <;> ring
  have hw (σ : V → ℤˣ) :
      fieldWeight src dst t φ σ =
        coupledWeight (sets src dst) (Sum.elim t (bias φ)) σ * ∏ x, c x := by
    rw [fieldWeight, coupledWeight, Fintype.prod_sum_type]
    simp only [sets, Sum.elim_inl, Sum.elim_inr, ← spin_mul_spin, he σ, prod_mul_distrib]
    simp only [spin, prod_singleton, sgnR, mul_assoc]
  simp only [fieldMean, coupledMean, hw, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ hc.ne'

/-- If `0 ≤ t_e ≤ 1` and `0 < φ_v(-1) ≤ φ_v(1)`, the covariance of two products of spins is
nonnegative. -/
theorem spin_nonneg (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (hφ : ∀ i x, 0 < φ i x)
    (hp : ∀ i, φ i (-1) ≤ φ i 1) (A B : Finset V) :
    0 ≤ fieldCovariance src dst t φ (spin A) (spin B) := by
  have h₀ : ∀ i, 0 ≤ Sum.elim t (bias φ) i := by
    rintro (e | v)
    · exact ht e
    exact div_nonneg (sub_nonneg.mpr (hp v)) (add_pos (hφ v 1) (hφ v (-1))).le
  have h₁ : ∀ i, Sum.elim t (bias φ) i ≤ 1 := by
    rintro (e | v)
    · exact ht1 e
    apply (div_le_one (add_pos (hφ v 1) (hφ v (-1)))).mpr
    linarith only [hφ v (-1)]
  simp only [fieldCovariance, sub_nonneg, mean_eq_coupled src dst t hφ]
  exact coupledMean_mul_coupledMean_le h₀ h₁ (isPositive_spin A) (isPositive_spin B)

/-- **Corrected (false-source) coefficient** in Duminil-Copin, Goswami and Raoufi,
arXiv:1808.00439v2, Lemma 1.2, (1.6): if `0 ≤ t_e < 1` and `0 < φ_v(-1) ≤ φ_v(1)`, then
`0 ≤ Cov(σ_A, σ_B) ≤ ∑_{x ∈ A, y ∈ B} Cov(σ_x, σ_y)` for all `A, B ⊆ V`. Finite plus boundary
conditions give site weights of this kind. See `docs/paper-gaps/dgr18_singletons.tex`. -/
theorem spin_bounds (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) (hφ : ∀ i x, 0 < φ i x)
    (hp : ∀ i, φ i (-1) ≤ φ i 1) (A B : Finset V) :
    0 ≤ fieldCovariance src dst t φ (spin A) (spin B) ∧
    fieldCovariance src dst t φ (spin A) (spin B) ≤
      ∑ x ∈ A, ∑ y ∈ B, fieldCovariance src dst t φ
        (fun σ ↦ sgnR (σ x)) (fun σ ↦ sgnR (σ y)) :=
  ⟨spin_nonneg ht (fun i ↦ (ht1 i).le) hφ hp A B,
    (le_abs_self _).trans (abs_spin_le_sum ht ht1 hφ A B)⟩

end LGT.Ising.fieldCovariance
