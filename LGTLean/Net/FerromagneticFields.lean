/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.AssociatedSpins

/-!
# Spin products in a field of one sign

Express a nonnegative site field as a ferromagnetic coupling to a
singleton. The Griffiths inequality then supplies the opposite bound
to the one obtained from positive association.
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

/-- **Corrected (false-source) coefficient** in Duminil-Copin, Goswami and
Raoufi, arXiv:1808.00439v2, Lemma 1.2, (1.6). Finite plus boundary
conditions act by positive fields favouring the positive spin, so
`φ i (-1) ≤ φ i 1`. We allow all such fields, all finite ferromagnetic
couplings and arbitrary supports. See `docs/paper-gaps/dgr18_singletons.tex`. -/
theorem spin_bounds (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) (hφ : ∀ i x, 0 < φ i x)
    (hp : ∀ i, φ i (-1) ≤ φ i 1) (A B : Finset V) :
    0 ≤ fieldCovariance src dst t φ (spin A) (spin B) ∧
    fieldCovariance src dst t φ (spin A) (spin B) ≤
      ∑ x ∈ A, ∑ y ∈ B, fieldCovariance src dst t φ
        (fun σ ↦ sgnR (σ x)) (fun σ ↦ sgnR (σ y)) :=
  ⟨spin_nonneg ht (fun i ↦ (ht1 i).le) hφ hp A B,
    (le_abs_self _).trans (abs_spin_le_sum ht ht1 hφ A B)⟩

end LGT.Ising.fieldCovariance
