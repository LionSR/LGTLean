/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.AssociatedSpins

/-!
# The coefficient for singleton supports

Two spins joined by one positive bond have positive covariance in every
finite external field. The constant one in the covariance bound is optimal
even with positive boundary conditions.
-/

open Finset
noncomputable section

namespace LGT.Ising.fieldCovariance

private def sign (b : Bool) : ℤˣ := if b then 1 else -1

private def states : (Bool × Bool) ≃ (Bool → ℤˣ) where
  toFun p i := if i then sign p.1 else sign p.2
  invFun σ := (decide (σ true = 1), decide (σ false = 1))
  left_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl
  right_inv := by
    intro σ
    funext i
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    cases i
    · rcases Int.units_eq_one_or (σ false) with h | h <;> simp [h, sign, hn]
    rcases Int.units_eq_one_or (σ true) with h | h <;> simp [h, sign, hn]

private theorem sum_states (f : (Bool → ℤˣ) → ℝ) :
    ∑ σ, f σ = f (states (true, true)) + f (states (true, false)) +
      (f (states (false, true)) + f (states (false, false))) := by
  rw [← Equiv.sum_comp states f, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]

variable {t : ℝ} {φ : Bool → ℤˣ → ℝ}

local notation "Z" => ∑ σ, fieldWeight (fun _ : Unit ↦ true) (fun _ ↦ false) (fun _ ↦ t) φ σ

/-- The covariance on one edge in the variables `t = tanh β` and the
two positive site weights. -/
theorem one_bond (ht : 0 ≤ t) (ht1 : t < 1)
    (hφ : ∀ i x, 0 < φ i x) :
    fieldCovariance (fun _ : Unit ↦ true) (fun _ ↦ false) (fun _ ↦ t) φ
      (fun σ ↦ sgnR (σ true)) (fun σ ↦ sgnR (σ false)) =
        16 * t * φ true 1 * φ true (-1) * φ false 1 * φ false (-1) / Z ^ 2 := by
  have hz : 0 < Z := sum_pos (fun σ _ ↦ fieldWeight_pos (fun _ ↦ ht)
    (fun _ ↦ ht1) hφ σ) univ_nonempty
  unfold fieldCovariance fieldMean
  field_simp
  simp only [sum_states, fieldWeight, Fintype.prod_bool, Fintype.prod_unique,
    Pi.mul_apply, states, Equiv.coe_fn_mk, sign, Bool.false_eq_true, ite_false, ite_true,
    val_one, val_neg]
  ring

/-- **Corrected (false-source) coefficient** for the singleton instance of
Duminil-Copin, Goswami and Raoufi, arXiv:1808.00439v2, Lemma 1.2, (1.6).
The printed right side is a quarter of the covariance in this instance.
The failure persists in arbitrary finite fields, including those induced
by fixed plus neighbours. See `docs/paper-gaps/dgr18_singletons.tex`. -/
theorem singleton_violation (ht : 0 < t) (ht1 : t < 1) (hφ : ∀ i x, 0 < φ i x) :
    let c := fieldCovariance (fun _ : Unit ↦ true) (fun _ ↦ false) (fun _ ↦ t) φ
      (fun σ ↦ sgnR (σ true)) (fun σ ↦ sgnR (σ false))
    c / 4 < c := by
  dsimp only
  rw [one_bond ht.le ht1 hφ]
  have hz : 0 < Z := sum_pos (fun σ _ ↦ fieldWeight_pos (fun _ ↦ ht.le)
    (fun _ ↦ ht1) hφ σ) univ_nonempty
  have hp := div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (by norm_num : (0 : ℝ) < 16) ht) (hφ true 1)) (hφ true (-1))) (hφ false 1))
    (hφ false (-1))) (pow_pos hz 2)
  linarith only [hp]

end LGT.Ising.fieldCovariance
