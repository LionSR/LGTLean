/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VariableRates

/-!
# Means over single links and a potential

Constant-rate specialization `z = fun _ ↦ a` of `LGTLean/Net/VariableRates.lean`:
`K = a Σ_e P_e + U`, `a > 0`, where `P_e` is the mean over the values of link `e` and `U` is a
potential. Every definition unfolds directly to `LGT.VariableRates` and every theorem is derived
from it without duplicating proofs.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

noncomputable section

namespace LGT.LinkPotential

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

export VariableRates (swapLink mean)

theorem sum_update {M : Type*} [AddCommMonoid M] (e : E) (F : (E → G) → (E → G) → M) :
    ∑ g, ∑ h : G, F g (update g e h) = ∑ g, ∑ h : G, F (update g e h) g :=
  VariableRates.sum_update e F

/-- The operator `a Σ_e P_e + U`, specialized from `LGT.VariableRates.op`. -/
abbrev op (a : ℝ) (U : (E → G) → ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  VariableRates.op (fun _ ↦ a) U f h

/-- Factored form `a * ∑ e, mean e f h + U h * f h` of the constant-rate operator. -/
theorem op_eq (a : ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    op a U f h = a * ∑ e, mean e f h + U h * f h := by
  rw [op, VariableRates.op, mul_sum]

/-- `φ` is a positive eigenvector with the eigenvalue `l`. -/
abbrev IsTop (a : ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) : Prop :=
  VariableRates.IsTop (fun _ ↦ a) U l φ

theorem sum_mul_mean (e : E) (f f' : (E → G) → ℝ) :
    ∑ h, f h * mean e f' h = ∑ h, f' h * mean e f h :=
  VariableRates.sum_mul_mean e f f'

/-- **The operator is symmetric.** -/
theorem sum_mul_op (a : ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op a U f' h = ∑ h, f' h * op a U f h :=
  VariableRates.sum_mul_op (fun _ ↦ a) U f f'

/-- **A positive eigenvector.** -/
theorem exists_isTop [Nonempty G] {a : ℝ} (ha : 0 < a) (U : (E → G) → ℝ) :
    ∃ l φ, IsTop a U l φ :=
  VariableRates.exists_isTop (fun _ ↦ ha) U

/-- A nonnegative eigenvector with a zero vanishes: the zero spreads along single links. -/
theorem eq_zero_of_nonneg [Nonempty G] {a l : ℝ} {U f : (E → G) → ℝ}
    (ha : 0 < a) (hf : ∀ h, op a U f h = l * f h) (h0 : ∀ h, 0 ≤ f h) {h₀ : E → G} (hz : f h₀ = 0) :
    f = 0 :=
  VariableRates.eq_zero_of_nonneg (fun _ ↦ ha) hf h0 hz

namespace IsTop

variable {a l μ : ℝ} {U φ Φ : (E → G) → ℝ}

theorem sum_mul_eq (hφ : IsTop a U l φ) (Φ : (E → G) → ℝ) :
    ∑ h, φ h * op a U Φ h = l * ∑ h, φ h * Φ h :=
  VariableRates.IsTop.sum_mul_eq hφ Φ

/-- A bound of the eigenvalue from below. -/
theorem ge_of_le_op (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 ≤ Φ h) (hΦ0 : ∃ h, Φ h ≠ 0)
    (h : ∀ h, μ * Φ h ≤ op a U Φ h) : μ ≤ l :=
  VariableRates.IsTop.ge_of_le_op hφ hΦ hΦ0 h

/-- A bound of the eigenvalue from above. -/
theorem le_of_op_le [Nonempty G] (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 < Φ h)
    (h : ∀ h, op a U Φ h ≤ μ * Φ h) : l ≤ μ :=
  VariableRates.IsTop.le_of_op_le hφ hΦ h

/-- The eigenvalue is unique. -/
theorem unique [Nonempty G] {l' : ℝ} {φ' : (E → G) → ℝ} (hφ : IsTop a U l φ)
    (hφ' : IsTop a U l' φ') : l = l' :=
  VariableRates.IsTop.unique hφ hφ'

/-- **The eigenvalue with a positive eigenvector is simple.** -/
theorem eq_mul [Nonempty G] (hφ : IsTop a U l φ) (ha : 0 < a) {f : (E → G) → ℝ}
    (hf : ∀ h, op a U f h = l * f h) : ∃ c : ℝ, ∀ h, f h = c * φ h :=
  VariableRates.IsTop.eq_mul hφ (fun _ ↦ ha) hf

/-- **Disjoint blocks of links.** -/
theorem tile [Nonempty G] {T E' : Type*} [Fintype T] [Fintype E'] [DecidableEq E']
    (hφ : IsTop a U l φ) {U' φ' : (E' → G) → ℝ} {l' C : ℝ} (hφ' : IsTop a U' l' φ')
    {j : T × E' → E} (hj : Injective j)
    (h1 : ∀ h, ∑ t, U' (fun e ↦ h (j (t, e))) ≤ U h)
    (h2 : ∀ h, U h ≤ ∑ t, U' (fun e ↦ h (j (t, e))) + C) :
    Fintype.card T * l' + a * (Fintype.card E - Fintype.card T * Fintype.card E') ≤ l ∧
      l ≤ Fintype.card T * l' + a * (Fintype.card E - Fintype.card T * Fintype.card E') + C := by
  have ht := VariableRates.IsTop.tile hφ hφ' hj (fun _ _ ↦ rfl) h1 h2
  have hsum : (∑ _e : E, a) - (Fintype.card T : ℝ) * (∑ _e : E', a) =
      a * ((Fintype.card E : ℝ) - Fintype.card T * Fintype.card E') := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  simpa only [hsum] using ht

end IsTop

end LGT.LinkPotential

end
