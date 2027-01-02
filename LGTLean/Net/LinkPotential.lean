/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VariableRates

/-!
# A sum of means over single links plus a potential

Let `E` be a finite set of links with values in a finite set `G`, and `U` a real function on `G^E`.
For `a > 0` consider the operator

`K = a ∑_e P_e + U`

on the real functions on `G^E`, where `P_e f` is the mean of `f` over the values of the link `e`.
This is the case of equal rates `z e = a` of the operators of `LGTLean/Net/VariableRates.lean`. By
the theorem of Perron and Frobenius it has a positive eigenfunction, unique up to a factor, whose
eigenvalue `l` is the largest one (`LGT.LinkPotential.IsTop a U l φ`).

## Main results

* `LGT.LinkPotential.exists_isTop`: the existence of a positive eigenfunction.
* `LGT.LinkPotential.IsTop.ge_of_le_op`, `LGT.LinkPotential.IsTop.le_of_op_le`: a pointwise
  inequality `μ Φ ≤ K Φ` or `K Φ ≤ μ Φ` for one function `Φ` bounds `l` from below or above.
* `LGT.LinkPotential.IsTop.unique`, `LGT.LinkPotential.IsTop.eq_mul`: uniqueness of `l`, and its
  simplicity.
* `LGT.LinkPotential.IsTop.tile`: the comparison of `l` with the eigenvalues of copies of a smaller
  system on disjoint blocks of links.
-/

open Finset Function

noncomputable section

namespace LGT.LinkPotential

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

export VariableRates (swapLink mean)

/-- The operator `K f = a ∑_e P_e f + U f`, where `P_e f` is the mean of `f` over the values of the
link `e`. -/
abbrev op (a : ℝ) (U : (E → G) → ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  VariableRates.op (fun _ ↦ a) U f h

/-- `(K f) h = a ∑_e (P_e f) h + U h · f h`. -/
theorem op_eq (a : ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    op a U f h = a * ∑ e, mean e f h + U h * f h := by
  rw [op, VariableRates.op, mul_sum]

/-- `φ` is a positive function with `K φ = l φ`. -/
abbrev IsTop (a : ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) : Prop :=
  VariableRates.IsTop (fun _ ↦ a) U l φ

/-- **The operator `K` is symmetric**: `∑_h f h (K f') h = ∑_h f' h (K f) h`. -/
theorem sum_mul_op (a : ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op a U f' h = ∑ h, f' h * op a U f h :=
  VariableRates.sum_mul_op (fun _ ↦ a) U f f'

/-- **The operator `K` has a positive eigenfunction**, for `a > 0`. -/
theorem exists_isTop [Nonempty G] {a : ℝ} (ha : 0 < a) (U : (E → G) → ℝ) :
    ∃ l φ, IsTop a U l φ :=
  VariableRates.exists_isTop (fun _ ↦ ha) U

/-- A nonnegative eigenfunction that vanishes at one configuration is zero: the zero spreads to all
configurations by changes of single links. -/
theorem eq_zero_of_nonneg [Nonempty G] {a l : ℝ} {U f : (E → G) → ℝ}
    (ha : 0 < a) (hf : ∀ h, op a U f h = l * f h) (h0 : ∀ h, 0 ≤ f h) {h₀ : E → G} (hz : f h₀ = 0) :
    f = 0 :=
  VariableRates.eq_zero_of_nonneg (fun _ ↦ ha) hf h0 hz

namespace IsTop

variable {a l μ : ℝ} {U φ Φ : (E → G) → ℝ}

/-- `∑_h φ h (K Φ) h = l ∑_h φ h Φ h` for the positive eigenfunction `φ` and every function `Φ`. -/
theorem sum_mul_eq (hφ : IsTop a U l φ) (Φ : (E → G) → ℝ) :
    ∑ h, φ h * op a U Φ h = l * ∑ h, φ h * Φ h :=
  VariableRates.IsTop.sum_mul_eq hφ Φ

/-- If `μ Φ ≤ K Φ` pointwise for a nonzero function `Φ ≥ 0`, then `μ ≤ l`. -/
theorem ge_of_le_op (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 ≤ Φ h) (hΦ0 : ∃ h, Φ h ≠ 0)
    (h : ∀ h, μ * Φ h ≤ op a U Φ h) : μ ≤ l :=
  VariableRates.IsTop.ge_of_le_op hφ hΦ hΦ0 h

/-- If `K Φ ≤ μ Φ` pointwise for a positive function `Φ`, then `l ≤ μ`. -/
theorem le_of_op_le [Nonempty G] (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 < Φ h)
    (h : ∀ h, op a U Φ h ≤ μ * Φ h) : l ≤ μ :=
  VariableRates.IsTop.le_of_op_le hφ hΦ h

/-- Two positive eigenfunctions have the same eigenvalue. -/
theorem unique [Nonempty G] {l' : ℝ} {φ' : (E → G) → ℝ} (hφ : IsTop a U l φ)
    (hφ' : IsTop a U l' φ') : l = l' :=
  VariableRates.IsTop.unique hφ hφ'

/-- **The eigenvalue `l` of a positive eigenfunction `φ` is simple** if `a > 0`: every eigenfunction
with this eigenvalue is a multiple of `φ`. -/
theorem eq_mul [Nonempty G] (hφ : IsTop a U l φ) (ha : 0 < a) {f : (E → G) → ℝ}
    (hf : ∀ h, op a U f h = l * f h) : ∃ c : ℝ, ∀ h, f h = c * φ h :=
  VariableRates.IsTop.eq_mul hφ (fun _ ↦ ha) hf

/-- **Disjoint blocks of links.** Let the map `j` embed `|T|` disjoint copies of `E'` into `E`, and
let `V` be the sum of the potential `U'` over the copies. If `V ≤ U ≤ V + C`, then `l₀ ≤ l ≤ l₀ + C`
with `l₀ = |T| l' + a (|E| - |T| |E'|)`, where `l'` is the eigenvalue for `U'` on `E'`. -/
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
