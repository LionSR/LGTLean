/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.PowerProtection
import LGTLean.Models.Z2Stark.PeriodicWeights

/-!
# The weights `1, -2, 3` protect the gauge symmetry where the alternating sequence fails

The model of Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2: the
`ℤ₂` gauge theory on an open chain with the local error `λ H₁` and the protection
`V Σ_j c_j (W_j - 1)`. For the alternating sequence `c_j = (6 (-1)^j + 5) / 11` of the source some
states in the target sector have a violation of at least a constant at times of the order `V`, for
every `L ≥ 3` and every even number `N` of bosons with `2 ≤ N < L`
(`LGT.Z2Pseudogenerator.exists_le_violation`).

With the periodic weights `1, -2, 3, 1, -2, 3, …` in place of this sequence, and nothing else
changed, the violation of **every** state in the target sector, with any number of bosons, is at
most
```
C (1 / V + |t| / V²)²
```
for all times and all large `V` (`LGT.Z2Pseudogenerator.exists_violation_le_periodicWeight`). The
constant depends on `L`; see `LGTLean/Models/Z2Pseudogenerator/PowerProtection.lean` for weights
with a constant that does not.

## Main results

* `LGT.Z2Pseudogenerator.exists_violation_le_periodicWeight`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-- The error of arXiv:2203.01338v3 has two more terms, a hop that does not flip the link and `τᶻ`.
Without them it is the error of arXiv:2108.02203v2. -/
theorem total_eq (J h α₁ α₂ α₃ α₄ lam : ℝ) : total L J h α₁ α₂ α₃ α₄ lam =
    Z2Stark.total (Z2Stark.openBonds L) ⟨J, h, α₁, α₂, α₃, α₄, lam⟩ -
      (lam : ℂ) • Z2Stark.total (Z2Stark.openBonds L) ⟨0, 0, 0, 0, 0, 0, 1⟩ := by
  rw [← sum_chainTerm, ← Z2Stark.sum_chainTerm, ← Z2Stark.sum_chainTerm, smul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [chainTerm, Z2Stark.chainTerm, Z2Stark.chainTerm]
  split_ifs
  · simp only [errorHop, conjTranspose_add, Complex.ofReal_zero, zero_smul, zero_add, sub_zero,
      Complex.ofReal_one, one_smul, add_mul, one_mul, smul_add]
    module
  · simp

/-- The model is a bond model. -/
def isBondModel_total (hL : 3 ≤ L) (J h α₁ α₂ α₃ α₄ lam : ℝ) :
    Z2Stark.IsBondModel (Z2Stark.openBonds L) (total L J h α₁ α₂ α₃ α₄ lam) pseudoVal where
  near {x y} hxy h' := by
    have m1 := Z2Stark.isBondModel_total hL (Z2Stark.openBonds L) ⟨J, h, α₁, α₂, α₃, α₄, lam⟩
    have m2 := Z2Stark.isBondModel_total hL (Z2Stark.openBonds L) ⟨0, 0, 0, 0, 0, 0, 1⟩
    rw [total_eq, Matrix.sub_apply, Matrix.smul_apply] at h'
    by_cases h1 : Z2Stark.total (Z2Stark.openBonds L) ⟨J, h, α₁, α₂, α₃, α₄, lam⟩ x y = 0
    · refine m2.near hxy fun h2 ↦ h' ?_
      rw [h1, h2, smul_zero, sub_zero]
    · exact m1.near hxy h1
  congr {_} hl {x y x' y'} hxy hxy' h1 h2 hx hy := by
    rw [total_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      (Z2Stark.isBondModel_total hL _ _).congr hl hxy hxy' h1 h2 hx hy,
      (Z2Stark.isBondModel_total hL _ ⟨0, 0, 0, 0, 0, 0, 1⟩).congr hl hxy hxy' h1 h2 hx hy]
  prev := prevLink
  prev_add_one l hl x := prevLink_add_one (mem_filter.mp hl).2 x
  prev_congr h := by
    rw [prevLink, prevLink]
    split_ifs
    · rfl
    · exact h
  val_eq := pseudoVal_eq

/-- **The weights `1, -2, 3` protect every state of the target sector.** For `L ≥ 3` and all
parameters there are `C` and `V₀` such that for the open chain with the error of the source and the
protection `V Σ_j c_j (W_j - 1)`, `c = (1, -2, 3, 1, -2, 3, …)`, for all `V ≥ V₀`, every normalized
state `ψ` with `G_j = 1` for all `j` and every time `t` the violation is at most
`C (1 / V + |t| / V²)²`. With the sequence `(6 (-1)^j + 5) / 11` this is false, by
`exists_le_violation`. -/
theorem exists_violation_le_periodicWeight (hL : 3 ≤ L) (J h α₁ α₂ α₃ α₄ lam : ℝ) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ ψ : Config L → ℂ, ‖toLp 2 ψ‖ = 1 →
      (∀ b, ψ b ≠ 0 → ∀ j, gaussVal j b = 1) → ∀ t : ℝ,
      violation (faultyWith Z2Stark.periodicWeight J h α₁ α₂ α₃ α₄ lam V) ψ t ≤
        C * (1 / V + |t| / V ^ 2) ^ 2 := by
  have h1 : ∀ j : Fin L, ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (faultyWith Z2Stark.periodicWeight J h α₁ α₂ α₃ α₄ lam V) t (targetProj j) -
        targetProj j‖ ≤ C * (1 / V + |t| / V ^ 2) := fun j ↦
    Z2Stark.exists_norm_flow_sub_le_of_isNonresonant (isBondModel_total hL J h α₁ α₂ α₃ α₄ lam)
      (isHermitian_total L J h α₁ α₂ α₃ α₄ lam) hL
      (Z2Stark.isNonresonant_periodicWeight hL (Or.inr rfl)) fun u ↦ if u j = 1 then 1 else 0
  choose C V₀ hC hV₀ h2 using h1
  refine ⟨2 * (∑ j, C j) ^ 2, 1 + ∑ j, V₀ j, by positivity,
    le_add_of_nonneg_right (sum_nonneg fun j _ ↦ zero_le_one.trans (hV₀ j)),
    fun V hV ψ hψ hG t ↦ ?_⟩
  have hH : (faultyWith (L := L) Z2Stark.periodicWeight J h α₁ α₂ α₃ α₄ lam V).IsHermitian := by
    refine (isHermitian_total L J h α₁ α₂ α₃ α₄ lam).add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]
  rw [mul_assoc, ← mul_pow]
  refine violation_le hH hψ hG fun j ↦ ?_
  have h3 : V₀ j ≤ V := by
    have := single_le_sum (f := V₀) (fun j _ ↦ zero_le_one.trans (hV₀ j)) (mem_univ j)
    linarith
  have hV0 : 0 < V := one_pos.trans_le ((hV₀ j).trans h3)
  exact (h2 j V h3 t).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := C) (fun j _ ↦ hC j) (mem_univ j)) (by positivity))

end Z2Pseudogenerator

end LGT

end
