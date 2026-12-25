/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Flux
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The electric energy as a linear potential between the charges

On an open chain without boundary field the Gauss law gives the electric field `L_k = Σ_{m ≤ k} Q_m`
on the link after the site `k`. For charges in any algebra, with total charge `T = Σ_n Q_n` and
dipole moment `M = Σ_n n Q_n`,

`Σ_k L_k² = L T² - ½ (T M + M T) - ½ Σ_{n,m} |n - m| Q_n Q_m`,

with `L` the number of links (`LGT.Schwinger.sum_partialSum_sq`). On a state of zero total charge
the first two terms vanish, when the charges commute, and the electric energy
`(g²/2) Σ_k L_k²` is `Σ_{n,m} Q_n V_{n,m} Q_m` with `V_{n,m} = -(g²/4) |n - m|`
(`LGT.Schwinger.electricEnergy_smul`). This covers the abelian case and, for each component of the
colour charge, whose values at all sites commute, the group `SU(2)`.

**Local fix (coupling in the potential):** arXiv:1811.04899, line 102, prints
`V_{n,m} = -½ |n - m|` for the Hamiltonian with the electric term `(g²/2) Σ_n L_n²` (line 66). For
charges that do not all vanish this is right only for `g² = 2`
(`LGT.Schwinger.printed_potential_iff`). See
`docs/paper-gaps/sskbdc18_pos_coulomb_constant.tex`.

## Main results

* `LGT.Schwinger.sum_partialSum_sq`, `LGT.Schwinger.electricEnergy_smul`,
  `LGT.Schwinger.printed_potential_iff`.
* `LGT.Schwinger.sum_gaussFlux_sq_eq_potential` — the case of the integer charges of the Schwinger
  model.
-/

open Finset

noncomputable section

namespace LGT

namespace Schwinger

variable {L : ℕ}

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The electric field on the link `k`, the sum of the charges of the sites up to its source. -/
def partialSum (Q : Fin (L + 1) → A) (k : Fin L) : A :=
  ∑ m ∈ Iic (Fin.castSucc k), Q m

/-- The number of links to the right of two sites. -/
theorem card_links_after (n m : Fin (L + 1)) :
    (#{k : Fin L | n ≤ Fin.castSucc k ∧ m ≤ Fin.castSucc k} : ℝ) =
      L - ((n : ℕ) : ℝ) / 2 - ((m : ℕ) : ℝ) / 2 - |((n : ℕ) : ℝ) - (m : ℕ)| / 2 := by
  have h : #{k : Fin L | n ≤ Fin.castSucc k ∧ m ≤ Fin.castSucc k} =
      #(Ico (max (n : ℕ) (m : ℕ)) L) := by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico,
      Fin.le_def, Fin.val_castSucc, max_le_iff]
    exact ⟨fun ⟨k, hk, hi⟩ ↦ hi ▸ ⟨hk, k.isLt⟩, fun ⟨hk, hi⟩ ↦ ⟨⟨i, hi⟩, hk, rfl⟩⟩
  have h0 : max (n : ℕ) (m : ℕ) ≤ L :=
    max_le (Nat.lt_succ_iff.mp n.isLt) (Nat.lt_succ_iff.mp m.isLt)
  rw [h, Nat.card_Ico, Nat.cast_sub h0, Nat.cast_max]
  rcases le_total ((n : ℕ) : ℝ) (m : ℕ) with h1 | h1
  · rw [max_eq_right h1, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h1, abs_of_nonneg (by linarith)]
    ring

/-- **The electric energy of arbitrary charges on an open chain.** -/
theorem sum_partialSum_sq (Q : Fin (L + 1) → A) :
    ∑ k, partialSum Q k ^ 2 =
      (L : ℝ) • (∑ n, Q n) ^ 2 -
        (2⁻¹ : ℝ) • ((∑ n, Q n) * ∑ n : Fin (L + 1), ((n : ℕ) : ℝ) • Q n +
          (∑ n : Fin (L + 1), ((n : ℕ) : ℝ) • Q n) * ∑ n, Q n) -
          (2⁻¹ : ℝ) • ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
            |((n : ℕ) : ℝ) - (m : ℕ)| • (Q n * Q m) := by
  have h1 : ∀ k, partialSum Q k ^ 2 =
      ∑ n, ∑ m, (if n ≤ Fin.castSucc k ∧ m ≤ Fin.castSucc k then (1 : ℝ) else 0) • (Q n * Q m) := by
    intro k
    have h2 : partialSum Q k = ∑ m, (if m ≤ Fin.castSucc k then (1 : ℝ) else 0) • Q m := by
      simp only [partialSum, ite_smul, one_smul, zero_smul, ← sum_filter]
      congr 1
      ext m
      simp
    rw [_root_.sq, h2, sum_mul_sum]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_smul_comm]
    congr 1
    by_cases h3 : n ≤ Fin.castSucc k <;> by_cases h4 : m ≤ Fin.castSucc k <;> simp [h3, h4]
  simp_rw [h1]
  rw [sum_comm, _root_.sq, sum_mul_sum, sum_mul_sum, sum_mul_sum]
  simp only [smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← sum_smul, sum_boole, card_links_after, mul_smul_comm, smul_mul_assoc]
  module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module A E] [IsScalarTower ℝ A E]

/-- **The electric energy on states of zero total charge** is a linear potential between the
charges, with the strength `g²/4`, for commuting charges. Source: arXiv:1811.04899, lines 98–102,
where `V` is printed without the coupling. -/
theorem electricEnergy_smul (g : ℝ) {Q : Fin (L + 1) → A} (hQ : ∀ n m, Commute (Q n) (Q m))
    {ψ : E} (hψ : (∑ n, Q n) • ψ = 0) :
    ((g ^ 2 / 2) • ∑ k, partialSum Q k ^ 2) • ψ =
      (∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
        (g ^ 2 / 2 * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|)) • (Q n * Q m)) • ψ := by
  have hc : (∑ n, Q n) * ∑ n : Fin (L + 1), ((n : ℕ) : ℝ) • Q n =
      (∑ n : Fin (L + 1), ((n : ℕ) : ℝ) • Q n) * ∑ n, Q n :=
    Commute.sum_left _ _ _ fun n _ ↦ Commute.sum_right _ _ _ fun m _ ↦ (hQ n m).smul_right _
  have h : ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
        (g ^ 2 / 2 * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|)) • (Q n * Q m) =
      (-(g ^ 2 / 4)) • ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
        |((n : ℕ) : ℝ) - (m : ℕ)| • (Q n * Q m) := by
    simp only [smul_sum, smul_smul]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
    congr 1
    ring
  have h1 : ((∑ n, Q n) ^ 2) • ψ = 0 := by
    rw [_root_.sq, mul_smul, hψ, smul_zero]
  have h2 : ((∑ n : Fin (L + 1), ((n : ℕ) : ℝ) • Q n) * ∑ n, Q n) • ψ = 0 := by
    rw [mul_smul, hψ, smul_zero]
  rw [sum_partialSum_sq, hc, h]
  simp only [smul_assoc, sub_smul, add_smul, h1, h2, smul_zero, add_zero, zero_sub]
  generalize (∑ n : Fin (L + 1), ∑ m : Fin (L + 1), |((n : ℕ) : ℝ) - (m : ℕ)| • (Q n * Q m)) • ψ = v
  module

end Algebra

/-- **The electric energy of the Schwinger model with integer charges of total charge zero.** -/
theorem sum_gaussFlux_sq_eq_potential (g : ℝ) {Q : Fin (L + 1) → ℤ} (hQ : ∑ n, Q n = 0) :
    g ^ 2 / 2 * ∑ e, (gaussFlux Q e : ℝ) ^ 2 =
      ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
        (Q n : ℝ) * (g ^ 2 / 2 * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|)) * Q m := by
  have h := electricEnergy_smul (A := ℝ) (E := ℝ) g (Q := fun n ↦ (Q n : ℝ))
    (fun n m ↦ Commute.all _ _) (ψ := 1) (by
      rw [smul_eq_mul, mul_one, ← Int.cast_sum, hQ, Int.cast_zero])
  simp only [smul_eq_mul, mul_one, partialSum] at h
  simp only [gaussFlux, Int.cast_sum]
  rw [h]
  exact sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ by ring

/-- **The printed potential is right only for `g² = 2`**, for all real charges of total charge zero
that do not all vanish. Source: arXiv:1811.04899, line 102. -/
theorem printed_potential_iff (g : ℝ) {Q : Fin (L + 1) → ℝ} (hQ : ∑ n, Q n = 0) (h0 : Q ≠ 0) :
    g ^ 2 / 2 * ∑ k, partialSum Q k ^ 2 =
        ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
          Q n * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|) * Q m ↔
      g ^ 2 = 2 := by
  have h1 := electricEnergy_smul (A := ℝ) (E := ℝ) 1 (Q := Q) (fun n m ↦ Commute.all _ _) (ψ := 1)
    (by rw [smul_eq_mul, mul_one, hQ])
  have h2 : ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
      Q n * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|) * Q m = ∑ k, partialSum Q k ^ 2 := by
    simp only [smul_eq_mul, mul_one, one_pow] at h1
    have h3 : ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
        1 / 2 * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|) * (Q n * Q m) =
        1 / 2 * ∑ n : Fin (L + 1), ∑ m : Fin (L + 1),
          Q n * (-(1 / 2) * |((n : ℕ) : ℝ) - (m : ℕ)|) * Q m := by
      simp only [mul_sum]
      exact sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ by ring
    rw [h3] at h1
    linarith
  have h4 : 0 < ∑ k, partialSum Q k ^ 2 := by
    refine (sum_nonneg fun k _ ↦ sq_nonneg _).lt_of_ne fun h ↦ h0 ?_
    have h5 : ∀ k, partialSum Q k = 0 := fun k ↦
      pow_eq_zero_iff two_ne_zero |>.mp
        ((sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp h.symm k (mem_univ k))
    have h6 : ∀ n : Fin (L + 1), ∑ m ∈ Iic n, Q m = 0 := fun n ↦ by
      induction n using Fin.lastCases with
      | last =>
        rw [← hQ]
        congr 1
        ext m
        simp [Fin.le_last]
      | cast k => exact h5 k
    funext n
    induction n using Fin.cases with
    | zero =>
      have h7 : Iic (0 : Fin (L + 1)) = {0} := by
        ext m
        simp
      simpa [h7] using h6 0
    | succ k =>
      have h7 : Iic (Fin.succ k) = insert (Fin.succ k) (Iic (Fin.castSucc k)) := by
        ext m
        simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      have h8 := h6 (Fin.succ k)
      rw [h7, sum_insert (by simp [Fin.le_def]), h6 (Fin.castSucc k), add_zero] at h8
      exact h8
  rw [h2]
  constructor
  · intro h
    have h5 : (g ^ 2 - 2) * ∑ k, partialSum Q k ^ 2 = 0 := by linarith
    linarith [(mul_eq_zero.mp h5).resolve_right h4.ne']
  · intro h
    rw [h]
    ring

end Schwinger

end LGT

end
