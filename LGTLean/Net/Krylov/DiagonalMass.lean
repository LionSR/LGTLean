/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.ResidualBand

/-!
# Separation of a three-term diagonal controls Gram mass

Self-adjointness gives a discrete commutator identity. Sum it
along one row after multiplying by positive weights. The bound
uses the two shift estimates and costs no factor of the dimension.

Move these norm estimates to QICLean once the vertex application
has settled.
-/

open Finset

noncomputable section

namespace ManyBody.ThreeTerm

/-- The entrywise self-adjointness identity and the common
weighted row sum. -/
structure GramIdentity (N : ℕ) (a b x d : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  nn : ∀ i, i ≤ N → ∀ j, j ≤ N → 0 ≤ G i j
  row : ∀ i, i ≤ N → ∑ j ∈ range (N + 1), x j * G i j = C
  pair : ∀ i, i ≤ N → ∀ j, j ≤ N →
    (d i - d j) * G i j =
      a j * G i (j - 1) - b j * G i (j + 1) - a i * G (i - 1) j + b i * G (i + 1) j

namespace GramIdentity

variable {N i j : ℕ} {a b x d : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {C R Δ : ℝ}
  (g : GramIdentity N a b x d G C) (h : ResidualBand N a b x R)
  (hd : ∀ i, i < N → Δ ≤ d i - d (i + 1)) (hp : 0 ≤ Δ)

include hd hp in
private theorem gap (hij : i < j) (hj : j ≤ N) :
    Δ ≤ d i - d j := by
  induction j, hij using Nat.le_induction with
  | base => exact hd i hj
  | succ j _ ih => linarith only [ih (by omega), hd j hj, hp]

include g h

theorem common_nonneg : 0 ≤ C := by
  rw [← g.row 0 (by omega)]
  exact sum_nonneg fun j hj ↦ mul_nonneg (h.pos _ (by simp at hj; omega)).le
    (g.nn _ (by omega) _ (by simp at hj; omega))

private theorem transverse (hi : i ≤ N) :
    ∑ j ∈ range (N + 1), x j * (a i * G (i - 1) j + b i * G (i + 1) j) ≤ 2 * R * C := by
  simp only [mul_add, sum_add_distrib, mul_left_comm (x _), ← mul_sum]
  rw [g.row _ (by omega), two_mul, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (h.down _ hi).2 (g.common_nonneg h)) ?_
  rcases hi.eq_or_lt with rfl | ht
  · rw [h.right, zero_mul]
    exact mul_nonneg h.nn (g.common_nonneg h)
  rw [g.row _ ht]
  exact mul_le_mul_of_nonneg_right (h.up _ ht.le).2 (g.common_nonneg h)

include hd hp

private theorem single (hi : i ≤ N) (hj : j ≤ N) :
    Δ * G i j ≤ (if i = j then Δ * G i i else 0) +
      (a j * G i (j - 1) + b j * G i (j + 1)) +
      (a i * G (i - 1) j + b i * G (i + 1) j) := by
  have h₁ := h.left_nn hj (G i) (g.nn _ hi)
  have h₂ := h.right_nn hj (G i) (g.nn _ hi)
  have h₃ := h.left_nn hi (fun k ↦ G k j) (fun k hk ↦ g.nn k hk j hj)
  have h₄ := h.right_nn hi (fun k ↦ G k j) (fun k hk ↦ g.nn k hk j hj)
  have he := g.pair _ hi _ hj
  have hg := g.nn _ hi _ hj
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · rw [ite_eq_right hlt.ne]
    linarith only [mul_le_mul_of_nonneg_right (gap hd hp hlt hj) hg, he, h₂, h₃]
  · rw [ite_eq_left rfl]
    linarith only [h₁, h₂, h₃, h₄]
  · rw [ite_eq_right hlt.ne']
    linarith only [mul_le_mul_of_nonneg_right (gap hd hp hlt hi) hg, he, h₁, h₄]

/-- The entire mass off the diagonal costs at most 4R/Δ. -/
theorem diagonal (hi : i ≤ N) :
    Δ * C ≤ Δ * (x i * G i i) + 4 * R * C := by
  have hu := sum_le_sum (s := range (N + 1)) fun j hj ↦ mul_le_mul_of_nonneg_left
    (g.single h hd hp hi (Nat.le_of_lt_succ (mem_range.mp hj)))
    (h.pos _ (Nat.le_of_lt_succ (mem_range.mp hj))).le
  have hv := h.shift_sum (G i) (g.nn _ hi)
  rw [g.row _ hi] at hv
  have h₁ := g.transverse h hi
  simp only [mul_add, sum_add_distrib] at hu hv h₁
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_of_le hi, ite_true,
    mul_left_comm (x _) Δ, ← mul_sum, g.row _ hi] at hu
  linarith only [hu, hv, h₁]

end GramIdentity

end ManyBody.ThreeTerm

end
