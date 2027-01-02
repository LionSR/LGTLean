/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroRows
import LGTLean.Models.SU3Vertex.BorderFactors

/-!
# Reconstructing single annihilation by column differences

Consecutive differences of the four-term columns give the
passive five-diagonal matrix. The final column agrees with
the image of the final ket. Together these equations fix
every column without any additional oscillator calculation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

variable {R : Type*} [CommRing R]

private theorem difference (w : ℕ → Row R) (i j : ℕ) :
    entry w i j - entry w i (j + 1) =
      fiveBand ((w i).b + (w i).c) ((w i).c - (w i).d) (w i).d
        ((w i).b - (w i).a) (w i).a i j := by
  simp only [entry, fiveBand, show j = i + 1 ↔ i + 1 = j by omega,
    show j = i + 2 ↔ i + 2 = j by omega, show j + 1 = i + 1 ↔ i = j by omega,
    show j + 1 = i + 2 ↔ i + 1 = j by omega, show j = i ↔ i = j by omega]
  split_ifs <;> first | omega | ring

theorem slots_center (x y : Fin 3 → ℕ) :
    innerSlot t y x + innerSlot t x y = (center true x y t : R) := by
  simp only [innerSlot, edgeNear, center, ite_true, passiveCenter, counts_add_one,
    rates_symm true y x]
  ring

theorem slots_first (x y : Fin 3 → ℕ) :
    innerSlot t x (y + 1) - outerSlot x = (firstEntry true (x + 1) y t : R) := by
  simp only [innerSlot, edgeNear, firstEntry, adjacent, ite_true, passiveNear, counts_add_one,
    outerSlot,
    rates, factors_left, factors_right]
  ring

theorem slots_second (x : Fin 3 → ℕ) :
    outerSlot x = (secondSize (x + 1 + 1) : R) := by
  have he : x + 1 + 1 - 1 = x + 1 := by ext; simp
  rw [outerSlot, secondSize, he, mul_comm]

theorem zeroRow_difference (i j : Fin (n + 1)) :
    entry (Q.zeroRow n t) i j - entry (Q.zeroRow n t) i (j.val + 1) =
      (Q.mat true n t i j : R) := by
  rw [difference]
  let w := Q.zeroRow n t (R := R)
  have h₀ (h : i.val = j.val) :
      (w i).b + (w i).c = (center true (rise Q.x j.val) (rise Q.y (n - j.val)) t : R) := by
    simp only [w, zeroRow, h, slots_center]
  have h₁ (h : i.val + 1 = j.val) :
      (w i).c - (w i).d = (firstEntry true (rise Q.x j.val) (rise Q.y (n - j.val)) t : R) := by
    simp only [w, zeroRow, ite_eq_right (show i.val ≠ n by omega)]
    rw [show n - i.val = n - j.val + 1 by omega, rise_succ Q.y, slots_first, ← h, rise_succ Q.x]
  have h₂ (h : i.val + 2 = j.val) : (w i).d = (secondSize (rise Q.x j.val) : R) := by
    simp only [w, zeroRow, ite_eq_right (show i.val ≠ n by omega), ← h, slots_second]
    rw [show i.val + 2 = i.val + 1 + 1 by rfl, rise_succ, rise_succ]
  have h₃ (h : j.val + 1 = i.val) :
      (w i).b - (w i).a = (firstEntry true (rise Q.y (n - j.val)) (rise Q.x j.val) t : R) := by
    simp only [w, zeroRow, ite_eq_right (show i.val ≠ 0 by omega)]
    rw [show n - j.val = n - i.val + 1 by omega, rise_succ Q.y, ← h, rise_succ Q.x, slots_first]
  have h₄ (h : j.val + 2 = i.val) : (w i).a = (secondSize (rise Q.y (n - j.val)) : R) := by
    simp only [w, zeroRow, ite_eq_right (show i.val ≠ 0 by omega), slots_second]
    rw [show n - j.val = n - i.val + 1 + 1 by omega, rise_succ, rise_succ]
  have same {p : Prop} [Decidable p] {x y : R} (he : p → x = y) :
      (if p then x else 0) = if p then y else 0 := by split <;> [exact he ‹_›; rfl]
  rw [mat, Matrix.of_apply, fiveBand, fiveBand, same h₀, same h₁, same h₂, same h₃, same h₄]

theorem zeroRow_end (i : Fin (n + 1)) :
    entry (Q.zeroRow n t) i (n + 1) = (Q.edgeColumn n t i : R) := by
  simp only [entry, edgeColumn, terminal, ite_eq_right (show n + 1 + 1 ≠ i.val by omega),
    ite_eq_right (show n + 1 ≠ i.val by omega), zero_add, zero_sub,
    show n + 1 = i.val + 1 ↔ i.val = n by omega, show n + 1 = i.val + 2 ↔ i.val + 1 = n by omega]
  by_cases h : i.val = n
  · simp [zeroRow, h, innerSlot]
  by_cases h' : i.val + 1 = n
  · simp only [zeroRow, h, ite_false, h', ite_true, zero_add, outerSlot]
    rw [show rise Q.x n = rise Q.x i.val + 1 by simpa [h'] using rise_succ Q.x i.val, mul_comm]
  simp [h, h']

end LGT.SU3Vertex.LoopChart.LoopChain

end
