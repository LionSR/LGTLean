/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioError

/-!
# Local determination of ratios in long chains

Two segments may have different lengths and origins. Matching
coefficients on their common window give identical iterates there
at the center, even if one segment reaches a free boundary first.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace Interaction

variable {n m : ℕ} {A : Interaction n} {B : Interaction m} {i j k : ℕ}
  {x y : ℕ → ℝ}

/-- Compare the weights on a window of radius strictly less than k.
A weight of zero at a missing position cuts the dependence on it. -/
def Agree (A : Interaction n) (B : Interaction m) (i j k : ℕ) : Prop :=
  ∀ u ≤ n, ∀ v ≤ m, u + j = v + i → u < i + k → i < u + k →
    A.a u = B.a v ∧ A.b u = B.b v

/-- At most `2*k - 1` weight pairs enter the `k`th approximation. -/
theorem Agree.iterate_eq (h : Agree A B i j k) (hi : i ≤ n) (hj : j ≤ m) :
    A.iterate k i = B.iterate k j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    obtain ⟨ha, hb⟩ := h i hi j hj (by omega) (by omega) (by omega)
    have hl : A.a i * (A.iterate k (i - 1))⁻¹ = B.a j * (B.iterate k (j - 1))⁻¹ := by
      by_cases hz : B.a j = 0
      · rw [ha, hz, zero_mul, zero_mul]
      have hi' : i ≠ 0 := fun e ↦ hz (ha.symm.trans (e ▸ A.left))
      have hj' : j ≠ 0 := fun e ↦ hz (e ▸ B.left)
      have he : Agree A B (i - 1) (j - 1) k := fun u hu v hv _ _ _ ↦
        h u hu v hv (by omega) (by omega) (by omega)
      rw [ha, ih he (by omega) (by omega)]
    have hr : A.b i * A.iterate k (min (i + 1) n) = B.b j * B.iterate k (min (j + 1) m) := by
      by_cases hz : B.b j = 0
      · rw [hb, hz, zero_mul, zero_mul]
      have hi' : i ≠ n := fun e ↦ hz (hb.symm.trans (e ▸ A.right))
      have hj' : j ≠ m := fun e ↦ hz (e ▸ B.right)
      have he : Agree A B (i + 1) (j + 1) k := fun u hu v hv _ _ _ ↦
        h u hu v hv (by omega) (by omega) (by omega)
      rw [min_eq_left (by omega : i + 1 ≤ n), min_eq_left (by omega : j + 1 ≤ m),
        hb, ih he (by omega) (by omega)]
    rw [iterate, iterate, update, update, fraction, fraction, hl, hr]

/-- Changing everything outside a window has exponentially small effect
on its center, independently of the two chain lengths. -/
theorem Agree.stability (h : Agree A B i j k) (hi : i ≤ n) (hj : j ≤ m)
    (hx : A.Solves x) (hy : B.Solves y) :
    |x i - y j| ≤ (31 / 240) ^ k * (2 / 15) ∧ |(x i)⁻¹ - (y j)⁻¹| ≤ (31 / 240) ^ k * (2 / 15) := by
  obtain ⟨ha, hb⟩ := hx.error k i hi
  obtain ⟨hc, hd⟩ := hy.error k j hj
  rw [h.iterate_eq hi hj] at ha hb
  rw [show (31 / 240 : ℝ) ^ k * (2 / 15) = (31 / 240) ^ k * (1 / 15) + (31 / 240) ^ k * (1 / 15) by
    ring]
  rw [abs_sub_comm] at hc hd
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add ha hc),
    (abs_sub_le _ _ _).trans (add_le_add hb hd)⟩

end Interaction

end ManyBody.FourTerm

end
