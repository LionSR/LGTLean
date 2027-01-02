/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioError

/-!
# Exponential decay of the influence of distant coefficients

Let `A` and `B` be two sets of coefficients for the equation
`x i = (1 + a i / x (i-1)) / (1 + b i * x (i+1))`, on intervals of lengths `n` and `m`
(`Interaction`). Suppose that around the site `i` of the first and the site `j` of the second the
coefficients agree at all distances less than `k`, as far as both intervals contain the sites
(`Agree A B i j k`). Then positive solutions `x`, `y` satisfy

  `|x i - y j| ≤ (31/240)^k * (2/15)`,

and the same for the reciprocals. Indeed the `k`th iterates at `i` and `j` coincide, since the
update couples only neighbouring sites, and each solution is approximated by its `k`th iterate up
to `(31/240)^k / 15`. The constants do not depend on `n` and `m`.

## Main results

* `ManyBody.FourTerm.Interaction.Agree.iterate_eq`: equality of the iterates.
* `ManyBody.FourTerm.Interaction.Agree.stability`: the bound for the solutions.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace Interaction

variable {n m : ℕ} {A : Interaction n} {B : Interaction m} {i j k : ℕ}
  {x y : ℕ → ℝ}

/-- The coefficients of `A` at `u` and of `B` at `v` agree whenever `u - i = v - j` has absolute
value less than `k` and both sites exist. -/
def Agree (A : Interaction n) (B : Interaction m) (i j k : ℕ) : Prop :=
  ∀ u ≤ n, ∀ v ≤ m, u + j = v + i → u < i + k → i < u + k →
    A.a u = B.a v ∧ A.b u = B.b v

/-- If the coefficients agree at distances less than `k`, the `k`th iterates at the two centres are
equal. -/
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

/-- If the coefficients agree at distances less than `k`, positive solutions of the two equations
differ at the centres by at most `(31/240)^k * (2/15)`, and so do their reciprocals. -/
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
