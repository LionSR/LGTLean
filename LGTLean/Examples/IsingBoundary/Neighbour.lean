/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.MomentAction

/-!
# An elementary lower bound for each nearest-neighbour moment

Subtract hₚ times the eigenvector equation at 0 from that at the pair
p on a given edge. Every difference on the interaction side is
nonnegative by Griffiths' inequality. The edge itself contributes
aₑ(1−hₚ²), while the field acts only at the two endpoints.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
  {src dst : E → J} {a : E → ℝ} {b : J → ℝ}
  {h : (J → ZMod 2) → ℝ} {r : ℝ}

local notation "𝕁" => J → ZMod 2

private theorem field_bound (hb : ∀ z, 0 ≤ b z) (x y : J) :
    (∑ z, b z) - (∑ z, b z * (if pairCharge x y z = 0 then 1 else -1)) ≤
      2 * (b x + b y) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ z, ((if z = x then 2 * b z else 0) + (if z = y then 2 * b z else 0)) := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hx : z = x
      · split_ifs <;> linarith only [hb z]
      by_cases hy : z = y
      · split_ifs <;> linarith only [hb z]
      simp [hx, hy, pair_other hx hy]
    _ = _ := by simp [sum_add_distrib, mul_add]

/-- The estimate does not depend on the degree of either vertex, the
number of sites or even whether there are parallel edges. -/
theorem IsMoment.neighbour (hh : IsMoment h) (ha : ∀ i, 0 ≤ a i) (hb : ∀ x, 0 ≤ b x)
    (he : momentAction src dst a b h = r • h) (e : E) :
    a e ≤ (a e + 2 * (b (src e) + b (dst e))) * h (pairCharge (src e) (dst e)) := by
  let p := fun i ↦ pairCharge (src i) (dst i)
  let d := p e
  let w := ∑ x, b x * (if d x = 0 then 1 else -1)
  have he₀ := congrFun he 0
  simp only [momentAction_apply, Pi.smul_apply, smul_eq_mul, hh.zero, zero_add, Pi.zero_apply,
    ite_true, mul_one] at he₀
  have he' := congrFun he d
  rw [momentAction_apply, Pi.smul_apply, smul_eq_mul] at he'
  have hid : (∑ i, a i * (h (d + p i) - h d * h (p i))) =
      ((∑ x, b x) - w) * h d := by
    have hex (i : E) : a i * (h (d + p i) - h d * h (p i)) =
        a i * h (d + p i) - h d * (a i * h (p i)) := by ring
    simp only [hex, sum_sub_distrib, ← mul_sum]
    change (∑ i, a i * h (p i)) + (∑ x, b x) = r at he₀
    change (∑ i, a i * h (d + p i)) + w * h d = r * h d at he'
    linarith only [congrArg (· * h d) he₀, he']
  have hle : a e * (h (d + p e) - h d * h (p e)) ≤
      ∑ i, a i * (h (d + p i) - h d * h (p i)) :=
    single_le_sum (f := fun i ↦ a i * (h (d + p i) - h d * h (p i)))
      (fun i _ ↦ mul_nonneg (ha i) (sub_nonneg.mpr (hh.bounds.1.2 d (p i)))) (mem_univ e)
  rw [hid, show d + p e = 0 from twice d, hh.zero] at hle
  have hle' : a e * (1 - h d * h d) ≤ 2 * (b (src e) + b (dst e)) * h d :=
    hle.trans (mul_le_mul_of_nonneg_right (field_bound hb (src e) (dst e)) (hh.nonneg d))
  have hs : h d * h d ≤ h d := mul_le_of_le_one_right (hh.nonneg d) (hh.le_one d)
  change a e ≤ (a e + 2 * (b (src e) + b (dst e))) * h d
  linarith only [hle', mul_le_mul_of_nonneg_left hs (ha e)]

end LGT.Ising.Boundary
