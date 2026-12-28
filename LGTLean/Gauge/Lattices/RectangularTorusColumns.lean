/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.RectangularTorusParity
import LGTLean.Gauge.Lattices.SquareTorusHeight

/-!
# Column charges and the horizontal winding

On the `M` by `N` torus, put flux `u(x)` on each horizontal link
leaving column `x`. Its divergence is `u(x) - u(x-1)` at each vertex
of that column. Its scalar product with any neutral field depends
only on the horizontal winding of the latter and the sum of `u`.

The two seam sums use the convention of arXiv:2006.10038v2,
lines 160–162, with the same orientation as `SquareTorus.windings`.
-/

open Finset

namespace LGT.RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N] {X : Type*} [AddCommGroup X]

/-- On equal periods the rectangular and square seam conventions agree. -/
theorem windings_square (l : (ZMod M × ZMod M) × Bool → X) :
    windings l = SquareTorus.windings l := rfl

/-- The horizontal winding through the reference seam. -/
def horizontal : ((ZMod M × ZMod N) × Bool → X) →+ X :=
  (AddMonoidHom.fst X X).comp windings

theorem horizontal_plaquette (v : ZMod M × ZMod N) :
    horizontal (rectangularPlaquette v).flow = 0 :=
  congrArg Prod.fst (windings_plaquette v)

/-- All columns see the same flux in a neutral field. -/
theorem sum_horizontal_eq {l : (ZMod M × ZMod N) × Bool → X}
    (hl : (rectangularTorus M N).divergence l = 0) (x : ZMod M) :
    ∑ y, l ((x, y), false) = horizontal l := by
  refine Z2.apply_eq_apply_zero_of_add_one (fun i ↦ ∑ y, l ((i, y), false)) (fun i ↦ ?_) x
  have h : ∑ y, (rectangularTorus M N).divergence l (i + 1, y) = 0 := by simp [hl]
  simp only [divergence_apply, sum_add_distrib, sum_sub_distrib, add_sub_cancel_right,
    SquareTorus.sum_sub_one (fun y ↦ l ((i + 1, y), true)), sub_self, add_zero] at h
  exact sub_eq_zero.mp h

/-- Every horizontal winding is realized by a single row of flux. -/
theorem exists_horizontal (M N : ℕ) [NeZero M] [NeZero N] (a : X) :
    ∃ l, (rectangularTorus M N).divergence l = 0 ∧ horizontal l = a := by
  let l := fun e : (ZMod M × ZMod N) × Bool ↦ if e.2 = false ∧ e.1.2 = 0 then a else 0
  refine ⟨l, funext fun ⟨x, y⟩ ↦ ?_, ?_⟩
  · rw [divergence_apply]
    simp [l]
  · change ∑ y : ZMod N, l ((0, y), false) = a
    simp [l]

/-- Put one horizontal electric field on each column. -/
def columns (N : ℕ) (u : ZMod M → X) (e : (ZMod M × ZMod N) × Bool) : X :=
  if e.2 then 0 else u e.1.1

/-- The charge of a column, repeated at every site in the column. -/
def columnCharge (N : ℕ) (u : ZMod M → X) (v : ZMod M × ZMod N) : X :=
  u v.1 - u (v.1 - 1)

theorem divergence_columns (u : ZMod M → X) :
    (rectangularTorus M N).divergence (columns N u) = columnCharge N u := by
  ext ⟨x, y⟩
  rw [divergence_apply]
  simp [columns, columnCharge]

theorem horizontal_columns (u : ZMod M → ℤ) :
    horizontal (columns N u) = (N : ℤ) * u 0 := by
  change ∑ y : ZMod N, columns N u ((0, y), false) = _
  simp [columns, ZMod.card]

omit [NeZero N] in
/-- A column field with total zero is an integral gradient. -/
theorem columns_gradient (u : ZMod M → ℤ) (hu : ∑ x, u x = 0) :
    ∃ φ, columns N u = (rectangularTorus M N).intGradient φ := by
  refine ⟨fun v ↦ -Z2.cyclicPrefixSum u v.1, ?_⟩
  funext e
  obtain ⟨⟨x, y⟩, _ | _⟩ := e <;>
    simp [columns, Lattice.intGradient, Z2.cyclicPrefixSum_add_one u hu]

theorem sum_sq_columns (u : ZMod M → ℝ) :
    (∑ e, columns N u e ^ 2) = (N : ℝ) * ∑ i, u i ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, columns, ite_true, Bool.false_eq_true,
    ite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  simp [ZMod.card, mul_sum]

/-- A real column test against a neutral integer field. -/
theorem sum_columns_mul {l : (ZMod M × ZMod N) × Bool → ℤ}
    (hl : (rectangularTorus M N).divergence l = 0) (u : ZMod M → ℝ) :
    ∑ e, columns N u e * (l e : ℝ) = (∑ x, u x) * horizontal l := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, columns, ite_true, Bool.false_eq_true,
    ite_false, zero_mul, zero_add, ← mul_sum, ← Int.cast_sum, sum_horizontal_eq hl, sum_mul]

/-- All the dependence on the neutral field in the change of
electric energy enters through a single integer. -/
theorem sum_sq_add_columns {l : (ZMod M × ZMod N) × Bool → ℤ}
    (hl : (rectangularTorus M N).divergence l = 0) (u : ZMod M → ℤ) :
    ∑ e, (((l + columns N u) e : ℤ) : ℝ) ^ 2 =
      (∑ e, (l e : ℝ) ^ 2) + (N : ℝ) * (∑ i, (u i : ℝ) ^ 2) +
        2 * (∑ i, (u i : ℝ)) * horizontal l := by
  let v := fun i ↦ (u i : ℝ)
  rw [← sum_sq_columns v, mul_assoc, ← sum_columns_mul hl v, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have h : ((columns N u e : ℤ) : ℝ) = columns N v e := by simp [columns, v, apply_ite Int.cast]
  rw [Pi.add_apply, Int.cast_add, h]
  ring

end LGT.RectangularTorus
