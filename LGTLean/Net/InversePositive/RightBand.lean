/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Prefix
import LGTLean.Net.InversePositive.FirstZero

/-!
# Solutions near a zero for a factorized second diagonal

Let `A` be a five-diagonal Z-matrix with positive column sums whose entries above the diagonal have
the form

  `A i (i+1) = -v (i+1) p (i+1)`,  `A i (i+2) = -v (i+2) v (i+1)`,

with `v 0 = 0` and `v j, p j > 0` for `j > 0` (`RightBand A v p`). Let `x ≥ 0` have `x 0 = a`,
vanish after `k` and solve `A x + σ y = 0` at the sites before `k` (`Section A k σ a x y`), and let
`i, j, l` be consecutive sites with `j < k`. If `x j = 0`, the row `j` bounds `x l` by `σ y j`, and
the sum of the rows up to `i` gives

  `p l * ((A i i - backwardMass A i) x i + σ ∑ r ≤ i, y r) ≤ v j σ y j`.

Here `backwardMass A i = -∑ r < i, A r i` is the absolute sum of the entries of column `i` above the
diagonal. For a zero at the site `j = 1`, this and the row `0` of the other equation `B y + σ x = 0`
give an inequality between the boundary values `a` and `b`. Two equations with the same `v` are
considered, so that the factors `v` can be removed.

## Main definitions

* `ManyBody.InversePositive.RightBand`.

## Main results

* `ManyBody.InversePositive.RightBand.at_zero`, `ManyBody.InversePositive.RightBand.first_contact`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {a b : ℝ} {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}

/-- A five-diagonal Z-matrix with positive column sums, whose entries above the diagonal are
`-v j * p j` at distance one and `-v l * v j` at distance two, where `j` and `l = j + 1` are the
sites passed from the row to the column. -/
structure RightBand (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v p : Fin (n + 1) → ℝ) : Prop extends ColumnZ A where
  /-- The factor `v` vanishes at site `0`. -/
  zero : v 0 = 0
  /-- The other values of `v` are positive. -/
  pos : ∀ j, 0 < j → 0 < v j
  /-- The factors `p j`, `j > 0`, are positive. -/
  rate : ∀ j, 0 < j → 0 < p j
  /-- The entries at distance one above the diagonal. -/
  one : ∀ i j, i.val + 1 = j.val → A i j = -(v j * p j)
  /-- The entries at distance two above the diagonal. -/
  two : ∀ i j l : Fin (n + 1), i.val + 1 = j.val → j.val + 1 = l.val →
    A i l = -(v l * v j)

namespace RightBand

/-- For `j = i + 1`, the absolute sum of the entries of column `j` above the diagonal is
`v j * (p j + v i)`. -/
theorem mass (ha : RightBand A v p) (h : i.val + 1 = j.val) :
    backwardMass A j = v j * (p j + v i) := by
  have he : Iio j = insert i (Iio i) := by
    ext
    simp only [mem_insert, mem_Iio]
    omega
  rw [backwardMass, he, sum_insert (by simp), ha.one i j h]
  by_cases hi : i = 0
  · have hn : Iio (0 : Fin (n + 1)) = ∅ := Iio_bot
    simp [hi, ha.zero, hn]
  let r : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hv : 0 < i.val := Fin.pos_of_ne_zero hi
  have hr : r.val + 1 = i.val := Nat.sub_add_cancel hv
  have hs : ∑ t ∈ Iio i, A t j = A r j := by
    apply sum_eq_single_of_mem r (mem_Iio.mpr (by omega))
    intro t ht ht'
    exact ha.far _ _ (Or.inl (by have := mem_Iio.mp ht; omega))
  rw [hs, ha.two _ _ _ hr h]
  ring

/-- For a solution `x ≥ 0` and `j = i + 1`, `v j p j x j ≤ A i i x i + σ y i`. -/
theorem first_row (ha : RightBand A v p)
    (h : Section A k σ a x y) (hi : i < k) (h₁ : i.val + 1 = j.val) (hx : 0 ≤ x) :
    v j * p j * x j ≤ A i i * x i + σ * y i := by
  have hm := h.jump ha.toFiveZ hi (show i ≠ j by omega) hx
  rwa [ha.one i j h₁, neg_neg] at hm

/-- If a solution `x ≥ 0` has a zero at `j < k`, then
`p l * ((A i i - backwardMass A i) x i + σ ∑ r ≤ i, y r) ≤ v j σ y j`, for consecutive `i, j, l`. -/
theorem at_zero (ha : RightBand A v p) (h : Section A k σ a x y)
    (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) (hj : j < k)
    (hx : 0 ≤ x) (hz : x j = 0) :
    p l * ((A i i - backwardMass A i) * x i + σ * (∑ r ∈ Iic i, y r)) ≤
      v j * (σ * y j) := by
  have hl := h.prefix ha.toColumnZ h₁ h₂ (by omega) hx
  rw [hz, mul_zero, zero_sub, ha.two _ _ _ h₁ h₂, neg_mul, neg_neg] at hl
  have hu := ha.first_row h hj h₂ hx
  rw [hz, mul_zero, zero_add] at hu
  have hp : 0 < j := by exact Fin.pos_of_ne_zero (by intro he; rw [he, Fin.val_zero] at h₁; omega)
  have hq := ha.rate l (hp.trans (by omega))
  linarith only [mul_le_mul_of_nonneg_left hl hq.le,
    mul_le_mul_of_nonneg_left hu (ha.pos j hp).le]

/-- Let `x, y ≥ 0` solve the coupled equations at the sites before `k`, with `σ > 0` and boundary
values `a`, `b`. If `x` has a zero at the site `j = 1 < k`, then
`p l q j (A 0 0 * a + σ b) ≤ σ (B 0 0 * b + σ a)`, with `l = 2`. -/
theorem first_contact (ha : RightBand A v p) (hb : RightBand B v q)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Section A k σ a x y) (h' : Section B k σ b y x)
    (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) (hj : j < k)
    (hz : x j = 0) (hσ : 0 < σ) (hi : i = 0) :
    p l * q j * (A i i * a + σ * b) ≤ σ * (B i i * b + σ * a) := by
  subst i
  have hl := ha.at_zero h h₁ h₂ hj hx hz
  have hu := hb.first_row h' (show 0 < k by omega) h₁ hy
  rw [h.initial, h'.initial] at hu
  have hn : Iic (0 : Fin (n + 1)) = {0} := Iic_bot
  have hz' : Iio (0 : Fin (n + 1)) = ∅ := Iio_bot
  simp only [hn, sum_singleton, h.initial, h'.initial, backwardMass, hz', sum_empty,
    neg_zero, sub_zero] at hl
  have hv : 0 < j := Fin.pos_of_ne_zero (by intro he; rw [he, Fin.val_zero] at h₁; omega)
  linarith only [mul_le_mul_of_nonneg_left hu hσ.le,
    mul_le_mul_of_nonneg_left hl (hb.rate j hv).le]

end RightBand

end ManyBody.InversePositive

end
