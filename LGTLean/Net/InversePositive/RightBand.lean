/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Prefix
import LGTLean.Net.InversePositive.FirstZero

/-!
# A local rescaling at three consecutive edges

When both second diagonals have the same product form, a contact
can be analysed without any growing products of scale factors. Only
the two ratios immediately adjacent to the contact are required.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {a b : ℝ} {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}

/-- The upper diagonal at distance two factors over the two steps. -/
structure RightBand (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v p : Fin (n + 1) → ℝ) : Prop extends ColumnZ A where
  zero : v 0 = 0
  pos : ∀ j, 0 < j → 0 < v j
  rate : ∀ j, 0 < j → 0 < p j
  one : ∀ i j, i.val + 1 = j.val → A i j = -(v j * p j)
  two : ∀ i j l : Fin (n + 1), i.val + 1 = j.val → j.val + 1 = l.val →
    A i l = -(v l * v j)

namespace RightBand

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

theorem first_row (ha : RightBand A v p)
    (h : Section A k σ a x y) (hi : i < k) (h₁ : i.val + 1 = j.val) (hx : 0 ≤ x) :
    v j * p j * x j ≤ A i i * x i + σ * y i := by
  have hm := h.jump ha.toFiveZ hi (show i ≠ j by omega) hx
  rwa [ha.one i j h₁, neg_neg] at hm

/-- At a vanishing entry, eliminate the second jump by testing the next row. -/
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
