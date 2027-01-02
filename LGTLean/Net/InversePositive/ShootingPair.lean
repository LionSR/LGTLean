/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.BoundaryLoss
import LGTLean.Net.InversePositive.PositiveShooting

/-!
# Local transmission estimates for an eigenvector and a section

The cut is tested only when the two forward ratios at the cut
are small. All earlier ratios may be much larger.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)} {a b : ℝ}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

/-- A common basis change and a common second diagonal. -/
structure ShootingPair (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w v p q : Fin (n + 1) → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  weight : ∀ i, 0 < w i
  step : ∀ i j : Fin (n + 1), i.val + 1 = j.val → v j * w j = T * w i
  rate : ∀ i, 5 * v i ≤ 2 * T
  left : RightBand A v p
  right : RightBand B v q
  first : NegativeEnergy (shifted (scaled A w)) (T ^ 2)
  second : NegativeEnergy (shifted (scaled B w)) (T ^ 2)

theorem Section.difference {u v : Fin (n + 1) → ℝ} (h : Section A k σ a u v)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0) (hi : i < k) :
    (A *ᵥ (x - u)) i + σ * (y - v) i = 0 := by
  rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
  linarith only [he i, h.equation i hi]

namespace ShootingPair

theorem decay (h : ShootingPair A B w v p q T) (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    (hj : i ≤ k) (hi : i.val + 1 = j.val) {a : ℝ} (ha : 0 ≤ a)
    (hc : a * (5 * v j) ≤ 2 * T) :
    a * pairSize x y i ≤ pairSize x y j := by
  have h₁ : 0 < j := (Fin.zero_le i).trans_lt (by omega)
  have hu := section_decay h.weight h.pos h.first h.second h.left.toFiveZ h.right.toFiveZ
    hs hr (h.left.pos j h₁).le hx hy (fun i e ↦ he i (e.trans_le hj))
    (fun i e ↦ he' i (e.trans_le hj)) hi
    (fun l hl ↦ by rw [h.left.two l i j hl hi, neg_neg, mul_assoc, h.step l i hl]; ring)
    (fun l hl ↦ by rw [h.right.two l i j hl hi, neg_neg, mul_assoc, h.step l i hl]; ring)
  have hp : 0 ≤ pairSize x y j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) h.pos)
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_right hc hp]

theorem fades (h : ShootingPair A B w v p q T) (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    (hk : 2 ≤ k.val) (hj : k.val + 1 = j.val)
    (hc : 15 * v k ≤ 2 * T) (hc' : 15 * v j ≤ 2 * T) :
    Fades k x y := by
  apply Fades.of_steps hj
  · exact h.decay hs hr hx hy he he' le_rfl hj (by norm_num) (by linarith only [hc'])
  · exact h.decay hs hr hx hy he he' (show earlier k 1 ≤ k from Nat.sub_le _ _)
      (show (earlier k 1).val + 1 = k.val from Nat.sub_add_cancel (by omega)) (by norm_num)
      (by linarith only [hc])
  · have hi : (earlier k 2).val + 1 = (earlier k 1).val := by simp [earlier]; omega
    simpa only [one_mul] using h.decay hs hr hx hy he he'
      (show earlier k 2 ≤ k from Nat.sub_le _ _) hi zero_le_one (by rw [one_mul]; exact h.rate _)

end ShootingPair

end ManyBody.InversePositive

end
