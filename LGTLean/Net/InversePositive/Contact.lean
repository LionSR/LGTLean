/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.RightBand

/-!
# Deriving the five scalar inequalities

We use the first site at which one component touches zero.
The earlier entries of both components are then positive.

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

private theorem two_le_prefix (hx : 0 ≤ x) (h : o < i) :
    x i + x o ≤ ∑ j ∈ Iic i, x j := by
  have he : ({i, o} : Finset _) ⊆ Iic i := by
    simp only [insert_subset_iff, mem_Iic, le_refl, singleton_subset_iff, true_and]
    exact h.le
  have hm := sum_le_sum_of_subset_of_nonneg he (f := x) fun j _ _ ↦ hx j
  rwa [sum_insert (by simpa using h.ne'), sum_singleton] at hm

theorem RightBand.contact (ha : RightBand A v p) (hb : RightBand B v q)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Section A k σ a x y) (h' : Section B k σ b y x)
    (h₀ : o.val + 1 = i.val) (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val)
    (hj : j < k) (hz : x j = 0) (hσ : 0 < σ) (hm : ∀ r, r < j → 0 < x r ∧ 0 < y r) :
    Contact (p l) (q j) (p i) (q i + v o) (A i i) (B i i) (A o o) (v i) (v o)
      (B o o - backwardMass B o) (σ ^ 2) (v i * x i) (v i * (σ * y i))
      (v i * v j * (σ * y j)) (σ * y o) (x o) := by
  have ho : o < i := by omega
  have hi : i < j := by omega
  have hpi := (Fin.zero_le _).trans_lt ho
  have hv := ha.pos i hpi
  have hp := ha.rate l (hpi.trans (by omega))
  have hs := h.prefix ha.toColumnZ h₀ h₁ (by omega) hx
  have ht := h'.prefix hb.toColumnZ h₀ h₁ (by omega) hy
  rw [ha.mass h₀, hz, mul_zero, sub_zero] at hs
  rw [hb.mass h₀, hb.two o i j h₀ h₁] at ht
  refine ⟨sq_pos_of_pos hσ, mul_pos hv (hm i hi).1, mul_pos hv (mul_pos hσ (hm i hi).2),
    mul_pos hσ (hm o (ho.trans hi)).2, hx o, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := ha.at_zero h h₁ h₂ hj hx hz
    rw [ha.mass h₀] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hv.le, mul_le_mul_of_nonneg_left
      (two_le_prefix hy ho) (mul_pos (mul_pos hv hp) hσ).le]
  · linarith only [mul_le_mul_of_nonneg_left (hb.first_row h' (hi.trans hj) h₁ hy)
      (mul_pos hv hσ).le]
  · linarith only [ha.first_row h (ho.trans (hi.trans hj)) h₀ hx]
  · have hle := single_le_sum (f := y) (fun s _ ↦ hy s) (mem_Iic.mpr (le_refl o))
    linarith only [hs, mul_nonneg (ha.remainder o).le (hx o),
      mul_le_mul_of_nonneg_left hle hσ.le]
  · have hle := single_le_sum (f := x) (fun s _ ↦ hx s) (mem_Iic.mpr (le_refl o))
    linarith only [mul_le_mul_of_nonneg_left ht hσ.le,
      mul_le_mul_of_nonneg_left hle (sq_nonneg σ)]

theorem Section.positive_end (h : Section A k σ a x y) (ha : ColumnZ A) (hp : 0 < a)
    (hs : 0 ≤ σ) (hy : 0 ≤ y) : 0 < x k := by
  obtain ⟨i, hi, hp⟩ := ha.positive_somewhere (x := x) ⟨0, h.initial ▸ hp⟩
  rcases lt_trichotomy i k with hl | rfl | hr
  · exact False.elim ((add_pos_of_pos_of_nonneg hp (mul_nonneg hs (hy i))).ne'
      (h.equation _ hl))
  · exact hi
  · exact False.elim (hi.ne' (h.after _ hr))

end ManyBody.InversePositive

end
