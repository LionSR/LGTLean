/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBudget

/-!
# From energy to decay of the boundary discrepancy

In a five-diagonal equation the only omitted term at the cut
is the one coming from the second neighbour. Repeating the
transmission bound therefore controls the three terms needed
for the tail test.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {u v : Fin (n + 1) → ℝ}

private theorem strip (ha : FiveZ A) {j i : Fin (n + 1)} (hi : i < k)
    (hj : k.val + 1 = j.val) :
    (A *ᵥ truncate k x) i = (A *ᵥ x) i - A i j * x j := by
  rw [eq_sub_iff_add_eq]
  have he (l) : A i l * truncate k x l + (if l = j then A i j * x j else 0) = A i l * x l := by
    by_cases hl : l ≤ k
    · rw [truncate_at hl, ite_eq_right (by omega : l ≠ j), add_zero]
    rw [truncate_after (lt_of_not_ge hl), mul_zero, zero_add]
    split_ifs with h
    · rw [h]
    · rw [ha.far i l (Or.inl (by omega)), zero_mul]
  simpa only [mulVec, dotProduct, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using
    (sum_congr (s₁ := univ) rfl fun l _ ↦ he l)

private theorem strip_force (ha : FiveZ A)
    {j : Fin (n + 1)} (hj : k.val + 1 = j.val) {a : ℝ}
    (ha' : ∀ i : Fin (n + 1), i.val + 1 = k.val → -A i j * w k = a * w i)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (i : Fin (n + 1)) (hi : i < k) :
    ((A *ᵥ truncate k x) i + σ * truncate k y i) * w k =
      if i.val + 1 = k.val then a * x j * w i else 0 := by
  rw [strip ha hi hj, truncate_at hi.le]
  split_ifs with h
  · linear_combination w k * he i hi + x j * ha' i h
  · rw [ha.far i j (Or.inl (by omega)), zero_mul, sub_zero, he i hi, zero_mul]

theorem section_decay {T a : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (h₁ : FiveZ A) (h₂ : FiveZ B)
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2) (ha : 0 ≤ a)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    {j : Fin (n + 1)} (hj : k.val + 1 = j.val)
    (hc : ∀ i : Fin (n + 1), i.val + 1 = k.val → -A i j * w k = T * a * w i)
    (hc' : ∀ i : Fin (n + 1), i.val + 1 = k.val → -B i j * w k = T * a * w i) :
    2 * T * pairSize x y k ≤ 5 * a * pairSize x y j := by
  have hm := transmission (x := truncate k x) (y := truncate k y)
    hw hT hA hB hs hr ha k ((truncate_at (Fin.zero_le _)).trans hx)
    ((truncate_at (Fin.zero_le _)).trans hy) (fun _ h ↦ truncate_after h)
    (fun _ h ↦ truncate_after h) (strip_force h₁ hj hc he) (strip_force h₂ hj hc' he')
  rwa [truncate_at le_rfl, truncate_at le_rfl] at hm

/-- Three applications of the transmission estimate suffice. -/
theorem Fades.of_steps {j : Fin (n + 1)} (hj : k.val + 1 = j.val)
    (h₀ : 3 * pairSize x y k ≤ pairSize x y j)
    (h₁ : 3 * pairSize x y (earlier k 1) ≤ pairSize x y k)
    (h₂ : pairSize x y (earlier k 2) ≤ pairSize x y (earlier k 1)) :
    Fades k x y := by
  have h : k < j := by omega
  have hm : pairSize x y j ≤ tail k x + tail k y := add_le_add (le_tail h) (le_tail h)
  exact ⟨h₀.trans hm, by linarith, by linarith⟩

end ManyBody.InversePositive

end
