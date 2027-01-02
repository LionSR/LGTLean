/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ColumnSymmetry
import LGTLean.Models.SU3Vertex.OrderedColumns

/-!
# Ordering the counts for the column estimate

Joint permutations preserve the denominator. Once the first triple
is sorted, correcting an inversion of the second triple decreases the
denominator. Thus the hardest case is the sorted chamber.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

def InOrder (x : Fin 3 → ℝ) := x 0 ≤ x 1 ∧ x 1 ≤ x 2

def Inversion (b : Bool) (x : Fin 3 → ℝ) := if b then x 2 ≤ x 1 else x 1 ≤ x 0

theorem order_counts {P : (Fin 3 → ℝ) → Prop}
    (base : ∀ x, 0 ≤ x → InOrder x → P x)
    (pull : ∀ x, 0 ≤ x → ∀ b, Inversion b x → P (interchange b x) → P x)
    {x : Fin 3 → ℝ} (hx : 0 ≤ x) : P x := by
  have last (u : Fin 3 → ℝ) (hu : 0 ≤ u) (h₀ : u 0 ≤ u 2) (h₁ : u 1 ≤ u 2) : P u := by
    rcases le_total (u 0) (u 1) with h | h
    · exact base _ hu ⟨h, h₁⟩
    · exact pull _ hu false h (base _ (interchange_nonneg _ hu) ⟨h, h₀⟩)
  have mid (u : Fin 3 → ℝ) (hu : 0 ≤ u) (h : u 0 ≤ u 1) : P u := by
    rcases le_total (u 1) (u 2) with h' | h'
    · exact base _ hu ⟨h, h'⟩
    · exact pull _ hu true h' (last _ (interchange_nonneg _ hu) h h')
  rcases le_total (x 0) (x 1) with h | h
  · exact mid _ hx h
  · exact pull _ hx false h (mid _ (interchange_nonneg _ hx) h)

theorem InOrder.exists_stages {x : Fin 3 → ℝ} (h : InOrder x) (hx : 0 ≤ x) :
    ∃ u, 0 ≤ u ∧ x = stages u := by
  refine ⟨![x 0, x 1 - x 0, x 2 - x 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx 0
    · exact sub_nonneg.mpr h.1
    · exact sub_nonneg.mpr h.2
  · funext i
    fin_cases i <;> simp [stages]

theorem unitScale_joint (x y : Fin 3 → ℝ) (t : ℝ) (b : Bool) :
    unitScale (interchange b x) (interchange b y) t = unitScale x y t := by
  cases b <;> simp [unitScale, volume, factors, interchange] <;> ring

theorem unitScale_swap {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (ho : InOrder x) {b : Bool} (hr : Inversion b y) :
    unitScale x (interchange b y) t ≤ unitScale x y t := by
  have hp (i j : Fin 3) : 0 ≤ t + 2 + 1 + x i + x j + y i + y j :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) (hx i)) (hx j)) (hy i)) (hy j)
  apply sub_nonneg.mp
  cases b
  · change y 1 ≤ y 0 at hr
    apply (mul_nonneg (mul_nonneg (sub_nonneg.mpr ho.1) (sub_nonneg.mpr hr))
      (hp 0 1)).trans_eq
    simp [unitScale, volume, factors, interchange]
    ring
  · change y 2 ≤ y 1 at hr
    apply (mul_nonneg (mul_nonneg (sub_nonneg.mpr ho.2) (sub_nonneg.mpr hr))
      (hp 1 2)).trans_eq
    simp [unitScale, volume, factors, interchange]
    ring

end LGT.SU3Vertex.LoopChart

end
