/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The energy of one square with three phases

A square has four links and four vertices, some of which are marked. Its weight has a factor `β` if
it is flat, which needs four marked links, a factor for every aligned link, which needs a marked
link with marked ends, and a factor for every link and vertex without a mark.

* `LGT.MatterCells.share_pow_le`: the weight is at most that of the best of three phases, in which
  all links and no vertex, nothing, or everything is marked. In all other cases a factor
  `w` is lost.
* `LGT.MatterCells.circle_cases`: the number of the aligned links is less than that of the marked
  vertices, unless there are none, or all links are aligned.
-/

noncomputable section

namespace LGT.MatterCells

/-- The exponents of one plaquette: `i` links and `j` vertices of the ordered type, `t` aligned
links. -/
theorem share_pow_le {β η A B Λ w : ℝ} (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : β * B ≤ Λ) (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β)
    (hwB : w ^ 4 ≤ B) {i j t f c : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hti : t ≤ i) (htj : t ≤ j)
    (hf : f = 0 ∨ f = 1 ∧ i = 4) (hc : c = 0 ∨ c = 1 ∧ (f = 0 ∧ 1 ≤ i ∨ t + 1 ≤ j)) :
    β ^ (4 * f) * (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * B ^ (4 - j) * (w ^ 4) ^ c ≤ Λ ^ 4 := by
  have hβ0 : 0 < β := by linarith
  have hB0 : 0 < B := by linarith
  have hw0 : 0 < w := by linarith
  -- the mean of the three phases
  have h4 : (β * η ^ 2) ^ t * (A ^ 2 * B) ^ (4 - i) * (β * B) ^ (i - t) ≤ Λ ^ 4 := by
    have h5 : Λ ^ 4 = Λ ^ t * Λ ^ (4 - i) * Λ ^ (i - t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hΛ : 0 ≤ Λ := le_trans (by positivity) h1
    rw [h5]
    gcongr
  refine le_trans ?_ h4
  have h5 : (β * η ^ 2) ^ t * (A ^ 2 * B) ^ (4 - i) * (β * B) ^ (i - t) =
      β ^ (4 * f) * (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * B ^ (4 - j) *
        (β ^ (i - 4 * f) * B ^ (j - t)) := by
    have e1 : β ^ t * β ^ (i - t) = β ^ (4 * f) * β ^ (i - 4 * f) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have e2 : B ^ (4 - i) * B ^ (i - t) = B ^ (4 - j) * B ^ (j - t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [mul_pow, mul_pow, mul_pow]
    linear_combination (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * (B ^ (4 - i) * B ^ (i - t)) * e1 +
      (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * (β ^ (4 * f) * β ^ (i - 4 * f)) * e2
  rw [h5]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 : 1 ≤ β ^ (i - 4 * f) := one_le_pow₀ hβ
  have h7 : 1 ≤ B ^ (j - t) := one_le_pow₀ hB
  rcases hc with rfl | ⟨rfl, ⟨rfl, hi1⟩ | hj1⟩
  · rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le h6 h7
  · rw [pow_one]
    exact (hwβ.trans (le_self_pow₀ hβ (by omega))).trans (le_mul_of_one_le_right (by positivity) h7)
  · rw [pow_one]
    exact (hwB.trans (le_self_pow₀ hB (by omega))).trans (le_mul_of_one_le_left (by positivity) h6)

/-- Four links in a circle: if as many links as vertices are marked, and the ends of marked links
are marked, then none or all are marked. -/
theorem circle_cases : ∀ a₁ a₂ a₃ a₄ u₁ u₂ u₃ u₄ : Bool, (a₁ → u₁ ∧ u₂) → (a₂ → u₂ ∧ u₃) →
    (a₃ → u₄ ∧ u₃) → (a₄ → u₁ ∧ u₄) →
      a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat ≤ u₁.toNat + u₂.toNat + u₃.toNat + u₄.toNat ∧
      (¬ a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat + 1 ≤
          u₁.toNat + u₂.toNat + u₃.toNat + u₄.toNat →
        (u₁ = false ∧ u₂ = false ∧ u₃ = false ∧ u₄ = false) ∨
          (u₁ ∧ u₂ ∧ u₃ ∧ u₄ ∧ a₁ ∧ a₂ ∧ a₃ ∧ a₄)) := by
  intro a₁ a₂ a₃ a₄
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> intro u₁ u₂ u₃ u₄ <;>
    cases u₁ <;> cases u₂ <;> cases u₃ <;> cases u₄ <;> simp

theorem prod_ite_pow (c : ℝ) (a₁ a₂ a₃ a₄ : Bool) :
    (if a₁ then c else 1) * (if a₂ then c else 1) * (if a₃ then c else 1) *
      (if a₄ then c else 1) = c ^ (a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp <;> ring

theorem prod_ite_pow' (c : ℝ) (a₁ a₂ a₃ a₄ : Bool) :
    (if a₁ then 1 else c) * (if a₂ then 1 else c) * (if a₃ then 1 else c) *
      (if a₄ then 1 else c) = c ^ (4 - (a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat)) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp <;> ring

end LGT.MatterCells

end
