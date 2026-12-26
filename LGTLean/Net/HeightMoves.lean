/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local moves between configurations with the same flux

Let every edge `e` of a finite surface lie between two faces `P e` and `Q e`. A configuration is a
nonnegative integer on every edge. The move at a face `f` lowers the edges with `P e = f` by one and
raises those with `Q e = f` by one, provided that the result is nonnegative.

Two configurations are connected by such moves if they differ by the differences of a function on
the faces and there is a real function `K` on the faces that increases from `P e` to `Q e` along
every empty edge of the first configuration (`ManyBody.HeightMoves.reflTransGen_of_potential`).
Without such a function there can be closed walks along empty edges, on which no move is possible.

The proof lowers the function `h` that describes the difference, at a face where it is maximal and
`K` is the largest among those. If the move is not possible there, some edge `e` with `P e = f` is
empty in both configurations, and the face `Q e` is another maximum of `h` with a larger value
of `K`.

The file mentions no gauge theory and is to be moved to QICLean.
-/

open Finset

namespace ManyBody.HeightMoves

variable {F E : Type*} [DecidableEq F]

/-- **The move at a face** in one of its two directions. -/
def IsMove (P Q : E → F) (m m' : E → ℤ) : Prop :=
  (∀ e, 0 ≤ m e) ∧ (∀ e, 0 ≤ m' e) ∧ ∃ f, ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
    ∀ e, m' e = m e + t * ((if P e = f then 1 else 0) - if Q e = f then 1 else 0)

theorem IsMove.symm {P Q : E → F} {m m' : E → ℤ} (h : IsMove P Q m m') : IsMove P Q m' m := by
  obtain ⟨h1, h2, f, t, ht, h3⟩ := h
  exact ⟨h2, h1, f, -t, by rcases ht with rfl | rfl <;> simp, fun e ↦ by rw [h3 e]; ring⟩

/-- **Connectedness by moves.** -/
theorem reflTransGen_of_potential [Fintype F] (P Q : E → F) (m : E → ℤ) (hm : ∀ e, 0 ≤ m e)
    (K : F → ℝ) (hK : ∀ e, m e = 0 → K (P e) < K (Q e)) (n : ℕ) :
    ∀ h : F → ℕ, ∑ f, h f = n → (∀ e, 0 ≤ m e + h (P e) - h (Q e)) →
      Relation.ReflTransGen (IsMove P Q) m fun e ↦ m e + h (P e) - h (Q e) := by
  induction n with
  | zero =>
    intro h hn _
    have h0 (f : F) : h f = 0 := (sum_eq_zero_iff.mp hn) f (mem_univ f)
    simp only [h0, Nat.cast_zero, add_zero, sub_zero]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro h hn hpos
    -- a maximum of `h` where `K` is the largest
    obtain ⟨f₀, hf₀⟩ : ∃ f, h f ≠ 0 := by
      by_contra h0
      push Not at h0
      simp [h0] at hn
    obtain ⟨f₁, -, h1⟩ := exists_max_image univ h ⟨f₀, mem_univ _⟩
    replace h1 (g : F) : h g ≤ h f₁ := h1 g (mem_univ g)
    obtain ⟨f, hfA, h2⟩ := exists_max_image (univ.filter fun f ↦ h f = h f₁) K
      ⟨f₁, by simp⟩
    have hf : h f = h f₁ := (mem_filter.mp hfA).2
    have hfpos : 0 < h f := by
      have := h1 f₀
      omega
    have hmax (g : F) : h g ≤ h f := hf ▸ h1 g
    set h' : F → ℕ := Function.update h f (h f - 1) with hh'
    have h3 (g : F) : (h' g : ℤ) = h g - if g = f then 1 else 0 := by
      by_cases hg : g = f
      · subst hg
        simp only [hh', Function.update_self, ite_true]
        omega
      · simp [hh', hg]
    have hsum : ∑ g, h' g = n := by
      have h5 := sum_update_of_mem (mem_univ f) h (h f - 1)
      have h6 := add_sum_erase univ h (mem_univ f)
      rw [sdiff_singleton_eq_erase] at h5
      rw [hh', h5]
      omega
    have hpos' (e : E) : 0 ≤ m e + h' (P e) - h' (Q e) := by
      rw [h3, h3]
      by_cases hP : P e = f
      · by_cases hQ : Q e = f
        · have := hpos e
          simp only [hP, hQ, ite_true] at this ⊢
          omega
        · -- the edge is not empty
          have h5 := hpos e
          simp only [hP, hQ, ite_true, ite_false] at h5 ⊢
          by_contra h6
          have h7 := hmax (Q e)
          have h8 := hm e
          have h9 : m e = 0 := by omega
          have h10 : h (Q e) = h f := by omega
          have h11 := hK e h9
          have h12 := h2 (Q e) (mem_filter.mpr ⟨mem_univ _, h10.trans hf⟩)
          rw [hP] at h11
          linarith
      · have := hpos e
        by_cases hQ : Q e = f <;> simp only [hP, hQ, ite_true, ite_false] at this ⊢ <;> omega
    refine (ih h' hsum hpos').tail ⟨hpos', hpos, f, 1, Or.inl rfl, fun e ↦ ?_⟩
    simp only [h3]
    ring

end ManyBody.HeightMoves
