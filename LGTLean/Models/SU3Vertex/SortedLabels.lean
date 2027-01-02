/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BandSymmetry
import LGTLean.Models.SU3Vertex.OrderedChain

/-!
# Sorting the two triples without changing the integer product

Both triples can be sorted by adjacent swaps. Transport only the
matrix entries. No claim about the Gram form in the new sector or
its normalization is needed.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- A finite sequence of adjacent transpositions. -/
inductive Sorts : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop
  | refl (x) : Sorts x x
  | step (b : Bool) {x y} (h : Sorts (interchange b x) y) : Sorts x y

theorem sorted_counts (x : Fin 3 → ℕ) :
    ∃ y, Sorts x y ∧ InOrder (counts y) := by
  let P (v : Fin 3 → ℝ) :=
    ∀ u : Fin 3 → ℕ, counts u = v → ∃ y, Sorts u y ∧ InOrder (counts y)
  suffices P (counts x) from this x rfl
  refine order_counts (P := P) ?_ ?_ (counts_nonneg x)
  · rintro _ _ hv u rfl
    exact ⟨u, .refl _, hv⟩
  · rintro _ _ b _ h u rfl
    obtain ⟨y, hy, ho⟩ := h _ (counts_interchange b u)
    exact ⟨y, .step b hy, ho⟩

namespace Sorts

variable {x y : Fin 3 → ℕ}

theorem hasZero (h : Sorts x y) (hx : ∃ i, x i = 0) : ∃ i, y i = 0 := by
  induction h with
  | refl => exact hx
  | @step b x y _ ih =>
    apply ih
    obtain ⟨i, hi⟩ := hx
    refine ⟨interchange b id i, ?_⟩
    cases b <;> fin_cases i <;> exact hi

theorem sum_eq (h : Sorts x y) : ∑ i, y i = ∑ i, x i := by
  induction h with
  | refl => rfl
  | step b _ ih =>
    rw [ih]
    cases b <;> simp [interchange, Fin.sum_univ_three] <;> omega

theorem rise_both (h : Sorts x y) (j : ℕ) : Sorts (rise x j) (rise y j) := by
  induction h with
  | refl => exact .refl _
  | @step b x y _ ih =>
    have he : rise (interchange b x) j = interchange b (rise x j) := by
      funext i; cases b <;> fin_cases i <;> rfl
    rw [he] at ih
    exact .step b ih

theorem second (h : Sorts x y) : (secondSize y : ℝ) = secondSize x := by
  induction h with
  | refl => rfl
  | step b _ ih => exact ih.trans (second_interchange b _)

theorem entries (h : Sorts x y) (z : Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    (center s y z t : ℝ) = center s x z t ∧
    (firstEntry s y z t : ℝ) = firstEntry s x z t ∧
    (firstEntry s z y t : ℝ) = firstEntry s z x t := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @step b x y _ ih =>
    have hh := first_interchange s b x z t
    exact ⟨ih.1.trans (center_interchange s b x z t),
      ih.2.1.trans hh.1, ih.2.2.trans hh.2⟩

end Sorts

namespace LoopChain

variable {Q R : LoopChain}

theorem sorted_mat (hx : Sorts Q.x R.x) (hy : Sorts Q.y R.y) (s : Bool) (n t : ℕ) :
    (R.mat s n t : Matrix _ _ ℝ) = Q.mat s n t := by
  ext i j
  have ha := hx.rise_both j.val
  have hb := hy.rise_both (n - j.val)
  have h := ha.entries (rise R.y (n - j.val)) s t
  have h' := hb.entries (rise Q.x j.val) s t
  simp only [mat, Matrix.of_apply]
  rw [h.1, h.2.1, h.2.2, ha.second, hb.second, center_symm s (rise Q.x j.val),
    h'.1, h'.2.1, h'.2.2, center_symm]

theorem sorted_version (Q : LoopChain) :
    ∃ R : LoopChain, InOrder (counts R.x) ∧ InOrder (counts R.y) ∧
    (∑ i, R.x i) = ∑ i, Q.x i ∧ (∑ i, R.y i) = ∑ i, Q.y i ∧
    ∀ s n t, (R.mat s n t : Matrix _ _ ℝ) = Q.mat s n t := by
  obtain ⟨x, hx, ho⟩ := sorted_counts Q.x
  obtain ⟨y, hy, hp⟩ := sorted_counts Q.y
  exact ⟨⟨x, y, hx.hasZero Q.hx, hy.hasZero Q.hy⟩, ho, hp, hx.sum_eq, hy.sum_eq, sorted_mat hx hy⟩

end LoopChain

end LGT.SU3Vertex.LoopChart

end
