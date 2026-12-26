/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells
import LGTLean.Net.CubicOscillation

/-!
# The cells of a sub-box

`LGT.CubicCells.boxCells`: the plaquettes and links of the box of `LGTLean/Net/CubicCells.lean` in
the sub-box with the corners `lo` and `hi`. They are the image of the cells of a box of the size of
the sub-box (`LGT.CubicCells.map_subCell`), so a sum over them of a function of the kind and the
direction of the cells is at most the number of vertices times the sum over the six kinds
(`LGT.CubicCells.sum_boxCells_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

variable {n s : Fin 3 → ℕ}

open scoped Classical in
/-- The cells in the box with the corners `lo` and `hi`. -/
def boxCells (n lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  univ.filter fun e ↦ Sum.elim (· ∈ plaqsIn (n := n) lo hi) (· ∈ linksIn (n := n) lo hi) e

theorem inl_mem_boxCells {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} :
    .inl p ∈ boxCells n lo hi ↔ ∀ j, lo j ≤ (p.val.1 j : ℕ) ∧
      (p.val.1 j : ℕ) + (if j = p.val.2 then 0 else 1) ≤ hi j := by
  simp only [boxCells, mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem inr_mem_boxCells {lo hi : Fin 3 → ℕ} {l : BoxLink n} :
    .inr l ∈ boxCells n lo hi ↔ ∀ j, lo j ≤ (l.val.1 j : ℕ) ∧
      (l.val.1 j : ℕ) + (if j = l.val.2 then 1 else 0) ≤ hi j := by
  simp only [boxCells, mem_filter, mem_univ, true_and]
  exact Iff.rfl

/-- The vertex of a cell. -/
def cellVertex : BoxPlaq n ⊕ BoxLink n → BoxVertex n
  | .inl p => p.val.1
  | .inr l => l.val.1

theorem cellVertex_of_mem {lo hi : Fin 3 → ℕ} {e : BoxPlaq n ⊕ BoxLink n}
    (h : e ∈ boxCells n lo hi) (j : Fin 3) :
    lo j ≤ (cellVertex e j : ℕ) ∧ (cellVertex e j : ℕ) ≤ hi j := by
  rcases e with p | l
  · have := inl_mem_boxCells.1 h j
    exact ⟨this.1, by change (p.val.1 j : ℕ) ≤ _; omega⟩
  · have := inr_mem_boxCells.1 h j
    exact ⟨this.1, by change (l.val.1 j : ℕ) ≤ _; omega⟩

theorem boxCells_mono {lo hi lo' hi' : Fin 3 → ℕ} (h : ∀ j, lo' j ≤ lo j) (h' : ∀ j, hi j ≤ hi' j) :
    boxCells n lo hi ⊆ boxCells n lo' hi' := fun e he ↦ by
  rcases e with p | l
  · exact inl_mem_boxCells.2 fun j ↦ ⟨(h j).trans (inl_mem_boxCells.1 he j).1,
      (inl_mem_boxCells.1 he j).2.trans (h' j)⟩
  · exact inr_mem_boxCells.2 fun j ↦ ⟨(h j).trans (inr_mem_boxCells.1 he j).1,
      (inr_mem_boxCells.1 he j).2.trans (h' j)⟩

/-- A cell of a sub-box as a cell of a box of the same size. -/
theorem exists_subCell_eq (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) {e : BoxPlaq n ⊕ BoxLink n}
    (he : e ∈ boxCells n o fun j ↦ o j + s j) :
    ∃ e', subCell o h e' = e ∧ ∀ j, o j + (cellVertex e' j : ℕ) = cellVertex e j := by
  rcases e with p | l
  · have h1 := inl_mem_boxCells.1 he
    obtain ⟨h2, h3, -⟩ := fin_ne p.val.2
    let x : BoxVertex s := fun j ↦ ⟨(p.val.1 j : ℕ) - o j, by have := h1 j; omega⟩
    have hx : ∀ j, o j + (x j : ℕ) = p.val.1 j := fun j ↦ by
      have := h1 j
      change o j + ((p.val.1 j : ℕ) - o j) = _
      omega
    refine ⟨.inl ⟨(x, p.val.2), ?_, ?_⟩, congrArg Sum.inl (Subtype.ext (Prod.ext
      (funext fun j ↦ Fin.ext (hx j)) rfl)), hx⟩
    · have h4 := h1 (p.val.2 + 1)
      rw [ite_eq_right h2] at h4
      have := hx (p.val.2 + 1)
      dsimp only
      omega
    · have h4 := h1 (p.val.2 + 2)
      rw [ite_eq_right h3] at h4
      have := hx (p.val.2 + 2)
      dsimp only
      omega
  · have h1 := inr_mem_boxCells.1 he
    let x : BoxVertex s := fun j ↦ ⟨(l.val.1 j : ℕ) - o j, by have := h1 j; omega⟩
    have hx : ∀ j, o j + (x j : ℕ) = l.val.1 j := fun j ↦ by
      have := h1 j
      change o j + ((l.val.1 j : ℕ) - o j) = _
      omega
    refine ⟨.inr ⟨(x, l.val.2), ?_⟩, congrArg Sum.inr (Subtype.ext (Prod.ext
      (funext fun j ↦ Fin.ext (hx j)) rfl)), hx⟩
    have h4 := h1 l.val.2
    rw [ite_eq_left rfl] at h4
    have := hx l.val.2
    dsimp only
    omega

/-- **The cells of a sub-box** are the image of those of a box of the same size. -/
theorem map_subCell (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) :
    univ.map (subCell o h) = boxCells n o fun j ↦ o j + s j := by
  ext e
  constructor
  · intro he
    obtain ⟨e', -, rfl⟩ := mem_map.1 he
    rcases e' with p | l
    · refine inl_mem_boxCells.2 fun j ↦ ?_
      obtain ⟨h1, h2⟩ := p.property
      have h3 := (p.val.1 j).isLt
      change o j ≤ o j + (p.val.1 j : ℕ) ∧
        o j + (p.val.1 j : ℕ) + (if j = p.val.2 then 0 else 1) ≤ o j + s j
      rcases fin_cases_of p.val.2 j with rfl | rfl | rfl
      · rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right (fin_ne _).1]
        omega
      · rw [ite_eq_right (fin_ne _).2.1]
        omega
    · refine inr_mem_boxCells.2 fun j ↦ ?_
      have h1 : (l.val.1 l.val.2 : ℕ) < s l.val.2 := l.property
      have h3 := (l.val.1 j).isLt
      change o j ≤ o j + (l.val.1 j : ℕ) ∧
        o j + (l.val.1 j : ℕ) + (if j = l.val.2 then 1 else 0) ≤ o j + s j
      by_cases hj : j = l.val.2
      · rw [ite_eq_left hj, hj]
        omega
      · rw [ite_eq_right hj]
        omega
  · intro he
    obtain ⟨e', h1, -⟩ := exists_subCell_eq o h he
    exact mem_map.2 ⟨e', mem_univ _, h1⟩

/-- A sum over the cells of a sub-box. -/
theorem sum_boxCells_le (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) {fp fl : Fin 3 → ℝ}
    (hp : ∀ k, 0 ≤ fp k) (hl : ∀ k, 0 ≤ fl k) :
    ∑ e ∈ boxCells n o fun j ↦ o j + s j, Sum.elim (fun p : BoxPlaq n ↦ fp p.val.2)
      (fun l : BoxLink n ↦ fl l.val.2) e ≤
        (∏ j, ((s j : ℝ) + 1)) * (∑ k, fp k + ∑ k, fl k) := by
  classical
  have key : ∀ (P : BoxVertex s × Fin 3 → Prop) [DecidablePred P] (f : Fin 3 → ℝ),
      (∀ k, 0 ≤ f k) → ∑ x : {x // P x}, f x.val.2 ≤ (∏ j, ((s j : ℝ) + 1)) * ∑ k, f k :=
    fun P _ f hf ↦ by
      have h1 : ∑ x : {x // P x}, f x.val.2 = ∑ x : BoxVertex s × Fin 3 with P x, f x.2 :=
        (sum_subtype (univ.filter P) (fun x ↦ by simp) fun x ↦ f x.2).symm
      rw [h1]
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦ hf x.2).trans
        (le_of_eq ?_)
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
  rw [← map_subCell o h, sum_map, Fintype.sum_sum_type, mul_add]
  exact add_le_add (key _ fp hp) (key _ fl hl)

end LGT.CubicCells

end
