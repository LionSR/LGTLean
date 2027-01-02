/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldChains
import LGTLean.Net.LayerPaths

/-!
# Paths with few good cells on the torus

Two copies of the histories of events of the theory in two fields on the `L × L` torus, `L = 2 ℓ`,
with `M₀ + 2` slabs. Cells of both kinds may be good.

* `LGT.MatterCells.card_adj_le`, `LGT.MatterCells.card_cellSite_le`,
  `LGT.MatterCells.card_siteCell_le`: a cell has at most 81 neighbours and 108 boxes near it, and a
  box is near to at most 81 cells.
* `LGT.MatterCells.sum_within_le`: **the weight of the histories in which a cell of the last two
  slabs is reached with at most `k` good cells**, if each box that is off costs `v ^ 81`.
-/

open Finset Function

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard EventHistory Surface

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-! ### Numbers of neighbours -/

section Count

variable {L : ℕ}

/-- The three cells of a plaquette. -/
def cellType : Con L → Fin 3 := Sum.elim (fun _ ↦ 0) fun e ↦ if e.2 then 1 else 2

theorem con_ext {c c' : Con L} (h : base c = base c') (h' : cellType c = cellType c') : c = c' := by
  rcases c with p | ⟨p, _ | _⟩ <;> rcases c' with p' | ⟨p', _ | _⟩ <;>
    simp_all [base, cellType]

/-- Two plaquettes with a common vertex. -/
theorem exists_offset_of_corner {p p' v : ZMod L × ZMod L} (h : v ∈ corners p)
    (h' : v ∈ corners p') : ∃ d : Fin 3 × Fin 3, p' =
      (p.1 + ((d.1 : ℕ) : ZMod L) - 1, p.2 + ((d.2 : ℕ) : ZMod L) - 1) := by
  obtain ⟨i, j, hi, hj, h1, h2⟩ := exists_of_mem_corners h
  obtain ⟨i', j', hi', hj', h1', h2'⟩ := exists_of_mem_corners h'
  refine ⟨(⟨1 + i - i', by omega⟩, ⟨1 + j - j', by omega⟩), Prod.ext ?_ ?_⟩
  · dsimp only
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination h1 - h1'
  · dsimp only
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination h2 - h2'

/-- A bound for the number of elements of a set, if they are determined by a parameter. -/
theorem card_le_of_param {I Y : Type*} [Fintype I] [Fintype Y] {S : Finset I}
    (F : I → Y → Prop) (h : ∀ i ∈ S, ∃ y, F i y) (hF : ∀ i i' y, F i y → F i' y → i = i') :
    #S ≤ Fintype.card Y := by
  classical
  have h1 : ∀ i : S, ∃ y, F i.val y := fun i ↦ h _ i.property
  choose f hf using h1
  have h2 : Injective f := fun i i' hii ↦ Subtype.ext (hF _ _ _ (hf i) (hii ▸ hf i'))
  have h3 := Fintype.card_le_of_injective f h2
  rwa [Fintype.card_coe] at h3

end Count

/-- The neighbours of the cells of the torus. -/
abbrev torusNear (ℓ : ℕ) : Con (2 * ℓ) → Con (2 * ℓ) → Prop :=
  CellNear (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))

open scoped Classical in
theorem card_adj_le {N : ℕ} (c : Con (2 * ℓ) × Fin (N + 1)) :
    #{c' | Adj (torusNear ℓ) c c'} ≤ 81 := by
  refine (card_le_of_param (Y := (Fin 3 × Fin 3) × Fin 3 × Fin 3) (fun c' y ↦
    base c'.1 = ((base c.1).1 + ((y.1.1 : ℕ) : ZMod (2 * ℓ)) - 1,
      (base c.1).2 + ((y.1.2 : ℕ) : ZMod (2 * ℓ)) - 1) ∧ cellType c'.1 = y.2.1 ∧
        (c'.2 : ℕ) + 1 = c.2 + y.2.2) (fun c' hc' ↦ ?_) fun c₁ c₂ y h₁ h₂ ↦ ?_).trans
          (by simp)
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hc').2
    obtain ⟨d, hd⟩ := exists_offset_of_corner (mem_corners_of_cellsAt h1)
      (mem_corners_of_cellsAt h2)
    exact ⟨(d, cellType c'.1, ⟨(c'.2 : ℕ) + 1 - c.2, by omega⟩), hd, rfl, by dsimp only; omega⟩
  · exact Prod.ext (con_ext (h₁.1.trans h₂.1.symm) (h₁.2.1.trans h₂.2.1.symm))
      (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega))

/-- A box is near a cell. -/
def CellSite {M₀ : ℕ} (c : Con (2 * ℓ) × Fin (M₀ + 1 + 1)) (i : Site 1 ℓ M₀) : Prop :=
  (∃ v ∈ corners i.2.1, v ∈ corners (base c.1)) ∧ 2 * (c.2 : ℕ) ≤ i.2.2 + 2 ∧
    (i.2.2 : ℕ) ≤ 2 * c.2 + 3

open scoped Classical in
theorem card_cellSite_le {M₀ : ℕ} (c : Con (2 * ℓ) × Fin (M₀ + 1 + 1)) :
    #{i : Site 1 ℓ M₀ | CellSite c i} + 1 ≤ 109 := by
  refine Nat.succ_le_succ ((card_le_of_param (Y := Fin 2 × (Fin 3 × Fin 3) × Fin 6) (fun i y ↦
    i.1 = y.1 ∧ i.2.1 = ((base c.1).1 + ((y.2.1.1 : ℕ) : ZMod (2 * ℓ)) - 1,
      (base c.1).2 + ((y.2.1.2 : ℕ) : ZMod (2 * ℓ)) - 1) ∧
        (i.2.2 : ℕ) + 2 = 2 * c.2 + y.2.2) (fun i hi ↦ ?_) fun i₁ i₂ y h₁ h₂ ↦ ?_).trans
          (by simp))
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hi).2
    obtain ⟨d, hd⟩ := exists_offset_of_corner h2 h1
    exact ⟨(i.1, d, ⟨(i.2.2 : ℕ) + 2 - 2 * c.2, by omega⟩), rfl, hd, by dsimp only; omega⟩
  · exact Prod.ext (h₁.1.trans h₂.1.symm) (Prod.ext (h₁.2.1.trans h₂.2.1.symm)
      (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega)))

open scoped Classical in
theorem card_siteCell_le {M₀ : ℕ} (i : Site 1 ℓ M₀) :
    #{c : Con (2 * ℓ) × Fin (M₀ + 1 + 1) | CellSite c i} ≤ 81 := by
  refine (card_le_of_param (Y := (Fin 3 × Fin 3) × Fin 3 × Fin 3) (fun c y ↦
    base c.1 = (i.2.1.1 + ((y.1.1 : ℕ) : ZMod (2 * ℓ)) - 1,
      i.2.1.2 + ((y.1.2 : ℕ) : ZMod (2 * ℓ)) - 1) ∧ cellType c.1 = y.2.1 ∧
        (c.2 : ℕ) + 1 = (i.2.2 : ℕ) / 2 + y.2.2) (fun c hc ↦ ?_)
          fun c₁ c₂ y h₁ h₂ ↦ ?_).trans (by simp)
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hc).2
    obtain ⟨d, hd⟩ := exists_offset_of_corner h1 h2
    exact ⟨(d, cellType c.1, ⟨(c.2 : ℕ) + 1 - (i.2.2 : ℕ) / 2, by omega⟩), hd, rfl,
      by dsimp only; omega⟩
  · exact Prod.ext (con_ext (h₁.1.trans h₂.1.symm) (h₁.2.1.trans h₂.2.1.symm))
      (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega))

/-! ### The weight of the paths -/

/-- The cells of two copies that are good, of any kind. -/
abbrev torusGood {M₀ r : ℕ} (x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) :
    Con (2 * ℓ) × Fin (M₀ + 1 + 1) → Prop :=
  EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral (fun _ ↦ True) x

/-- All copies are valid. -/
def AllValid {M₀ r : ℕ} (x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) : Prop :=
  ∀ k, Valid (gaugeLines G (squareTorus (2 * ℓ)))
    (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) (x k)

open scoped Classical in
/-- **The weight of the histories in which the last slabs are reached with few good cells.** -/
theorem sum_within_le {M₀ r : ℕ} (hr : 0 < r)
    {W : (Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) → ℝ} (hW : ∀ x, 0 ≤ W x) {Z v : ℝ}
    (hZ : 0 ≤ Z) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hbad : ∀ A : Finset (Site 1 ℓ M₀),
      (∑ x, if ∀ j ∈ A, IsOffAt (fun _ ↦ True) x j then W x else 0) ≤ Z * v ^ (81 * #A)) (k : ℕ) :
    (∑ x, if AllValid x ∧ ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
        Within (torusNear ℓ) (torusGood x) k c then W x else 0) ≤
      (Fintype.card (Con (2 * ℓ)) * 109 : ℕ) * ((81 * 109 : ℕ) : ℝ) ^ M₀ * (Z * v ^ (M₀ - k)) := by
  have h1 := ChainCount.sum_paths_le (I := Con (2 * ℓ) × Fin (M₀ + 1 + 1)) (J := Site 1 ℓ M₀)
    (R := Adj (torusNear ℓ)) (Near := CellSite) (Δ := 81) (D := 109) (μ := 81) hW
    (bad := IsOffAt fun _ ↦ True) (good := fun x c ↦ torusGood x c ∨ ¬ AllValid x)
    (fun x c hc ↦ by
      push Not at hc
      obtain ⟨a, p, n, h2, h3, h4, h5, h6⟩ := exists_off hr hc.2 hc.1
      exact ⟨(a, p, ⟨n, by omega⟩), ⟨h2, h3, h4⟩, h6⟩) hZ hv hv1 hbad card_adj_le card_cellSite_le
      card_siteCell_le {c | (c.2 : ℕ) = 0} M₀ k
  refine le_trans (sum_le_sum fun x _ ↦ ?_) (h1.trans ?_)
  · by_cases h : AllValid x ∧ ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
        Within (torusNear ℓ) (torusGood x) k c
    · rw [ite_eq_left h]
      obtain ⟨hval, c, hc, hw⟩ := h
      obtain ⟨γ, h2, h3, h4, h5⟩ := ChainCount.exists_path_of_within
        (fun _ _ ↦ CellNear.symm) hw hc
      have h7 : #{i | torusGood x (γ i) ∨ ¬ AllValid x} ≤ k + 1 := by
        refine le_trans (card_le_card fun i hi ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) h5
        exact (mem_filter.1 hi).2.resolve_right fun h7 ↦ h7 hval
      rw [ite_eq_left ⟨γ, mem_filter.2 ⟨mem_univ _, h2⟩, h3, h4, by convert h7⟩]
    · rw [ite_eq_right h]
      split_ifs
      · exact hW x
      · exact le_rfl
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    have h2 : #{c : Con (2 * ℓ) × Fin (M₀ + 1 + 1) | (c.2 : ℕ) = 0} ≤ Fintype.card (Con (2 * ℓ)) :=
      card_le_of_param (fun c p ↦ c = (p, 0)) (fun c hc ↦ ⟨c.1, Prod.ext rfl
        (Fin.ext (mem_filter.1 hc).2)⟩) fun _ _ _ h h' ↦ h.trans h'.symm
    exact_mod_cast Nat.mul_le_mul_right 109 h2

end LGT.MatterCells

end
