/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeChains
import LGTLean.Net.LayerPaths
import LGTLean.Net.LayerSums

/-!
# Paths with few good cells, in every dimension

Two copies of the histories of events of the theory in two fields on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`,
with `M₀ + 2` slabs. Cells of both kinds may be good. The cells are the plaquettes and links in the
slabs, and the boxes are the cubes in the half slabs of both copies.

* `LGT.Hypercubic.card_adj_le`, `LGT.Hypercubic.card_cellSite_le`,
  `LGT.Hypercubic.card_siteCell_le`: the numbers of the neighbours of a cell, of the boxes near a
  cell, and of the cells near a box are bounded by numbers that depend on `d` only.
* `LGT.Hypercubic.sum_within_le`: **the weight of the histories in which a cell of the last two
  slabs is reached with at most `k` good cells**, if each box that is off costs `v ^ cellDegree d`.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory Surface MatterVariables ReflectedCells ChainCount

variable {G : Type*} [Group G] {d ℓ : ℕ} [NeZero ℓ]

/-! ### Numbers of neighbours -/

/-- The type of a cell: the directions of a plaquette, or of a link. -/
def cellType : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d → Plane d ⊕ Fin d := Sum.map Prod.snd Prod.snd

omit [NeZero ℓ] in
theorem cell_ext {c c' : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d} (h : cubeOf c = cubeOf c')
    (h' : cellType c = cellType c') : c = c' := by
  rcases c with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases c' with ⟨p', q'⟩ | ⟨p', q'⟩ <;>
    simp_all [cubeOf, cellType]

omit [NeZero ℓ] in
/-- Two cubes with a common vertex. -/
theorem exists_offset_of_vertexIn {b b' v : Fin d → ZMod (2 * ℓ)} (h : VertexIn b v)
    (h' : VertexIn b' v) :
    ∃ f : Fin d → Fin 3, ∀ k, b' k + 1 = b k + ((f k : ℕ) : ZMod (2 * ℓ)) := by
  have hnear : ∀ {x y : ZMod (2 * ℓ)}, Near x y → ∃ i : ℕ, i ≤ 1 ∧ y = x + i := fun h ↦ by
    rcases h with rfl | rfl
    exacts [⟨0, by omega, by simp⟩, ⟨1, le_rfl, by simp⟩]
  have key : ∀ k, ∃ f : Fin 3, b' k + 1 = b k + ((f : ℕ) : ZMod (2 * ℓ)) := fun k ↦ by
    obtain ⟨i, l, e⟩ := hnear (h k)
    obtain ⟨i', l', e'⟩ := hnear (h' k)
    refine ⟨⟨1 + i - i', by omega⟩, ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination e - e'
  choose f hf using key
  exact ⟨f, hf⟩

/-- The neighbours of the cells of the torus. -/
abbrev cubeNear (d ℓ : ℕ) [NeZero ℓ] :
    Square (2 * ℓ) d ⊕ Link (2 * ℓ) d → Square (2 * ℓ) d ⊕ Link (2 * ℓ) d → Prop :=
  CellNear (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)

/-- A bound for the number of the neighbours of a cell, and of the cells near a box. -/
def cellDegree (d : ℕ) : ℕ := Fintype.card ((Fin d → Fin 3) × (Plane d ⊕ Fin d) × Fin 3)

/-- A bound for the number of the boxes near a cell, and one more. -/
def boxDegree (d : ℕ) : ℕ := Fintype.card (Fin 2 × (Fin d → Fin 3) × Fin 6) + 1

open scoped Classical in
theorem card_adj_le {N : ℕ} (c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (N + 1)) :
    #{c' | Adj (cubeNear d ℓ) c c'} ≤ cellDegree d := by
  refine card_le_of_param (Y := (Fin d → Fin 3) × (Plane d ⊕ Fin d) × Fin 3) (fun c' y ↦
    (∀ k, cubeOf c'.1 k + 1 = cubeOf c.1 k + ((y.1 k : ℕ) : ZMod (2 * ℓ))) ∧
      cellType c'.1 = y.2.1 ∧ (c'.2 : ℕ) + 1 = c.2 + y.2.2) (fun c' hc' ↦ ?_) fun c₁ c₂ y h₁ h₂ ↦ ?_
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hc').2
    obtain ⟨f, hf⟩ := exists_offset_of_vertexIn (vertexIn_cubeOf h1) (vertexIn_cubeOf h2)
    exact ⟨(f, cellType c'.1, ⟨(c'.2 : ℕ) + 1 - c.2, by omega⟩), hf, rfl, by dsimp only; omega⟩
  · exact Prod.ext (cell_ext (funext fun k ↦ add_right_cancel ((h₁.1 k).trans (h₂.1 k).symm))
      (h₁.2.1.trans h₂.2.1.symm)) (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega))

/-- A box is near a cell. -/
def CellSite {M₀ : ℕ} (c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1))
    (i : Site 1 d ℓ M₀) : Prop :=
  (∃ v, VertexIn i.2.1 v ∧ VertexIn (cubeOf c.1) v) ∧ 2 * (c.2 : ℕ) ≤ i.2.2 + 2 ∧
    (i.2.2 : ℕ) ≤ 2 * c.2 + 3

open scoped Classical in
theorem card_cellSite_le {M₀ : ℕ} (c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1)) :
    #{i : Site 1 d ℓ M₀ | CellSite c i} + 1 ≤ boxDegree d := by
  refine Nat.succ_le_succ (card_le_of_param (Y := Fin 2 × (Fin d → Fin 3) × Fin 6) (fun i y ↦
    i.1 = y.1 ∧ (∀ k, i.2.1 k + 1 = cubeOf c.1 k + ((y.2.1 k : ℕ) : ZMod (2 * ℓ))) ∧
      (i.2.2 : ℕ) + 2 = 2 * c.2 + y.2.2) (fun i hi ↦ ?_) fun i₁ i₂ y h₁ h₂ ↦ ?_)
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hi).2
    obtain ⟨f, hf⟩ := exists_offset_of_vertexIn h2 h1
    exact ⟨(i.1, f, ⟨(i.2.2 : ℕ) + 2 - 2 * c.2, by omega⟩), rfl, hf, by dsimp only; omega⟩
  · exact Prod.ext (h₁.1.trans h₂.1.symm) (Prod.ext
      (funext fun k ↦ add_right_cancel ((h₁.2.1 k).trans (h₂.2.1 k).symm))
        (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega)))

open scoped Classical in
theorem card_siteCell_le {M₀ : ℕ} (i : Site 1 d ℓ M₀) :
    #{c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1) | CellSite c i} ≤
      cellDegree d := by
  refine card_le_of_param (Y := (Fin d → Fin 3) × (Plane d ⊕ Fin d) × Fin 3) (fun c y ↦
    (∀ k, cubeOf c.1 k + 1 = i.2.1 k + ((y.1 k : ℕ) : ZMod (2 * ℓ))) ∧ cellType c.1 = y.2.1 ∧
      (c.2 : ℕ) + 1 = (i.2.2 : ℕ) / 2 + y.2.2) (fun c hc ↦ ?_) fun c₁ c₂ y h₁ h₂ ↦ ?_
  · obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := (mem_filter.1 hc).2
    obtain ⟨f, hf⟩ := exists_offset_of_vertexIn h1 h2
    exact ⟨(f, cellType c.1, ⟨(c.2 : ℕ) + 1 - (i.2.2 : ℕ) / 2, by omega⟩), hf, rfl,
      by dsimp only; omega⟩
  · exact Prod.ext (cell_ext (funext fun k ↦ add_right_cancel ((h₁.1 k).trans (h₂.1 k).symm))
      (h₁.2.1.trans h₂.2.1.symm)) (Fin.ext (by have := h₁.2.2; have := h₂.2.2; omega))

/-! ### The weight of the paths -/

/-- The cells of two copies that are good, of any kind. -/
abbrev cubeGood {M₀ r : ℕ} (x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)) :
    (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1) → Prop :=
  EventHistory.IsGoodCell (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d)
    (hypercubicSquares (2 * ℓ) d) linkList_ne_nil) 1 IsNeutral (fun _ ↦ True) x

open scoped Classical in
/-- **The weight of the histories in which the last slabs are reached with few good cells.** -/
theorem sum_within_le [Fintype G] {hd : 2 ≤ d} {M₀ r : ℕ} (hr : 0 < r)
    {W : (Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)) → ℝ} (hW : ∀ x, 0 ≤ W x) {Z v : ℝ}
    (hZ : 0 ≤ Z) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hbad : ∀ A : Finset (Site 1 d ℓ M₀), (∑ x, if ∀ j ∈ A, IsOffAt (fun _ ↦ True) hd x j then W x
      else 0) ≤ Z * v ^ (cellDegree d * #A)) (k : ℕ) :
    (∑ x, if (∀ a, IsValid (x a)) ∧ ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1),
        M₀ ≤ c.2 ∧ Within (cubeNear d ℓ) (cubeGood x) k c then W x else 0) ≤
      (Fintype.card (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) * boxDegree d : ℕ) *
        ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ M₀ * (Z * v ^ (M₀ - k)) := by
  have h1 := ChainCount.sum_paths_le
    (I := (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1)) (J := Site 1 d ℓ M₀)
    (R := Adj (cubeNear d ℓ)) (Near := CellSite) (Δ := cellDegree d) (D := boxDegree d)
    (μ := cellDegree d) hW (bad := IsOffAt (fun _ ↦ True) hd)
    (good := fun x c ↦ cubeGood x c ∨ ¬ ∀ a, IsValid (x a))
    (fun x c hc ↦ by
      rw [not_or, not_not] at hc
      obtain ⟨a, p, n, h2, h3, h4, h5, h6⟩ := exists_off (hd := hd) hr hc.2 hc.1
      exact ⟨(a, p, ⟨n, by omega⟩), ⟨h2, h3, h4⟩, h6⟩) hZ hv hv1 hbad card_adj_le card_cellSite_le
      card_siteCell_le {c | (c.2 : ℕ) = 0} M₀ k
  refine le_trans (sum_le_sum fun x _ ↦ ?_) (h1.trans ?_)
  · by_cases h : (∀ a, IsValid (x a)) ∧
        ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
          Within (cubeNear d ℓ) (cubeGood x) k c
    · rw [ite_eq_left h]
      obtain ⟨hval, c, hc, hw⟩ := h
      obtain ⟨γ, h2, h3, h4, h5⟩ := ChainCount.exists_path_of_within
        (fun _ _ ↦ CellNear.symm) hw hc
      have h7 : #{i | cubeGood x (γ i) ∨ ¬ ∀ a, IsValid (x a)} ≤ k + 1 := by
        refine le_trans (card_le_card fun i hi ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) h5
        exact (mem_filter.1 hi).2.resolve_right fun h7 ↦ h7 hval
      rw [ite_eq_left ⟨γ, mem_filter.2 ⟨mem_univ _, h2⟩, h3, h4, by convert h7⟩]
    · rw [ite_eq_right h]
      split_ifs
      · exact hW x
      · exact le_rfl
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    have h2 : #{c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1) | (c.2 : ℕ) = 0} ≤
        Fintype.card (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) :=
      card_le_of_param (fun c p ↦ c = (p, 0)) (fun c hc ↦ ⟨c.1, Prod.ext rfl
        (Fin.ext (mem_filter.1 hc).2)⟩) fun _ _ _ h h' ↦ h.trans h'.symm
    exact_mod_cast Nat.mul_le_mul_right (boxDegree d) h2

end LGT.Hypercubic

end
