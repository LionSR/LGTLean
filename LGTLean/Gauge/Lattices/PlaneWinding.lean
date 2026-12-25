/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBoxes

/-!
# Winding numbers in a coordinate plane

Let `μ ≠ ν` be two directions of `ℤ^d`. The projection of a line of links to the plane `(μ, ν)` is
a line of the square lattice, and `LGT.cellWinding μ ν (i, j) l` counts how often it winds around
the cell `[i, i + 1] × [j, j + 1]`. It is defined as the number of steps of `l`, with their signs,
on the links that project to the ray of links in the direction `ν` to the right of the cell; for a
closed line it is the winding number of the projection.

* The winding number of a plaquette around a cell is zero unless the plaquette is parallel to the
  plane and projects onto the cell (`LGT.eq_of_cellWinding_intPlaquetteSteps_ne_zero`).
* The rectangle with `R` steps in the direction `μ` and `S` steps in the direction `ν`
  (`LGT.rectangleSteps`) winds once around each of the `R S` cells in it
  (`LGT.cellWinding_rectangleSteps`).
-/

namespace LGT

variable {d : ℕ}

/-- The link projects to the ray of links in the direction `ν` to the right of the cell `q`. -/
def OnCellRay (μ ν : Fin d) (q : ℤ × ℤ) (e : IntLink d) : Prop :=
  e.2 = ν ∧ e.1 ν = q.2 ∧ q.1 < e.1 μ

instance (μ ν : Fin d) (q : ℤ × ℤ) (e : IntLink d) : Decidable (OnCellRay μ ν q e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The winding number of a line around a cell** of the plane `(μ, ν)`: the number of its steps,
with their signs, on the links of the ray. -/
def cellWinding (μ ν : Fin d) (q : ℤ × ℤ) (l : List (IntLink d × Bool)) : ℤ :=
  (l.map fun t ↦ if OnCellRay μ ν q t.1 then if t.2 then -1 else 1 else 0).sum

variable {μ ν : Fin d}

theorem cellWinding_append (q : ℤ × ℤ) (l l' : List (IntLink d × Bool)) :
    cellWinding μ ν q (l ++ l') = cellWinding μ ν q l + cellWinding μ ν q l' := by
  rw [cellWinding, List.map_append, List.sum_append, cellWinding, cellWinding]

/-- **A plaquette winds only around the cell onto which it projects.** -/
theorem eq_of_cellWinding_intPlaquetteSteps_ne_zero (hμν : μ ≠ ν) {q : ℤ × ℤ} {y : Fin d → ℤ}
    {κ κ' : Fin d} (hκ : κ ≠ κ') (h : cellWinding μ ν q (intPlaquetteSteps y κ κ') ≠ 0) :
    (κ = μ ∧ κ' = ν ∨ κ = ν ∧ κ' = μ) ∧ q = (y μ, y ν) := by
  obtain ⟨i, j⟩ := q
  simp only [cellWinding, intPlaquetteSteps, OnCellRay, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Pi.add_apply, Pi.single_apply, Bool.false_eq_true, ite_false, ite_true] at h
  rw [Prod.mk.injEq]
  by_cases h1 : κ = ν
  · subst h1
    by_cases h2 : κ' = μ
    · subst h2
      refine ⟨.inr ⟨rfl, rfl⟩, ?_⟩
      simp only [hμν, hμν.symm, true_and, false_and, ite_true, ite_false] at h
      split_ifs at h <;> omega
    · simp only [Ne.symm h2, hκ, hκ.symm, hμν, true_and, false_and, ite_true, ite_false, add_zero,
        zero_add] at h
      split_ifs at h <;> omega
  · by_cases h2 : κ' = ν
    · subst h2
      by_cases h3 : κ = μ
      · subst h3
        refine ⟨.inl ⟨rfl, rfl⟩, ?_⟩
        simp only [hμν, hμν.symm, true_and, false_and, ite_true, ite_false] at h
        split_ifs at h <;> omega
      · simp only [Ne.symm h3, hκ, hκ.symm, hμν, true_and, false_and, ite_true, ite_false, add_zero,
          zero_add] at h
        split_ifs at h <;> omega
    · simp [h1, h2] at h

/-! ### Rectangles -/

/-- **The steps of the rectangle** with the corner `y`: `R` steps along `μ` and `S` along `ν`, then
back. -/
def rectangleSteps (y : Fin d → ℤ) (μ ν : Fin d) (R S : ℕ) : List (IntLink d × Bool) :=
  (List.range R).map (fun r : ℕ ↦ ((y + Pi.single μ (r : ℤ), μ), false)) ++
  (List.range S).map (fun s : ℕ ↦ ((y + Pi.single μ (R : ℤ) + Pi.single ν (s : ℤ), ν), false)) ++
  ((List.range R).map fun r : ℕ ↦
    ((y + Pi.single ν (S : ℤ) + Pi.single μ (r : ℤ), μ), true)).reverse ++
  ((List.range S).map fun s : ℕ ↦ ((y + Pi.single ν (s : ℤ), ν), true)).reverse

/-- The rectangle with sides one is the plaquette. -/
theorem rectangleSteps_one_one (y : Fin d → ℤ) (μ ν : Fin d) :
    rectangleSteps y μ ν 1 1 = intPlaquetteSteps y μ ν := by
  simp [rectangleSteps, intPlaquetteSteps]

theorem length_rectangleSteps (y : Fin d → ℤ) (μ ν : Fin d) (R S : ℕ) :
    (rectangleSteps y μ ν R S).length = 2 * (R + S) := by
  simp only [rectangleSteps, List.length_append, List.length_reverse, List.length_map,
    List.length_range]
  ring

variable (μ ν) in
/-- The cells of the plane in the rectangle. -/
def rectangleCells (y : Fin d → ℤ) (R S : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (y μ) (y μ + R) ×ˢ Finset.Ico (y ν) (y ν + S)

theorem card_rectangleCells (y : Fin d → ℤ) (R S : ℕ) :
    (rectangleCells μ ν y R S).card = R * S := by
  simp [rectangleCells]

/-- **The rectangle winds once around every cell in it.** -/
theorem cellWinding_rectangleSteps (hμν : μ ≠ ν) {y : Fin d → ℤ} {R S : ℕ} {q : ℤ × ℤ}
    (hq : q ∈ rectangleCells μ ν y R S) : cellWinding μ ν q (rectangleSteps y μ ν R S) = 1 := by
  obtain ⟨i, j⟩ := q
  simp only [rectangleCells, Finset.mem_product, Finset.mem_Ico] at hq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hμ : ∀ (l : List ℕ) (f : ℕ → Fin d → ℤ) (r : Bool),
      cellWinding μ ν (i, j) (l.map fun k ↦ ((f k, μ), r)) = 0 := fun l f r ↦ by
    rw [cellWinding, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right fun h ↦ hμν h.1
  have hrev : ∀ l : List (IntLink d × Bool),
      cellWinding μ ν (i, j) l.reverse = cellWinding μ ν (i, j) l := fun l ↦ by
    rw [cellWinding, List.map_reverse, List.sum_reverse, cellWinding]
  rw [rectangleSteps, cellWinding_append, cellWinding_append, cellWinding_append, hrev, hrev, hμ,
    hμ, zero_add, add_zero]
  have h5 : cellWinding μ ν (i, j) ((List.range S).map fun s : ℕ ↦
      ((y + Pi.single ν (s : ℤ), ν), true)) = 0 := by
    rw [cellWinding, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    refine ite_eq_right fun h ↦ ?_
    have h6 := h.2.2
    simp only [Pi.add_apply, Pi.single_eq_of_ne hμν, add_zero] at h6
    omega
  rw [h5, add_zero, cellWinding, List.map_map]
  have h7 : ∀ s ∈ List.range S, ((fun t : IntLink d × Bool ↦
      if OnCellRay μ ν (i, j) t.1 then if t.2 then (-1 : ℤ) else 1 else 0) ∘ fun s : ℕ ↦
        ((y + Pi.single μ (R : ℤ) + Pi.single ν (s : ℤ), ν), false)) s =
      if s = (j - y ν).toNat then 1 else 0 := fun s _ ↦ by
    simp only [Function.comp_apply, OnCellRay, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hμν, Pi.single_eq_of_ne hμν.symm, add_zero, true_and, Bool.false_eq_true,
      ite_false]
    congr 1
    exact propext (by omega)
  have h8 : ((List.range S).map fun s ↦ if s = (j - y ν).toNat then (1 : ℤ) else 0).sum =
      ∑ s ∈ Finset.range S, if s = (j - y ν).toNat then (1 : ℤ) else 0 := rfl
  rw [List.map_congr_left h7, h8, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

end LGT
