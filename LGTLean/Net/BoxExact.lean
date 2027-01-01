/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells
import LGTLean.Net.DualClusters

/-!
# Exactness of the box

The hypothesis `LGT.SpinClusters.IsExact` of `LGTLean/Net/DualClusters.lean` for the box, with free
links and relative to the surface.

* `LGT.CubicCells.isExact_box`: the plaquettes of the box, the dual graph with the cubes and the
  exterior.
* `LGT.CubicCells.boundary_eq_zero_iff_of_inner`: a set of plaquettes without boundary at the links
  that are not in the surface is, at the plaquettes that are not in the surface, the surface of a
  set of cubes.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Linking

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ}

/-- **The closed surfaces of the box are the cuts of its dual graph.** -/
theorem isExact_box (n : Fin 3 → ℕ) :
    SpinClusters.IsExact (fun p : BoxPlaq n ↦ boxSet n (.inl p)) plaqSrc plaqDst := fun f ↦ by
  rw [← boxBoundary_eq_chainBoundary, ← LinearMap.mem_ker, ker_boxBoundary, LinearMap.mem_range]
  refine exists_congr fun g ↦ ⟨fun h p ↦ ?_, fun h ↦ funext fun p ↦ ?_⟩
  · rw [← h, diff_apply, CharTwo.sub_eq_add, add_comm]
  · rw [h, diff_apply, CharTwo.sub_eq_add, add_comm]

/-- The links of a plaquette in the surface are in the surface. -/
theorem isBoundary_of_mem_boxSet {p : BoxPlaq n} (hp : IsBoundaryPlaq p) {l : BoxLink n}
    (hl : l ∈ boxSet n (.inl p)) : IsBoundary l := by
  obtain ⟨h1, h2, -⟩ := fin_ne p.val.2
  have hp : (p.val.1 p.val.2 : ℕ) = 0 ∨ (p.val.1 p.val.2 : ℕ) = n p.val.2 := hp
  have hl : l ∈ ({plaqLinkA p, plaqLinkB p, plaqLinkC p, plaqLinkD p} : Finset (BoxLink n)) := hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨p.val.2, h1.symm, hp⟩
  · refine ⟨p.val.2, h2.symm, ?_⟩
    simpa only [plaqLinkB, boxShift, Function.update_of_ne h1.symm] using hp
  · refine ⟨p.val.2, h1.symm, ?_⟩
    simpa only [plaqLinkC, boxShift, Function.update_of_ne h2.symm] using hp
  · exact ⟨p.val.2, h2.symm, hp⟩

/-- **Exactness relative to the surface.** The function `g` may be chosen with the value zero at the
exterior. -/
theorem boundary_eq_zero_iff_of_inner (f : BoxPlaq n → ZMod 2) :
    (∀ l, ¬IsBoundary l → chainBoundary (fun p ↦ boxSet n (.inl p)) f l = 0) ↔
      ∃ g : Option (BoxCube n) → ZMod 2, g none = 0 ∧
        ∀ p, ¬IsBoundaryPlaq p → f p = g (plaqSrc p) + g (plaqDst p) := by
  constructor
  · intro h
    obtain ⟨g, hg0, -, hg⟩ := exists_cubes_eq (lo := 0) (hi := n) (fun _ ↦ le_rfl) (S := f)
      fun l hl ↦ h l fun ⟨j, hj, hj'⟩ ↦ by
        have h1 := hl.2 j hj
        rw [Pi.zero_apply] at h1
        omega
    refine ⟨g, hg0, fun p hp ↦ ?_⟩
    have h4 := interior_of_not_isBoundaryPlaq hp
    rw [hg p ⟨fun j ↦ ⟨Nat.zero_le _, ?_⟩, (h4 _).1 rfl, (h4 _).2⟩, diff_apply,
      CharTwo.sub_eq_add, add_comm]
    have := (h4 j).2
    split_ifs <;> omega
  · rintro ⟨g, -, hg⟩ l hl
    have h1 : boxBoundary n (diff plaqSrc plaqDst g) = 0 :=
      LinearMap.mem_ker.1 (ker_boxBoundary (n := n) ▸ ⟨g, rfl⟩)
    have h2 : boxBoundary n f l = boxBoundary n (f - diff plaqSrc plaqDst g) l := by
      rw [map_sub, h1, sub_zero]
    rw [← boxBoundary_eq_chainBoundary, h2, boxBoundary_apply]
    refine sum_eq_zero fun p _ ↦ ?_
    by_cases hp : IsBoundaryPlaq p
    · rw [indicatorTwo, ite_eq_right fun h ↦ hl (isBoundary_of_mem_boxSet hp h), mul_zero]
    · rw [Pi.sub_apply, hg p hp, diff_apply, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
        add_comm (g (plaqDst p)), CharTwo.add_self_eq_zero, zero_mul]

end LGT.CubicCells
