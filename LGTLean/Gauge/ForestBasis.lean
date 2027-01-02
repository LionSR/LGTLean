/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestGradient
import Mathlib.Data.Finset.Max

/-!
# A maximal forest in a set of links

Every finite set `D` of links of a lattice with finitely many vertices contains a forest `F`
(`ForestOn`, `LGTLean/Gauge/ForestLeaf.lean`) such that every function on the vertices with values
in a set of two elements that is constant along the links of `F` is constant along the links of `D`;
that is, `F` has the same connected components as `D`. One takes a maximal forest in `D`. If a
function constant along `F` took different values at the ends of a link `e` of `D`, the set
`F ∪ {e}` would again be a forest. Loops and parallel links are allowed in `D`.

## Main results

* `LGT.Lattice.ForestOn.insert_of_split`, `LGT.Lattice.forest_basis`.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E A : Type*} [DecidableEq V] [DecidableEq E] [Fintype A]
  {Λ : Lattice V E} {D S : Finset E} {e : E}

variable [Finite V]

omit [DecidableEq V] in
/-- Let `p` be a function on the vertices that is constant along the links of the forest `D` and
takes different values at the ends of `e`. Then `D ∪ {e}` is a forest. -/
theorem ForestOn.insert_of_split (h : Λ.ForestOn D)
    {I : Type*} (p : V → I) (he : p (Λ.src e) ≠ p (Λ.dst e))
    (hp : ∀ i ∈ D, p (Λ.src i) = p (Λ.dst i)) : Λ.ForestOn (insert e D) := by
  classical
  let G := Multiplicative (ZMod 2)
  let : Fintype G := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  rw [forestOn_iff_gradient G] at h ⊢
  intro y
  obtain ⟨k, hk⟩ := h y
  let c := (k (Λ.src e))⁻¹ * y e * k (Λ.dst e)
  refine ⟨fun v ↦ k v * (if p v = p (Λ.src e) then c else 1), fun i hi ↦ ?_⟩
  rcases mem_insert.1 hi with rfl | hi
  · simp [Ne.symm he, c, mul_assoc]
  dsimp only
  rw [hp i hi, mul_inv_rev, ← mul_assoc, mul_assoc (k _), mul_inv_cancel, mul_one]
  exact hk i hi

omit [DecidableEq V] in
/-- Every finite set `D` of links contains a forest `F` such that every two-valued function on the
vertices that is constant along the links of `F` is constant along the links of `D`. -/
theorem forest_basis (Λ : Lattice V E) (D : Finset E) :
    ∃ F ⊆ D, Λ.ForestOn F ∧
      ∀ p : V → Bool, (∀ e ∈ F, p (Λ.src e) = p (Λ.dst e)) →
        ∀ e ∈ D, p (Λ.src e) = p (Λ.dst e) := by
  classical
  have h0 : Λ.ForestOn ∅ := forestOn_iff_card.2 (by simp)
  obtain ⟨F, hf, hm⟩ := exists_max_image (D.powerset.filter Λ.ForestOn) card
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), h0⟩⟩
  obtain ⟨ht, h⟩ := mem_filter.1 hf
  have hs := mem_powerset.1 ht
  refine ⟨F, hs, h, fun p hp e he ↦ ?_⟩
  by_contra hn
  have hu := hm (insert e F) (mem_filter.2 ⟨mem_powerset.2 (insert_subset he hs),
    h.insert_of_split p hn hp⟩)
  rw [card_insert_of_notMem (fun hh ↦ hn (hp _ hh))] at hu
  omega

end LGT.Lattice

end
