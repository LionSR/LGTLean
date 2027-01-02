/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.ManyBody.Sites.Lattice.RectangleColumns

/-!
# A rectangle of the square lattice is a connected graph

The graph has as vertices the points of an `L × L` square in `ℤ²` (`rectangularDomain L L`), and
as edges the pairs of points at distance one (`planeDomainGraph`). This file proves that it is
connected, and so is the part of it in any rectangle `Q`. The second statement is formulated for
properties `P` of the vertices: if `P u ↔ P v` for all adjacent `u`, `v` in `Q`, then `P` holds
for all vertices in `Q` or for none.

*Idea of the proof.* Two vertices of the intersection of the square with `Q` are joined by a
horizontal and a vertical segment in it.

## Main results

* `LGT.PlanarLinks.iff_of_mem_rect`, `LGT.PlanarLinks.preconnected_rectangularDomain`
-/

open ManyBody

namespace LGT

namespace PlanarLinks

variable {L : ℕ}

/-- **The part of the square lattice in a rectangle `Q` is connected**: if `P u ↔ P v` for any two
adjacent vertices `u`, `v` of the `L × L` square that lie in `Q`, then `P u ↔ P v` for any two
vertices of the square in `Q`. -/
theorem iff_of_mem_rect {P : ↥(rectangularDomain L L) → Prop} {Q : IntRect}
    (h : ∀ u v, (planeDomainGraph (rectangularDomain L L)).Adj u v → u.val ∈ Q.toFinset →
      v.val ∈ Q.toFinset → (P u ↔ P v))
    {u v : ↥(rectangularDomain L L)} (hu : u.val ∈ Q.toFinset) (hv : v.val ∈ Q.toFinset) :
    P u ↔ P v := by
  -- horizontal and vertical segments
  have hx : ∀ k : ℕ, ∀ u v : ↥(rectangularDomain L L), u.val ∈ Q.toFinset → v.val ∈ Q.toFinset →
      v.val.1 = u.val.1 + k → v.val.2 = u.val.2 → (P u ↔ P v) := fun k ↦ by
    induction k with
    | zero =>
      intro u v _ _ h1 h2
      rw [show u = v from Subtype.ext (Prod.ext (by simpa using h1.symm) h2.symm)]
    | succ k ih =>
      intro u v hu hv h1 h2
      have hu1 := mem_rectangularDomain.1 u.property
      have hv1 := mem_rectangularDomain.1 v.property
      rw [IntRect.mem_toFinset] at hu hv
      push_cast at h1
      set w : ↥(rectangularDomain L L) := ⟨(u.val.1 + k, u.val.2), mem_rectangularDomain.2
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      have hw : w.val ∈ Q.toFinset := by
        rw [IntRect.mem_toFinset]; simp only [w]; omega
      refine (ih u w (IntRect.mem_toFinset.2 hu) hw rfl rfl).trans
        (h w v ?_ hw (IntRect.mem_toFinset.2 hv))
      simp only [planeDomainGraph, w]
      omega
  have hy : ∀ k : ℕ, ∀ u v : ↥(rectangularDomain L L), u.val ∈ Q.toFinset → v.val ∈ Q.toFinset →
      v.val.2 = u.val.2 + k → v.val.1 = u.val.1 → (P u ↔ P v) := fun k ↦ by
    induction k with
    | zero =>
      intro u v _ _ h1 h2
      rw [show u = v from Subtype.ext (Prod.ext h2.symm (by simpa using h1.symm))]
    | succ k ih =>
      intro u v hu hv h1 h2
      have hu1 := mem_rectangularDomain.1 u.property
      have hv1 := mem_rectangularDomain.1 v.property
      rw [IntRect.mem_toFinset] at hu hv
      push_cast at h1
      set w : ↥(rectangularDomain L L) := ⟨(u.val.1, u.val.2 + k), mem_rectangularDomain.2
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      have hw : w.val ∈ Q.toFinset := by
        rw [IntRect.mem_toFinset]; simp only [w]; omega
      refine (ih u w (IntRect.mem_toFinset.2 hu) hw rfl rfl).trans
        (h w v ?_ hw (IntRect.mem_toFinset.2 hv))
      simp only [planeDomainGraph, w]
      omega
  -- the corner
  have hu1 := mem_rectangularDomain.1 u.property
  have hv1 := mem_rectangularDomain.1 v.property
  have hu2 := IntRect.mem_toFinset.1 hu
  have hv2 := IntRect.mem_toFinset.1 hv
  set w : ↥(rectangularDomain L L) := ⟨(v.val.1, u.val.2), mem_rectangularDomain.2
    ⟨hv1.1, hv1.2.1, hu1.2.2.1, hu1.2.2.2⟩⟩
  have hw : w.val ∈ Q.toFinset := by
    rw [IntRect.mem_toFinset]; simp only [w]; omega
  have h1 : P u ↔ P w := by
    rcases le_total u.val.1 v.val.1 with hle | hle
    · exact hx (v.val.1 - u.val.1).toNat u w hu hw (by simp only [w]; omega) rfl
    · exact (hx (u.val.1 - v.val.1).toNat w u hw hu (by simp only [w]; omega) rfl).symm
  refine h1.trans ?_
  rcases le_total u.val.2 v.val.2 with hle | hle
  · exact hy (v.val.2 - u.val.2).toNat w v hw hv (by simp only [w]; omega) rfl
  · exact (hy (u.val.2 - v.val.2).toNat v w hv hw (by simp only [w]; omega) rfl).symm

/-- **The graph of the `L × L` square is connected**, or empty for `L = 0`. -/
theorem preconnected_rectangularDomain (L : ℕ) :
    (planeDomainGraph (rectangularDomain L L)).Preconnected := by
  intro u v
  have hmem (u : ↥(rectangularDomain L L)) :
      u.val ∈ (⟨0, L, 0, L, by omega, by omega⟩ : IntRect).toFinset := by
    have := mem_rectangularDomain.1 u.property
    rw [IntRect.mem_toFinset]
    simp only
    omega
  exact (iff_of_mem_rect (P := fun w ↦ (planeDomainGraph (rectangularDomain L L)).Reachable u w)
    (fun a b hab _ _ ↦ ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩)
    (hmem u) (hmem v)).1 (SimpleGraph.Reachable.refl u)

end PlanarLinks

end LGT
