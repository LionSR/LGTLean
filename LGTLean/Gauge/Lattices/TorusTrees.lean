/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusConnectivity

/-!
# Pairs of disjoint sets of links that are spanning trees on the torus and its dual

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, the link
`((x, y), false)` leads to `(x + 1, y)` and the link `((x, y), true)` to `(x, y + 1)`. The dual
lattice `LGT.squareDual L` has the faces as its vertices and the same links, each crossing the link
of the torus.

Let `σ` be a permutation of `ZMod L` and `t` a residue. For a direction `b`, choose at each vertex
`(x, y) ≠ (σ t, t)` one of the two links that start there: the one in the direction `b` if
`x ≠ σ y`, and the one in the other direction if `x = σ y`. The chosen set
`LGT.SquareTorus.weave σ t b` has `L² - 1` links and is a spanning tree both of the torus and of
its dual (`LGT.SquareTorus.TreeCut`). The sets for `b = false` and `b = true` are disjoint and
contain together all links except the two that start at `(σ t, t)`. All statements hold for
`L ≥ 1`.

*Proof.* A set of links with one element less than the number of vertices is a spanning tree if it
is connected. For connectedness, each row minus one step is connected, and so on, by
`LGT.SquareTorus.primal_grid` and `LGT.SquareTorus.dual_grid`.

## Main definitions

* `LGT.SquareTorus.weave` — the chosen set of links.

## Main results

* `LGT.SquareTorus.tree_weave` — it is a spanning tree of the torus and of its dual.
* `LGT.SquareTorus.weave_disjoint`, `LGT.SquareTorus.weave_cover` — the two sets.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

variable (σ : Equiv.Perm (ZMod L)) (t : ZMod L)

/-- One link for each vertex `(x, y) ≠ (σ t, t)`, starting there: in the direction `b` if
`x ≠ σ y`, and in the other direction if `x = σ y`. -/
def weave (b : Bool) : Finset ℰ :=
  (univ.erase (σ t, t)).image fun v ↦ (v, if v.1 = σ v.2 then !b else b)

/-- The link `((x, y), d)` is chosen if and only if `(x, y) ≠ (σ t, t)` and `d` is the direction
assigned to `(x, y)`. -/
theorem mem_weave (x y : ZMod L) (d b : Bool) :
    ((x, y), d) ∈ weave σ t b ↔
      (x, y) ≠ (σ t, t) ∧ (if x = σ y then !b else b) = d := by
  simp [weave, Prod.ext_iff]

/-- The chosen set has `L² - 1` links. -/
theorem weave_size (b : Bool) : (weave σ t b).card + 1 = L ^ 2 := by
  have hi : Function.Injective (fun v : 𝒱 ↦ (v, if v.1 = σ v.2 then !b else b)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [weave, card_image_of_injective _ hi, card_erase_add_one (mem_univ _),
    card_univ, Fintype.card_prod, ZMod.card, sq]

/-- The sets for the two directions are disjoint. -/
theorem weave_disjoint : Disjoint (weave σ t false) (weave σ t true) := by
  rw [disjoint_left]
  rintro ⟨⟨x, y⟩, d⟩ h k
  rw [mem_weave] at h k
  have he := h.2.trans k.2.symm
  split_ifs at he
  contradiction

/-- Each link that does not start at `(σ t, t)` is in one of the two sets. -/
theorem weave_cover {x y : ZMod L} (h : (x, y) ≠ (σ t, t)) (d : Bool) :
    ((x, y), d) ∈ weave σ t false ∪ weave σ t true := by
  rw [mem_union, mem_weave, mem_weave]
  cases d <;> split_ifs <;> simp [h]

private theorem step (b : Bool) (x y : ZMod L) (h : x ≠ σ y) :
    ((x, y), b) ∈ weave σ t b := by
  rw [mem_weave, ite_eq_right h]
  exact ⟨fun he ↦ h (by rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]), rfl⟩

private theorem turn (b : Bool) (y : ZMod L) (h : y ≠ t) :
    ((σ y, y), !b) ∈ weave σ t b := by
  rw [mem_weave]
  exact ⟨fun he ↦ h (Prod.mk.inj he).2, ite_eq_left rfl⟩

/-- **Simultaneous spanning trees.** The chosen set of links is a spanning tree of the torus and,
with the same links, of its dual lattice. -/
theorem tree_weave (b : Bool) : TreeCut (weave σ t b) := by
  have hc : (weave σ t b).card + 1 = Fintype.card 𝒱 := by
    rw [weave_size, Fintype.card_prod, ZMod.card, sq]
  refine ⟨⟨Lattice.forestOn_of_propagate hc (σ t, t) ?_,
    Lattice.forestOn_of_propagate hc (σ t, t) ?_⟩, weave_size σ t b⟩
  · intro P ho hp
    cases b
    · exact primal_grid σ t P ho (fun x y h ↦ hp _ (step σ t false x y h))
        (fun y h ↦ hp _ (turn σ t false y h))
    have ht := primal_grid σ.symm (σ t) (fun v ↦ P (v.2, v.1))
      (by simpa using ho) (fun x y h ↦ hp _ (step σ t true y x
        (fun he ↦ h (by rw [he, Equiv.symm_apply_apply]))))
      (fun y h ↦ by
        obtain ⟨a, rfl⟩ := σ.surjective y
        rw [Equiv.symm_apply_apply]
        exact hp _ (turn σ t true a (fun he ↦ h (congrArg σ he))))
    exact fun ⟨x, y⟩ ↦ ht (y, x)
  intro P ho hp
  cases b
  · exact dual_grid σ t P ho (fun x y h ↦ hp _ (step σ t false x y h))
      (fun y h ↦ hp _ (turn σ t false y h))
  have ht := dual_grid σ.symm (σ t) (fun v ↦ P (v.2, v.1))
    (by simpa using ho) (fun x y h ↦ hp _ (step σ t true y x
      (fun he ↦ h (by rw [he, Equiv.symm_apply_apply]))))
    (fun y h ↦ by
      obtain ⟨a, rfl⟩ := σ.surjective y
      rw [Equiv.symm_apply_apply]
      exact hp _ (turn σ t true a (fun he ↦ h (congrArg σ he))))
  exact fun ⟨x, y⟩ ↦ ht (y, x)

end LGT.SquareTorus

end
