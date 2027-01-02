/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusConnectivity

/-!
# Two disjoint simultaneous spanning trees with a prescribed hole

Given any permutation of the rows into columns and one distinguished
row, choose one outgoing link per vertex except at the distinguished
matching point. The complementary choices give a second tree. All
statements include the tori of side lengths one and two.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

variable (σ : Equiv.Perm (ZMod L)) (t : ZMod L)

/-- Pick one outgoing link at every site other than `(σ t, t)`.
At the matching points switch direction. -/
def weave (b : Bool) : Finset ℰ :=
  (univ.erase (σ t, t)).image fun v ↦ (v, if v.1 = σ v.2 then !b else b)

theorem mem_weave (x y : ZMod L) (d b : Bool) :
    ((x, y), d) ∈ weave σ t b ↔
      (x, y) ≠ (σ t, t) ∧ (if x = σ y then !b else b) = d := by
  simp [weave, Prod.ext_iff]

theorem weave_size (b : Bool) : (weave σ t b).card + 1 = L ^ 2 := by
  have hi : Function.Injective (fun v : 𝒱 ↦ (v, if v.1 = σ v.2 then !b else b)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [weave, card_image_of_injective _ hi, card_erase_add_one (mem_univ _),
    card_univ, Fintype.card_prod, ZMod.card, sq]

theorem weave_disjoint : Disjoint (weave σ t false) (weave σ t true) := by
  rw [disjoint_left]
  rintro ⟨⟨x, y⟩, d⟩ h k
  rw [mem_weave] at h k
  have he := h.2.trans k.2.symm
  split_ifs at he
  contradiction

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

/-- Both choices are spanning trees simultaneously in the primal and dual graphs. -/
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
