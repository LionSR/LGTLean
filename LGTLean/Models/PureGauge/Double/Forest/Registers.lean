/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Intervals
import LGTLean.Models.PureGauge.Double.Endpoints

/-!
# A gauge forest with one pinned vertex per rectangle

A vertex points to the right until it reaches the last column of
its rectangle, then up to the root. Store the vertex variable on
its outgoing edge. This puts a control at distance at most one
from every register that will need it.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

instance (r : ℕ) (x : ZMod L) : Decidable (tip r x) := by unfold tip; infer_instance

/-- The root set includes one vertex in a possible singleton tile. -/
def roots (L r : ℕ) [NeZero L] : Finset (ZMod L × ZMod L) :=
  univ.filter fun v ↦ tip r v.1 ∧ tip r v.2

@[simp] theorem mem_roots {v : 𝒱} : v ∈ roots L r ↔ tip r v.1 ∧ tip r v.2 := by
  simp [roots]

theorem roots_card (hr : 0 < r) : (roots L r).card = chunks L r ^ 2 := by
  let f (i : Fin (chunks L r) × Fin (chunks L r)) :=
    (point L r i.1 0, point L r i.2 0)
  have hi : Function.LeftInverse (fun v ↦ (bucket r v.1, bucket r v.2)) f := by
    intro i
    simp [f, bucket_point hr]
  have he : roots L r = univ.image f := by
    ext v
    rw [mem_roots, mem_image]
    constructor
    · exact fun h ↦ ⟨_, mem_univ (bucket r v.1, bucket r v.2), Prod.ext h.1.symm h.2.symm⟩
    rintro ⟨i, -, rfl⟩
    exact ⟨(tip_point hr (Nat.zero_le _)).2 rfl, (tip_point hr (Nat.zero_le _)).2 rfl⟩
  rw [he, card_image_of_injective _ hi.injective]
  simp [sq]

/-- The register assigned to a root is a placeholder and carries no gauge. -/
def reg (r : ℕ) (v : 𝒱) : ℰ := (v, decide (tip r v.1))

theorem reg_inj : Function.Injective (reg (L := L) r) := fun _ _ h ↦ congrArg Prod.fst h

/-- Active gauge registers. -/
def forest (L r : ℕ) [NeZero L] : Finset ((ZMod L × ZMod L) × Bool) :=
  (roots L r)ᶜ.image (reg r)

theorem mem_forest {e : ℰ} : e ∈ forest L r ↔ e.1 ∉ roots L r ∧ reg r e.1 = e := by
  rw [forest, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mem_compl.1 hv, rfl⟩
  exact fun h ↦ ⟨_, mem_compl.2 h.1, h.2⟩

@[simp] theorem reg_mem {v : 𝒱} : reg r v ∈ forest L r ↔ v ∉ roots L r := by
  rw [mem_forest]
  exact and_iff_left rfl

theorem forest_card (L r : ℕ) [NeZero L] :
    (forest L r).card + (roots L r).card = L ^ 2 := by
  rw [forest, card_image_of_injective _ reg_inj, card_compl_add_card]
  simp [sq]

theorem forest_compl (L r : ℕ) [NeZero L] :
    (forest L r)ᶜ.card = L ^ 2 + (roots L r).card := by
  have := forest_card L r
  rw [card_compl]
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, ← sq]
  omega

theorem horizontal {x y : ZMod L} :
    ((x, y), false) ∈ forest L r ↔ ¬ tip r x := by
  simp only [mem_forest, mem_roots, reg, Prod.mk.injEq, decide_eq_false_iff_not]
  tauto

theorem vertical {x y : ZMod L} :
    ((x, y), true) ∈ forest L r ↔ tip r x ∧ ¬ tip r y := by
  simp only [mem_forest, mem_roots, reg, Prod.mk.injEq, decide_eq_true_eq]
  tauto

theorem level_inc (hr : 0 < r) {e : ℰ} (he : e ∈ forest L r) :
    level e.1 < level ((squareTorus L).dst e) := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b
  · simp [level, (interior hr (horizontal.1 he)).1]
  · simp [level, (interior hr (vertical.1 he).2).1]

end LGT.QuantumDouble.Forest

end
