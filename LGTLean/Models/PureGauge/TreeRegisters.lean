/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleGeneral
import LGTLean.Net.ReversibleUpdate

/-!
# The square torus in tree registers

Use the existing spanning tree of the quantum double. The incoming link of each nonroot
vertex stores a gauge variable. The remaining links store an arbitrary configuration in
tree gauge. Turning these variables back into links is triangular, even for nonabelian
groups. Every partial simultaneous update is reversible.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- Incoming tree edge for each nonroot vertex. The value at the origin is unused. -/
def parent (v : 𝒱) : ℰ :=
  if v.1 = 0 then ((0, v.2 - 1), true) else ((v.1 - 1, v.2), false)

omit [NeZero L] in
theorem parent_dst (v : 𝒱) : (squareTorus L).dst (parent v) = v := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0 <;> simp [parent, hx]

omit [NeZero L] in
theorem parent_mem {v : 𝒱} (hv : v ≠ 0) : parent v ∈ squareTorusTreeLinks := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy ↦ hv (Prod.ext hx hy)
    simp [parent, squareTorusTreeLinks, hx, hy]
  · simp [parent, squareTorusTreeLinks, hx]

/-- The number of steps to the root, independent of the choice of representatives
of the field on the links. -/
def level (v : 𝒱) := v.1.val + v.2.val

theorem tree_step {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    (squareTorus L).dst e ≠ 0 ∧ parent ((squareTorus L).dst e) = e ∧
      level ((squareTorus L).src e) < level ((squareTorus L).dst e) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  change (d = false ∧ x + 1 ≠ 0) ∨ (d = true ∧ x = 0 ∧ y + 1 ≠ 0) at he
  rcases he with ⟨rfl, hx⟩ | ⟨rfl, rfl, hy⟩
  · change x + 1 ≠ 0 at hx
    refine ⟨fun h ↦ hx (congrArg Prod.fst h), ?_, ?_⟩
    · simp [parent, hx]
    · simp [level, val_add_one_of_ne_zero hx]
  · change y + 1 ≠ 0 at hy
    refine ⟨fun h ↦ hy (congrArg Prod.snd h), ?_, ?_⟩
    · simp [parent]
    · simp [level, val_add_one_of_ne_zero hy]

open scoped Classical in
/-- Tree registers precede all other registers in the triangular order. -/
def order (e : ℰ) := if e ∈ squareTorusTreeLinks then level ((squareTorus L).dst e) else 2 * L

theorem level_lt (v : 𝒱) : level v < 2 * L := by
  have := v.1.val_lt
  have := v.2.val_lt
  unfold level
  omega

omit [NeZero L] in
theorem order_parent {v : 𝒱} (hv : v ≠ 0) : order (parent v) = level v := by
  rw [order, ite_eq_left (parent_mem hv), parent_dst]

/-- At a nonroot vertex we read one register. At the root none is needed. -/
def control (v : 𝒱) : Finset ℰ := if v = 0 then ∅ else {parent v}

omit [NeZero L] in
theorem mem_control {e : ℰ} {v : 𝒱} : e ∈ control v ↔ v ≠ 0 ∧ e = parent v := by
  by_cases h : v = 0 <;> simp [control, h]

/-- All inputs of a single link output. -/
def reads (e : ℰ) : Finset ℰ :=
  insert e (control ((squareTorus L).src e) ∪ control ((squareTorus L).dst e))

omit [NeZero L] in
theorem mem_reads {e f : ℰ} :
    f ∈ reads e ↔ f = e ∨
      f ∈ control ((squareTorus L).src e) ∨ f ∈ control ((squareTorus L).dst e) := by
  simp [reads]

variable {G : Type} [Group G]

/-- Read the vertex gauge, fixed to the identity at the origin. -/
def gauges (y : ℰ → G) (v : 𝒱) : G := if v = 0 then 1 else y (parent v)

open scoped Classical in
/-- Read the links in tree gauge. This simply clears the tree registers. -/
def background (y : ℰ → G) (e : ℰ) : G := if e ∈ squareTorusTreeLinks then 1 else y e

/-- Ungauge the packed coordinates, retaining all degrees of freedom. -/
def unpack (y : ℰ → G) : ℰ → G := gaugeAct (Λ := squareTorus L) (gauges y) (background y)

theorem gauges_dst (y : ℰ → G) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    gauges y ((squareTorus L).dst e) = y e := by
  simp only [gauges, (tree_step he).1, ↓reduceIte, (tree_step he).2.1]

omit [NeZero L] in
theorem gauges_congr {v : 𝒱} {x y : ℰ → G} (h : ∀ u ∈ control v, x u = y u) :
    gauges x v = gauges y v := by
  by_cases hv : v = 0
  · simp [hv, gauges]
  · simpa [gauges, hv] using h _ (mem_control.2 ⟨hv, rfl⟩)

omit [NeZero L] in
theorem unpack_reads : Reads (unpack (L := L) (G := G)) reads := by
  refine ⟨fun v ↦ mem_reads.2 (Or.inl rfl), fun e x y h ↦ ?_⟩
  have hs : gauges x ((squareTorus L).src e) = gauges y ((squareTorus L).src e) :=
    gauges_congr fun u hu ↦ h u (mem_reads.2 (.inr (.inl hu)))
  have ht : gauges x ((squareTorus L).dst e) = gauges y ((squareTorus L).dst e) :=
    gauges_congr fun u hu ↦ h u (mem_reads.2 (.inr (.inr hu)))
  simp only [unpack, gaugeAct, hs, ht, background, h e (mem_reads.2 (.inl rfl))]

theorem triangular : Triangular (unpack (L := L) (G := G)) order := by
  intro e x y h he
  have hv (v : 𝒱) (hlt : level v < order e) : gauges x v = gauges y v := by
    apply gauges_congr
    intro u hu
    obtain ⟨hne, rfl⟩ := mem_control.1 hu
    exact h _ ((order_parent hne).trans_lt hlt)
  by_cases hm : e ∈ squareTorusTreeLinks
  · have hr : order e = level ((squareTorus L).dst e) := by simp [order, hm]
    have h1 := hv ((squareTorus L).src e) ((tree_step hm).2.2.trans_eq hr.symm)
    simpa only [unpack, gaugeAct, h1, gauges_dst _ hm, background, hm, ↓reduceIte,
      mul_one, mul_right_inj, _root_.inv_inj] using he
  · have hr : order e = 2 * L := by simp [order, hm]
    have h1 (v) := hv v ((level_lt v).trans_eq hr.symm)
    simpa only [unpack, gaugeAct, h1, background, hm, ↓reduceIte, mul_left_inj, mul_right_inj]
      using he

end LGT.QuantumDouble.TreeRegisters

end
