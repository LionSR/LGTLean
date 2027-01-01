/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeCircuit
import LGTLean.Net.Routing.Parallel
import LGTLean.Net.Routing.Near

/-!
# The two endpoint updates off the tree

Each nontree register receives the gauge action in two passes. The
fixed gauge at the root needs no control wire. In each pass, distinct
links with the same direction have distinct controls.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- Pairs of links with base points at most `t` apart. -/
def near (t : ℕ) (e f : ℰ) := (linkGeometry L).dist e f ≤ t

open scoped Classical in
def treeSet (L : ℕ) [NeZero L] : Finset (TorusLink L L) :=
  univ.filter fun e ↦ e ∈ squareTorusTreeLinks

@[simp] theorem mem_treeSet {e : ℰ} : e ∈ treeSet L ↔ e ∈ squareTorusTreeLinks := by
  simp [treeSet]

theorem treeSet_card (L : ℕ) [NeZero L] : (treeSet L).card = L ^ 2 - 1 := by
  have he : treeSet L = ((univ : Finset (ZMod L × ZMod L)).erase 0).image parent := by
    ext e
    rw [mem_treeSet, mem_image]
    constructor
    · intro h
      exact ⟨_, mem_erase.2 ⟨(tree_step h).1, mem_univ _⟩, (tree_step h).2.1⟩
    rintro ⟨v, hv, rfl⟩
    exact parent_mem (mem_erase.1 hv).1
  rw [he, card_image_of_injective _ (Function.LeftInverse.injective parent_dst),
    card_erase_of_mem (mem_univ _)]
  simp [sq]

theorem outside_card (L : ℕ) [NeZero L] : (treeSet L)ᶜ.card = L ^ 2 + 1 := by
  rw [card_compl, treeSet_card]
  have : 0 < L ^ 2 := pow_pos (NeZero.pos _) _
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, TorusLink]
  rw [← sq]
  omega

/-- The left or right end of the gauge action. -/
def endpoint (b : Bool) (e : ℰ) := if b then (squareTorus L).dst e else (squareTorus L).src e

omit [NeZero L] in
theorem end_inj {b : Bool} {e f : ℰ} (h : e.2.toNat = f.2.toNat)
    (he : endpoint b e = endpoint b f) : e = f := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases f with ⟨⟨z, w⟩, c⟩
  cases b <;> cases d <;> cases c <;> simp_all [endpoint, Bool.toNat]

def endReads (b : Bool) (e : ℰ) := insert e (control (endpoint b e))

omit [NeZero L] in
theorem mem_endReads {b : Bool} {e f : ℰ} (h : f ∈ endReads b e) : f ∈ reads e := by
  cases b <;> simp [endReads, endpoint, mem_reads] at * <;> tauto

/-- Extend the one-sided transformation by identity on the whole tree. -/
def half (b : Bool) (x : ℰ → G) (e : ℰ) : G :=
  if e ∈ treeSet L then x e else if b then x e * (gauges x (endpoint b e))⁻¹
    else gauges x (endpoint b e) * x e

theorem half_gauges (x : ℰ → G) (b : Bool) : gauges (half b x) = gauges x := by
  funext v
  apply gauges_congr
  intro e he
  obtain ⟨hv, rfl⟩ := mem_control.1 he
  exact ite_eq_left (mem_treeSet.2 (parent_mem hv))

theorem half_reads (b : Bool) : Reads (half (L := L) (G := G) b) (endReads b) := by
  refine ⟨fun _ ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  have he : gauges x (endpoint b e) = gauges y (endpoint b e) :=
    gauges_congr fun _ hi ↦ h _ (mem_insert_of_mem hi)
  rw [half, half, he, h _ (mem_insert_self ..)]

theorem half_triangular (b : Bool) : Triangular (half (L := L) (G := G) b) order := by
  intro e x y h he
  by_cases ht : e ∈ treeSet L
  · simpa only [half, ht, ↓reduceIte] using he
  have hv : gauges x (endpoint b e) = gauges y (endpoint b e) := by
    apply gauges_congr
    intro u hu
    obtain ⟨hne, rfl⟩ := mem_control.1 hu
    apply h
    rw [order_parent hne, order, ite_eq_right (mt mem_treeSet.2 ht)]
    exact level_lt _
  cases b <;> simpa only [half, ht, hv, Bool.false_eq_true, ↓reduceIte,
    mul_left_inj, mul_right_inj] using he

theorem halves (x : ℰ → G) (e : ℰ) :
    half true (half false x) e = if e ∈ treeSet L then x e else unpack x e := by
  by_cases ht : e ∈ treeSet L
  · simp only [half, ht, ↓reduceIte]
  rw [half, ite_eq_right ht, ite_eq_left rfl, half_gauges]
  simp [half, ht, unpack, gaugeAct, background, mt mem_treeSet.2 ht, endpoint]

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
