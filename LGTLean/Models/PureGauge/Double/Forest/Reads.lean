/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Unpack
import LGTLean.Net.Routing.Parallel

/-!
# Ordering the in-place gauge transformation

All dependencies of a register go to forest registers. For a forest
edge the right endpoint is strictly nearer its root in the order.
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

variable {S : Finset ((ZMod L × ZMod L) × Bool)} {b c : Bool} {e f z : (ZMod L × ZMod L) × Bool}

/-- Orientation slice of a link set. -/
def dirs (S : Finset ℰ) (c : Bool) := S.filter fun e ↦ e.2 = c

omit [NeZero L] in
theorem dir_union (S : Finset ℰ) : dirs S false ∪ dirs S true = S := by
  ext e
  cases he : e.2 <;> simp [dirs, he]

omit [NeZero L] in
theorem dir_card (S : Finset ℰ) : (dirs S false).card + (dirs S true).card = S.card := by
  have hd : Disjoint (dirs S false) (dirs S true) := by
    refine disjoint_left.2 fun e he he' ↦ ?_
    exact Bool.noConfusion ((mem_filter.1 he).2.symm.trans (mem_filter.1 he').2)
  rw [← card_union_of_disjoint hd, dir_union]

def priority (r : ℕ) (e : ℰ) := if e ∈ forest L r then 2 * L - level e.1 else 2 * L + 1

theorem earlier (hr : 0 < r) (h : b = true ∨ e ∉ forest L r)
    (hf : f ∈ useAt r (endpoint b e)) : priority r f < priority r e := by
  rw [priority, ite_eq_left (useAt_sub r _ hf), priority]
  split
  next he =>
    obtain rfl := h.resolve_right (not_not.2 he)
    rw [(mem_useAt.1 hf).2]
    change 2 * L - level ((squareTorus L).dst e) < _
    have := level_lt ((squareTorus L).dst e)
    have := level_inc hr he
    omega
  omega

theorem reversible (hr : 0 < r) (b : Bool) :
    Triangular (push (L := L) (G := G) r b) (priority r) := by
  intro e x y h he
  have hs (hc : b = true ∨ e ∉ forest L r) :
      key r x (endpoint b e) = key r y (endpoint b e) :=
    key_congr fun _ hf ↦ h _ (earlier hr hc hf)
  cases b
  · by_cases ht : e ∈ forest L r
    · simpa [push, ht] using he
    have hk : key r x e.1 = key r y e.1 := hs (.inr ht)
    simpa [push, ht, hk] using he
  have hk : key r x ((squareTorus L).dst e) = key r y ((squareTorus L).dst e) := hs (.inl rfl)
  simpa [push, hk] using he

theorem deps_dist (hf : f ∈ deps r b e) : (linkGeometry L).dist e f ≤ 1 := by
  rcases mem_insert.1 hf with rfl | h
  · rw [(linkGeometry L).refl]
    decide
  rw [(mem_useAt.1 h).2, (linkGeometry L).symm]
  cases b
  · exact ((linkGeometry L).refl e).trans_le (by decide)
  exact unit_step e

/-- If two updates share only a control, their centers coincide. -/
theorem centers (he : z ∈ deps r b e) (hf : z ∈ deps r b f) :
    endpoint b e = endpoint b f ∨ e ∈ useAt r (endpoint b f) ∨ f ∈ useAt r (endpoint b e) := by
  rcases mem_insert.1 he with rfl | h <;> rcases mem_insert.1 hf with rfl | h'
  · exact .inl rfl
  · exact .inr (.inl h')
  · exact .inr (.inr h)
  exact .inl (reg_inj ((mem_useAt.1 h).2.symm.trans (mem_useAt.1 h').2))

theorem outside {v : 𝒱} (he : e ∈ (forest L r)ᶜ) (hf : e ∈ useAt r v) : False :=
  (mem_compl.1 he) (useAt_sub r v hf)

theorem outside_split (r : ℕ) (b : Bool) :
    write (push (L := L) (G := G) r b) (forest L r)ᶜ =
      write (push r b) (dirs (forest L r)ᶜ true) ∘ write (push r b) (dirs (forest L r)ᶜ false) := by
  conv_lhs => rw [← dir_union (forest L r)ᶜ]
  apply (push_reads r b).write_union
  intro e he
  refine disjoint_left.2 fun f hf hf' ↦ ?_
  rcases mem_insert.1 hf with rfl | h
  · exact Bool.noConfusion ((mem_filter.1 hf').2.symm.trans (mem_filter.1 he).2)
  exact outside (mem_filter.1 hf').1 h

theorem tree_split (r : ℕ) :
    write (push (L := L) (G := G) r true) (forest L r) =
      write (push r true) (dirs (forest L r) true) ∘
        write (push r true) (dirs (forest L r) false) := by
  conv_lhs => rw [← dir_union (forest L r)]
  apply (push_reads r true).write_union
  rintro ⟨⟨x, y⟩, c⟩ he
  obtain ⟨hc, rfl⟩ := mem_filter.1 he
  refine disjoint_left.2 fun f hf hf' ↦ ?_
  have hd := (mem_filter.1 hf').2
  rcases mem_insert.1 hf with rfl | h
  · exact Bool.noConfusion hd
  simp [endpoint, (mem_useAt.1 h).2, reg, (vertical.1 hc).1] at hd

end LGT.QuantumDouble.Forest

end
