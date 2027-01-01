/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroupDifference
import LGTLean.Models.PureGauge.SeamCoordinates

/-!
# Winding lines as two reversed chains

The corner positions are the untouched first slots. A backward
step on a chain is the original forward step along a seam.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters.Seam

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

def wrap (b : Bool) (j : ℕ) : ℰ :=
  if b then ((-1 - j, -1), true) else ((-1, -1 - j), false)

omit [NeZero L] in
theorem wrap_spec (b : Bool) (j : ℕ) :
    (wrap (L := L) b j).2 = b ∧ normal (wrap (L := L) b j) + 1 = 0 ∧
      along (wrap (L := L) b j) + 1 = -(j : ZMod L) := by
  cases b <;> simp [wrap, normal, along] <;> abel

omit [NeZero L] in
theorem wrap_step (b : Bool) (j : ℕ) :
    step (wrap (L := L) b (j + 1)) = wrap b j := by
  cases b <;> simp [step, wrap] <;> abel

theorem wrap_fit (ht : 2 ^ k ≤ t) : Chain.Fits (wrap (L := L)) (L - 1) k (near t) := by
  apply step_fits ht
  · intro i j u v hu hv he
    have h1 := congrArg Prod.snd he
    rw [(wrap_spec _ _).1, (wrap_spec _ _).1] at h1
    have h2 := congrArg (fun e ↦ along e + 1) he
    rw [(wrap_spec _ _).2.2, (wrap_spec _ _).2.2, neg_inj] at h2
    exact ⟨h1, cast_inj hu hv h2⟩
  intro b j _
  have h : step (wrap (L := L) b (j + 1)) ∈ inputs (wrap b (j + 1)) :=
    mem_insert_of_mem (mem_singleton_self _)
  rw [wrap_step] at h
  exact inputs_dist h

theorem wrap_target {e : ℰ} (h : normal e + 1 = 0 ∧ along e + 1 ≠ 0) :
    ∃ j, j < L - 1 ∧ e = wrap e.2 (j + 1) := by
  let a := -(along e + 1)
  have hn : a.val ≠ 0 := by
    intro he
    have hh := ZMod.natCast_zmod_val a
    rw [he, Nat.cast_zero] at hh
    exact h.2 (neg_eq_zero.1 hh.symm)
  have := a.val_lt
  refine ⟨a.val - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a.val)]
  have hb : -1 - (a.val : ZMod L) = along e := by
    rw [ZMod.natCast_zmod_val]
    unfold a
    abel
  have ha := eq_neg_of_add_eq_zero_left h.1
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d
  · exact Prod.ext (Prod.ext ha hb.symm) rfl
  · exact Prod.ext (Prod.ext hb.symm ha) rfl

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
