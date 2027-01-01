/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReversibleUpdate

/-!
# Time and work of a reversible computation

A cost estimate retains both bounds on one implementation, including
its phase on superpositions.

This belongs with the unitary circuit model and supported gates in QICLean.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : QuantumCircuit.Geometry V}
  {F H : Config X → Config X} {R S T : Finset V} {D : V → Finset V}
  [∀ v, Nonempty (X v)] {P : Finset V → Prop} {rank time : V → ℕ} {d n k m : ℕ}

/-- Simultaneous depth and gate bounds for an exact permutation. -/
def Costed (Γ : QuantumCircuit.Geometry V) (d n : ℕ) (F : Config X → Config X) :=
  ∃ c : UnitaryCircuit Γ X, c.depth ≤ d ∧ c.gateCount ≤ n ∧ Implements c.op F

omit [∀ v, Nonempty (X v)] in
theorem Costed.id : Costed (X := X) Γ 0 0 _root_.id := by
  refine ⟨UnitaryCircuit.id _ _, by simp, by simp, ?_⟩
  rw [op_id]
  exact implements_one

omit [∀ v, Nonempty (X v)] in
theorem Costed.mono (h : Costed Γ d n F) (hd : d ≤ k) (hn : n ≤ m) :
    Costed Γ k m F := by
  obtain ⟨c, hc, hg, he⟩ := h
  exact ⟨c, hc.trans hd, hg.trans hn, he⟩

omit [∀ v, Nonempty (X v)] in
theorem Costed.then_do (h : Costed Γ d n F) (h' : Costed Γ k m H) :
    Costed Γ (d + k) (n + m) (H ∘ F) := by
  obtain ⟨a, ha, ga, ea⟩ := h
  obtain ⟨b, hb, gb, eb⟩ := h'
  refine ⟨a.comp b, ?_, ?_, ?_⟩
  · rw [depth_comp]
    exact Nat.add_le_add ha hb
  · rw [gateCount_comp]
    exact Nat.add_le_add ga gb
  rw [op_comp]
  exact eb.mul ea

omit [∀ v, Nonempty (X v)] in
theorem Costed.reverse (h : Costed Γ d n F) (he : Function.LeftInverse H F) :
    Costed Γ d n H := by
  obtain ⟨c, hd, hn, hc⟩ := h
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hn, ?_⟩
  rw [op_adjoint]
  exact hc.adjoint c.op_mem_unitaryGroup he

end ManyBody.Reversible

end
