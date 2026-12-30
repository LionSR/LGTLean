/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Costed

/-!
# Localized reversible computations

Track support as well as work and depth. Locality is checked directly
on the classical function. Once certified it passes to the adjoint
without any further analysis of the inverse map.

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

omit [∀ v, Nonempty (X v)] in
theorem Implements.support {U : Matrix (Config X) (Config X) ℂ}
    (he : Implements U F) (hu : U ∈ unitaryGroup _ ℂ)
    (hfix : ∀ v ∉ S, ∀ x, F x v = x v)
    (hloc : ∀ v ∈ S, ∀ x y : Config X, (∀ u ∈ S, x u = y u) → F x v = F y v) :
    U ∈ supportedOperators X S := by
  let e : Equiv.Perm (Config X) := Equiv.ofBijective F (he.bijective hu)
  have ho : Uᴴ = e.permMatrix ℂ := Matrix.ext_of_mulVec_single fun a ↦
    (he _).trans (permMatrix_mulVec e).symm
  have hh := star_mem (perm_supported e S hfix hloc)
  rwa [← ho, star_eq_conjTranspose, conjTranspose_conjTranspose] at hh

/-- One unitary does the computation, with the stated support and resources. -/
def Localized (Γ : QuantumCircuit.Geometry V) (S : Finset V) (d n : ℕ)
    (F : Config X → Config X) :=
  ∃ c : UnitaryCircuit Γ X, c.depth ≤ d ∧ c.gateCount ≤ n ∧
    c.op ∈ supportedOperators X S ∧ Implements c.op F

omit [∀ v, Nonempty (X v)] in
theorem Costed.localize (h : Costed Γ d n F)
    (hfix : ∀ v ∉ S, ∀ x, F x v = x v)
    (hloc : ∀ v ∈ S, ∀ x y : Config X, (∀ u ∈ S, x u = y u) → F x v = F y v) :
    Localized Γ S d n F := by
  obtain ⟨c, hd, hw, he⟩ := h
  exact ⟨c, hd, hw, he.support c.op_mem_unitaryGroup hfix hloc, he⟩

omit [∀ v, Nonempty (X v)] in
theorem Localized.then_do (h : Localized Γ S d n F) (h' : Localized Γ S k m H) :
    Localized Γ S (d + k) (n + m) (H ∘ F) := by
  obtain ⟨a, ha, ga, sa, ea⟩ := h
  obtain ⟨b, hb, gb, sb, eb⟩ := h'
  refine ⟨a.comp b, ?_, ?_, ?_⟩
  · rw [depth_comp]
    exact Nat.add_le_add ha hb
  · rw [gateCount_comp]
    exact Nat.add_le_add ga gb
  rw [op_comp]
  exact ⟨mul_mem sb sa, eb.mul ea⟩

omit [∀ v, Nonempty (X v)] in
theorem Localized.inverse (h : Localized Γ S d n F) :
    ∃ H, Localized Γ S d n H ∧ Function.LeftInverse H F := by
  obtain ⟨c, hd, hn, hs, hc⟩ := h
  let e : Equiv.Perm (Config X) := Equiv.ofBijective F (hc.bijective c.op_mem_unitaryGroup)
  refine ⟨e.symm, ⟨c.adjoint, (depth_adjoint _).trans_le hd,
    (gateCount_adjoint _).trans_le hn, ?_⟩, e.left_inv⟩
  rw [op_adjoint]
  exact ⟨star_mem hs, hc.adjoint c.op_mem_unitaryGroup e.left_inv⟩

end ManyBody.Reversible

end
