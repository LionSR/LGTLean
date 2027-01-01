/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Circuit.Model.Unitary

/-!
# Propagation by individual sites

For a fixed list of layers we can bound the whole light cone by
growing one cone per source. No assumption on the number of outcomes
in a gate is needed for this geometric calculation.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y : V → Type} {R S : Finset V} {x y : V}

local notation "𝓛" => Layer Γ KrausGate X X

def cone : List 𝓛 → Finset V → Finset V
  | [], S => S
  | l :: ls, S => l.lightCone (cone ls S)

omit [Fintype V] in
theorem layer_source (l : Layer Γ KrausGate X Y) (h : x ∈ l.lightCone S) :
    ∃ y ∈ S, x ∈ l.lightCone {y} := by
  rcases mem_union.1 h with hx | hx
  · exact ⟨x, hx, mem_union.2 (.inl (mem_singleton_self _))⟩
  obtain ⟨b, hb, he⟩ := mem_biUnion.1 hx
  obtain ⟨hb, y, hy⟩ := mem_filter.1 hb
  obtain ⟨h1, h2⟩ := mem_inter.1 hy
  exact ⟨y, h2, mem_union.2 (.inr (mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb, y,
    mem_inter.2 ⟨h1, mem_singleton_self _⟩⟩, he⟩))⟩

omit [Fintype V] in
theorem cone_source (ls : List 𝓛) (h : x ∈ cone ls S) :
    ∃ y ∈ S, x ∈ cone ls {y} := by
  induction ls generalizing x with
  | nil => exact ⟨x, h, mem_singleton_self _⟩
  | cons l ls ih =>
    obtain ⟨y, hy, hx⟩ := layer_source l h
    obtain ⟨z, hz, he⟩ := ih hy
    exact ⟨z, hz, l.lightCone_mono (singleton_subset_iff.2 he) hx⟩

omit [Fintype V] in
theorem cone_disjoint (ls : List 𝓛) (h : ∀ x ∈ S, Disjoint (cone ls {x}) R) :
    Disjoint (cone ls S) R := by
  refine disjoint_left.2 fun x hx hr ↦ ?_
  obtain ⟨y, hy, he⟩ := cone_source ls hx
  exact disjoint_left.1 (h _ hy) he hr

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem lightCone_subset (ls : List 𝓛) (S : Finset V) :
    (Circuit.seq ls).lightCone S ⊆ cone ls S := by
  induction ls with
  | nil => exact Subset.refl _
  | cons l ls ih =>
    rw [Circuit.seq, Circuit.lightCone, cone]
    exact l.lightCone_mono (Finset.sup_le fun _ _ ↦ ih)

theorem propagate (c : UnitaryCircuit Γ X)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X S) :
    c.op * O * c.opᴴ ∈ supportedOperators X (cone c.adjoint.layers S) := by
  have h := c.adjoint.conjTranspose_mul_mul_mem_supportedOperators_lightCone hO
  rw [UnitaryCircuit.op_adjoint, conjTranspose_conjTranspose] at h
  exact supportedOperators_mono (lightCone_subset _ _) h

end ManyBody.Visibility

end
