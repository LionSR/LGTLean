/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import QICLean.Circuit.Compile.Dilation

/-!
# Forward cones through changing wire alphabets

Follow a single trajectory of a circuit. The resulting geometric
bound will be used for the unique trajectory of a unitary dilation.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y Z : V → Type} {S R : Finset V} {x y : V}
  {a t m : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

open Circuit

/-- Forward cone along a particular branch. -/
def forward : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) → c.Index → Finset V → Finset V
  | _, _, done _, _, S => S
  | _, _, step l k, p, S => forward (k p.1) p.2 (l.lightCone S)

omit [Fintype V] in
theorem forward_mono : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ {S R : Finset V}, S ⊆ R → forward c p S ⊆ forward c p R
  | _, _, done _, _, _, _, h => h
  | _, _, step l k, p, _, _, h => forward_mono (k p.1) p.2 (l.lightCone_mono h)

omit [Fintype V] in
theorem forward_source : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ {S : Finset V}, x ∈ forward c p S → ∃ y ∈ S, x ∈ forward c p {y}
  | _, _, done _, _, _, h => ⟨x, h, mem_singleton_self _⟩
  | _, _, step l k, p, _, h => by
    obtain ⟨y, hy, hx⟩ := forward_source (k p.1) p.2 h
    obtain ⟨z, hz, he⟩ := layer_source l hy
    exact ⟨z, hz, forward_mono _ _ (singleton_subset_iff.2 he) hx⟩

private theorem depth_le [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (l : Layer Γ KrausGate X Y)
    (k : l.Index → Circuit Γ KrausGate Y Z) (i : l.Index) :
    l.depth + (k i).depth ≤ (step l k).depth :=
  Nat.add_le_add_left (le_sup (f := fun j ↦ (k j).depth) (mem_univ i)) _

theorem forward_size (h : Fan Γ a) : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ S : Finset V, (forward c p S).card ≤ a ^ c.depth * S.card
  | _, _, done _, _, S => by
    change S.card ≤ a ^ 0 * S.card
    rw [pow_zero, one_mul]
  | _, _, step l k, p, S => by
    refine (forward_size h (k p.1) p.2 _).trans ((Nat.mul_le_mul_left _ (h.layer l S)).trans ?_)
    rw [← mul_assoc, ← pow_add, add_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.pos (depth_le l k p.1))

theorem forward_range (h : RangeBound Γ g t) :
    {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ {x y}, x ∈ forward c p {y} → g.dist y x ≤ t * c.depth
  | _, _, done _, _, x, y, hx => by
    rw [forward, mem_singleton] at hx
    rw [hx, g.refl]
    exact Nat.zero_le _
  | _, _, step l k, p, x, y, hx => by
    obtain ⟨z, hz, he⟩ := forward_source (k p.1) p.2 hx
    refine ((g.triangle y z x).trans (Nat.add_le_add (h.step l hz)
      (forward_range h (k p.1) p.2 he))).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (depth_le l k p.1)

end ManyBody.Visibility.Dilation

end
