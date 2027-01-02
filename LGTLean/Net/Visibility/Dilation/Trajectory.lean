/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import QICLean.Circuit.Compile.Dilation

/-!
# Forward light cones along one branch of a circuit

A circuit geometry `Γ` on the sites `V` is a family of cells on which gates act, each with a cost.
A circuit of Kraus gates (`Circuit Γ KrausGate X Z`) is a sequence of layers in which the basis
labels at the sites may change from layer to layer, and in which a layer may depend on the
outcomes of the previous ones. A branch `p : c.Index` fixes all outcomes. The forward light cone
`forward c p S` of a set `S` of input sites follows the layers of this branch in the order in
which they act; each layer adds its cells that meet the set reached so far. The depth counts the
layers with a gate of positive cost, along the deepest branch.

* If `a ≥ 1`, every cell has at most `a` sites and the cells of cost zero at most one (`Fan Γ a`),
  then the cone of `S` has at most `a ^ c.depth * |S|` sites.
* If every cell has diameter at most `t` and the cells of cost zero have diameter zero
  (`RangeBound Γ g t`), then the cone of a site `y` lies in the ball of radius `t * c.depth` about
  `y`.

## Main definitions

* `ManyBody.Visibility.Dilation.forward`: the forward light cone along a branch.

## Main results

* `ManyBody.Visibility.Dilation.forward_source`: the cone of a set is covered by the cones of its
  sites.
* `ManyBody.Visibility.Dilation.forward_size`, `ManyBody.Visibility.Dilation.forward_range`: the
  two bounds.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y Z : V → Type} {S R : Finset V} {x y : V}
  {a t m : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

open Circuit

/-- The forward light cone of a set of input sites along the branch `p` of a circuit. The layers
are followed in the order in which they act, and each adds its cells that meet the set reached so
far. -/
def forward : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) → c.Index → Finset V → Finset V
  | _, _, done _, _, S => S
  | _, _, step l k, p, S => forward (k p.1) p.2 (l.lightCone S)

omit [Fintype V] in
/-- The forward light cone is monotone in the set of input sites. -/
theorem forward_mono : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ {S R : Finset V}, S ⊆ R → forward c p S ⊆ forward c p R
  | _, _, done _, _, _, _, h => h
  | _, _, step l k, p, _, _, h => forward_mono (k p.1) p.2 (l.lightCone_mono h)

omit [Fintype V] in
/-- A site in the forward light cone of `S` lies in the forward light cone of some single site
`y ∈ S`. -/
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

/-- If `a ≥ 1`, all cells have at most `a` sites and the cells of cost zero at most one, the forward
light cone of `S` has at most `a ^ c.depth * |S|` sites. -/
theorem forward_size (h : Fan Γ a) : {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    (p : c.Index) → ∀ S : Finset V, (forward c p S).card ≤ a ^ c.depth * S.card
  | _, _, done _, _, S => by
    change S.card ≤ a ^ 0 * S.card
    rw [pow_zero, one_mul]
  | _, _, step l k, p, S => by
    refine (forward_size h (k p.1) p.2 _).trans ((Nat.mul_le_mul_left _ (h.layer l S)).trans ?_)
    rw [← mul_assoc, ← pow_add, add_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.pos (depth_le l k p.1))

/-- If all cells have diameter at most `t` and the cells of cost zero diameter zero, then every
site in the forward light cone of `y` is at distance at most `t * c.depth` from `y`. -/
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
