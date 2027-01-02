/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Trajectory
import LGTLean.Net.Visibility.Basis

/-!
# Circuits with one unitary Kraus operator per gate

A circuit of Kraus gates may change the basis labels at the sites from layer to layer. Assume that
every gate and every single-site operation is a unitary Kraus family: it consists of a single
matrix `M`, possibly between different label sets, with `Mᴴ M = 1` and `M Mᴴ = 1`. Then the
circuit has one branch, and its matrix `U = c.kraus KrausGate.ev p` on this branch satisfies
`Uᴴ U = 1` and `U Uᴴ = 1`.

If a matrix `O` on the input system acts only on the sites in `S`, then `U O Uᴴ` acts only on the
sites in the forward light cone `forward c p S`, obtained by adding for each layer the cells that
meet the set reached so far.

The second identity and the support statement are proved layer by layer: conjugation by the matrix
of a layer is the dual map of the adjoint layer, which is unital and enlarges supports by the
light cone of the layer.

## Main results

* `ManyBody.Visibility.Dilation.isometry`, `ManyBody.Visibility.Dilation.coisometry`: the two
  identities.
* `ManyBody.Visibility.Dilation.supported`: the support of `U O Uᴴ`.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y Z : V → Type} {S R : Finset V} {x y : V}
  {a t m : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]

open Circuit

private theorem backward {l : Layer Γ KrausGate X Y}
    (h : l.Forall KrausGate.ev KrausFamily.IsUnitary) (i : l.Index)
    (O : Matrix (Config Y) (Config Y) ℂ) :
    l.dual KrausGate.ev O = (l.kraus KrausGate.ev i)ᴴ * O * l.kraus KrausGate.ev i := by
  obtain ⟨u⟩ := Layer.nonempty_unique_index_of_forall_isUnitary h
  rw [Layer.dual_apply']
  exact Fintype.sum_subsingleton _ i

private theorem push {l : Layer Γ KrausGate X Y}
    (h : l.Forall KrausGate.ev KrausFamily.IsUnitary) (i : l.Index)
    (O : Matrix (Config X) (Config X) ℂ) :
    l.adjoint.dual KrausGate.ev O = l.kraus KrausGate.ev i * O * (l.kraus KrausGate.ev i)ᴴ := by
  erw [backward (Layer.forall_isUnitary_adjoint h) i, Layer.kraus_adjoint,
    conjTranspose_conjTranspose]

omit [∀ i, DecidableEq (Z i)] in
/-- If all gates are unitary Kraus families, the matrix `U` of a branch of the circuit satisfies
`Uᴴ U = 1`. -/
theorem isometry (c : Circuit Γ KrausGate X Z)
    (h : c.Forall KrausGate.ev KrausFamily.IsUnitary) (p : c.Index) :
    (c.kraus KrausGate.ev p)ᴴ * c.kraus KrausGate.ev p = 1 := by
  classical
  obtain ⟨u⟩ := nonempty_unique_index KrausGate.ev (h.mono fun _ h ↦ h.1)
  have hh := c.dual_one_of_forall KrausGate.ev (h.mono fun _ h ↦ h.isTP)
  rwa [dual_eq_of_subsingleton _ _ p, Matrix.mul_one] at hh

/-- If all gates are unitary Kraus families, the matrix `U` of a branch of the circuit satisfies
`U Uᴴ = 1`. -/
theorem coisometry : {X Z : V → Type} → [∀ i, Fintype (X i)] → [∀ i, DecidableEq (X i)] →
    [∀ i, DecidableEq (Z i)] → (c : Circuit Γ KrausGate X Z) →
    c.Forall KrausGate.ev KrausFamily.IsUnitary → (p : c.Index) →
    c.kraus KrausGate.ev p * (c.kraus KrausGate.ev p)ᴴ = 1
  | _, _, _, i₂, i₄, done _, _, _ => by
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    simp [kraus]
  | _, _, _, _, _, step l k, h, p => by
    have he := l.adjoint.dual_one KrausGate.ev
      ((Layer.forall_isUnitary_adjoint h.1).mono fun _ h ↦ h.isTP)
    rw [push h.1 p.1, Matrix.mul_one] at he
    rw [kraus, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (l.kraus _ _)ᴴ,
      he, Matrix.mul_one, coisometry (k p.1) (h.2 p.1) p.2]

/-- If all gates are unitary Kraus families and `O` acts only on the sites in `S`, then `U O Uᴴ`
acts only on the sites in the forward light cone of `S`, where `U` is the matrix of a branch of
the circuit. -/
theorem supported : {X Z : V → Type} → [∀ i, Fintype (X i)] → [∀ i, DecidableEq (X i)] →
    [∀ i, Fintype (Z i)] → [∀ i, DecidableEq (Z i)] → (c : Circuit Γ KrausGate X Z) →
    c.Forall KrausGate.ev KrausFamily.IsUnitary → (p : c.Index) →
    ∀ {S : Finset V} {O : Matrix (Config X) (Config X) ℂ}, O ∈ supportedOperators X S →
    c.kraus KrausGate.ev p * O * (c.kraus KrausGate.ev p)ᴴ ∈ supportedOperators Z (forward c p S)
  | _, _, i₁, i₂, i₃, i₄, done _, _, _, _, _, hO => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    simpa only [kraus, forward, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hO
  | _, _, _, _, _, _, step l k, h, p, _, _, hO => by
    have he := l.adjoint.dual_mem_supportedOperators_lightCone KrausGate.ev
      ((Layer.forall_isUnitary_adjoint h.1).mono fun _ h ↦ h.isTP) hO
    rw [push h.1 p.1] at he
    simpa only [kraus, conjTranspose_mul, forward, Matrix.mul_assoc]
      using! supported (k p.1) (h.2 p.1) p.2 he

end ManyBody.Visibility.Dilation

end
