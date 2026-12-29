/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.CentralChargeBound
import LGTLean.Models.YangMills.ExteriorFlux.Characters

/-!
# Central flux in each component of a physical state

Gauss' law in arXiv:1409.3085v2, lines 356–362, implies a selection
rule in a basis with definite central characters. Compared with line
94 we use normalized Haar measure and the conjugate matrix entries
`√(dim J) conj(Dᴶ(g)ᵢⱼ)`. Thus an outgoing link contributes `q J`,
an incoming link `-q J`, when `Dᴶ` has centre character `q J`.
On a component of nonzero amplitude, the divergence of the link
residues cancels the matter residue at every vertex. The statement
allows repeated irreducible labels and arbitrary choices of the two
matrix indices. It only uses invariance under a single central
element at each vertex.
-/

open Matrix ManyBody LGT.CompactGroup
open scoped TensorProduct

noncomputable section

universe u

namespace LGT.RepFunctions

open YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {z : G}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type u}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ρ : ∀ v, κM v → ZMod N}

private def residueHom (N : ℕ) [NeZero N] : ZMod N →+ Additive ℂˣ where
  toFun x := Additive.ofMul (fluxPhase x)
  map_zero' := congrArg Additive.ofMul (fluxPhase_zero N)
  map_add' x y := congrArg Additive.ofMul (fluxPhase_add x y)

omit [Fintype V] [DecidableEq E] in
private theorem residueHom_divergence (l : E → ZMod N) (v : V) :
    residueHom N (Λ.divergence l v) = Λ.divergence (fun e ↦ residueHom N (l e)) v := by
  simp only [Lattice.divergence, map_sub, map_sum, apply_ite (residueHom N), map_zero]

/-- The central selection rule for a product basis on a finite lattice. -/
theorem divergence_eq_neg_of_physical {κ : Type u} {b : Module.Basis κ ℂ (Space D)}
    (hz : z ∈ Subgroup.center G) {l : κ → ZMod N}
    (hl : ∀ i, leftHom D z (b i) = (fluxPhase (l i) : ℂ) • b i)
    (hρ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (ρ v i) : ℂ) • bM v i)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ matter).physical) {m : ∀ v, κM v} {j : E → κ}
    (hj : (productBasis bM fun _ : E ↦ b).repr ψ (m, j) ≠ 0) :
    Λ.divergence (fun e ↦ l (j e)) = fun v ↦ -ρ v (m v) := by
  let B := productBasis bM fun _ : E ↦ b
  funext v
  let g := fun x ↦ if x = v then z else 1
  let f := fun p : (∀ x, κM x) × (E → κ) ↦
    chargeNumber (residueHom N (ρ v (p.1 v)) + Λ.divergence (fun e ↦ residueHom N (l (p.2 e))) v)
  have he : ((system Λ matter).gauge g).val = diagonalEnd B f := by
    refine B.ext fun p ↦ ?_
    rw [diagonalEnd_basis]
    exact gauge_single_productBasis (Λ := Λ) (matter := matter) (bM := bM) (b := b) hz
      (ρ := fun x i ↦ residueHom N (ρ x i)) hρ (l := fun i ↦ residueHom N (l i)) hl v p.1 p.2
  have hh : ((system Λ matter).gauge g).val ψ = ψ :=
    ((system Λ matter).mem_physical_iff ψ).mp hψ g
  rw [he] at hh
  have h := congrArg (fun y ↦ B.repr y (m, j)) hh
  beta_reduce at h
  rw [repr_diagonalEnd] at h
  have hc : f (m, j) = 1 := mul_right_cancel₀ hj (h.trans (one_mul _).symm)
  simp only [f, ← residueHom_divergence, ← map_add] at hc
  apply eq_neg_of_add_eq_zero_right
  apply fluxPhase_injective N
  rw [fluxPhase_zero]
  exact Units.ext hc

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type u} {d : ι → Type u} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {q : ι → ZMod N}

/-- In a Peter–Weyl basis it is enough to know the action of the
centre on each representation. -/
theorem divergence_irrep_of_physical
    (hb : IsIrrepBasis R b) (hz : z ∈ Subgroup.center G)
    (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hρ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (ρ v i) : ℂ) • bM v i)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ matter).physical) {m : ∀ v, κM v} {j : E → Σ J, d J × d J}
    (hj : (productBasis bM fun _ : E ↦ b).repr ψ (m, j) ≠ 0) :
    Λ.divergence (fun e ↦ q (j e).1) = fun v ↦ -ρ v (m v) := by
  refine divergence_eq_neg_of_physical (l := fun i ↦ q i.1) hz ?_ hρ hψ hj
  rintro ⟨J, i, r⟩
  rw [hb.leftHom_apply, hq, Fintype.sum_eq_single i fun a ha ↦ by
    rw [Matrix.smul_apply, Matrix.one_apply_ne ha, smul_zero, zero_smul],
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

end LGT.RepFunctions
