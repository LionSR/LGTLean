/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionEntropy

/-!
# The parity of the fermions at a vertex and of the links around it

Let the element `z` of the gauge group act as the fermion parity (`IsFermionic`). In a
gauge-invariant state the parity of the fermions at a vertex is, up to the sign `c_v`, the
product of the parities of the links with exactly one end at the vertex
(`LGT.YangMills.MatterSites.IsFermionic.mul_prod_crossing_eq_one`). This is the part of the
Gauss law that makes the tensors of a gauge-invariant network even.
-/

open ManyBody MeasureTheory LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [LinearOrder V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {z : G} {c : V → ℂ} {s : κ → ℂ} {q : V → m → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

omit [Fintype V] [Fintype E] in
/-- The fermion parity of a vertex on a configuration. -/
theorem matterString_basis (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (v : V)
    (k : E ⊕ V → κ × m) :
    (𝐒).matterEmb v (τ v) (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k := by
  have h1 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
      q v a.2 • b.tensorProduct bm a := fun a ↦ by
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, hq, TensorProduct.tmul_smul]
  have h2 : (𝐒).matterEmb v (τ v) =
      siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
  rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]

omit [Fintype V] [Fintype E] in
/-- The product of link parities on a configuration. -/
theorem centralParityOn_basis (hs : ∀ k, leftHom D z (b k) = s k • b k) (A : Finset E)
    (k : E ⊕ V → κ × m) :
    (𝐒).centralParityOn z A (configBasisL2 (E ⊕ V) (κ × m) k) =
      (∏ e ∈ A, s (k (.inl e)).1) • configBasisL2 (E ⊕ V) (κ × m) k := by
  induction A using Finset.induction_on with
  | empty =>
    rw [centralParityOn, involutionProd_empty, Finset.prod_empty, one_smul]
    rfl
  | insert e A he ih =>
    have h1 : (𝐒).centralParityOn z (insert e A) =
        (𝐒).centralParity z e * (𝐒).centralParityOn z A := involutionProd_insert _ he
    rw [h1, mul_apply_eq_comp, ih, map_smul, centralParity_basis hs, smul_smul,
      Finset.prod_insert he, mul_comm]

/-- **The parity of the fermions at a vertex in a gauge-invariant state** is `c_v` times the product
of the parities of the links with exactly one end there. -/
theorem IsFermionic.mul_prod_crossing_eq_one (h : IsFermionic bm matter τ z c)
    (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ∀ g, gaugeL2 b bm Λ matter g ψ = ψ) {k : E ⊕ V → κ × m} (hk : ψ k ≠ 0) (v : V) :
    c v * q v (k (.inr v)).2 * ∏ e ∈ Λ.crossing {v}, s (k (.inl e)).1 = 1 := by
  have h0 : (𝐒).IsParityElement τ z c := h.isParityElement
  set g : V → G := fun w ↦ if w ∈ ({v} : Finset V) then z else 1 with hg
  set P := (𝐒).centralParityOn z (Λ.crossing {v}) with hP
  have h1 := h0.jwStringOn_eq {v}
  rw [jwStringOn_singleton, Finset.prod_singleton] at h1
  have hP2 : P * P = 1 := involutionProd_mul_self _ h0.centralParity_mul_self _
  have h2 : ((𝐒).gauge g).val = c v • (P * (𝐒).matterEmb v (τ v)) := by
    rw [h1, mul_smul_comm, smul_smul, h.sign_mul_self, one_smul, ← mul_assoc, hP2, one_mul]
  have h3 : ∀ k, ((𝐒).gauge g).val (configBasisL2 (E ⊕ V) (κ × m) k) =
      (c v * q v (k (.inr v)).2 * ∏ e ∈ Λ.crossing {v}, s (k (.inl e)).1) •
        configBasisL2 (E ⊕ V) (κ × m) k := fun k ↦ by
    rw [h2, LinearMap.smul_apply, mul_apply_eq_comp, matterString_basis hq, map_smul,
      centralParityOn_basis hs, smul_smul, smul_smul, mul_assoc]
  have h4 := extendL2_apply_of_eigen (isL2Bounded_gauge (Λ := Λ) hl hr hM g) h3 ψ k
  have h5 : ψ k = (c v * q v (k (.inr v)).2 * ∏ e ∈ Λ.crossing {v}, s (k (.inl e)).1) * ψ k := by
    rw [← h4]
    exact congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × m) ↦ φ k) (hψ g).symm
  exact (mul_eq_right₀ hk).1 h5.symm

end MatterSites

end YangMills

end LGT

end
