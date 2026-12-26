/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargedVertex
import LGTLean.Models.YangMills.SignStates
import LGTLean.Net.WeightVectors

/-!
# The Gauss law of the centre for the labels of the links

Let `z` be an element of the gauge group that acts on every irreducible representation `J` by a
number `φ_J`, that is an element of the centre, and on the basis states `ν` of the matter at a
vertex `v` by numbers `χ_v(ν)`. In the representation basis the gauge rotation by `z` at `v` is
diagonal, with the value

`Π_{e : src e = v} φ_{J_e} Π_{e : dst e = v} conj φ_{J_e} χ_v(ν_v)`

(`LGT.YangMills.MatterSites.gaugeL2_mulSingle_centre`). So in every configuration in which a
gauge-invariant state, or a state with a static charge, has a nonzero amplitude, this product is
one, or the number by which `z` acts on the static charge
(`LGT.YangMills.MatterSites.centrePhase_eq_of_ne_zero`). For `SU(N)` this is the conservation of the
`N`-ality.
-/

open Matrix ManyBody Module LGT.CompactGroup
open scoped InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)}

/-- The number by which the central rotation at `v` acts on the configuration `x`. -/
def centrePhase (Λ : Lattice V E) (φ : ι → ℂ) (χ : V → m → ℂ) (v : V)
    (x : E ⊕ V → (Σ J, d J × d J) × m) : ℂ :=
  (∏ e, (if Λ.src e = v then φ (x (.inl e)).1.1 else 1) *
    (if Λ.dst e = v then star (φ (x (.inl e)).1.1) else 1)) * χ v (x (.inr v)).2

variable {z : G} {φ : ι → ℂ} (hφ : ∀ J, R.rep J z = φ J • 1)

omit [Fintype V] [Fintype E] in
include hφ in
theorem linkAlg_centre_basis (hb : IsIrrepBasis R b) (e : E) (p q : Prop)
    [Decidable p] [Decidable q]
    (x : E ⊕ V → (Σ J, d J × d J) × m) :
    linkAlg V b bm e (leftHom D (if p then z else 1) * rightHom D (if q then z else 1))
        (configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x) =
      ((if p then φ (x (.inl e)).1.1 else 1) * (if q then star (φ (x (.inl e)).1.1) else 1)) •
        configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x := by
  have h1 : ∀ k, (leftHom D (if p then z else 1) * rightHom D (if q then z else 1)) (b k) =
      ((if p then φ k.1 else 1) * (if q then star (φ k.1) else 1)) • b k := fun ⟨J, a, c⟩ ↦ by
    have h2 : rightHom D (if q then z else 1) (b ⟨J, a, c⟩) =
        (if q then star (φ J) else 1) • b ⟨J, a, c⟩ := by
      split_ifs
      · rw [hb.rightHom_apply, hφ]
        simp [Matrix.one_apply, ite_smul, apply_ite]
      · rw [map_one, one_smul]
        rfl
    have h3 : leftHom D (if p then z else 1) (b ⟨J, a, c⟩) =
        (if p then φ J else 1) • b ⟨J, a, c⟩ := by
      split_ifs
      · rw [hb.leftHom_apply, hφ]
        simp [Matrix.one_apply, ite_smul]
      · rw [map_one, one_smul]
        rfl
    rw [mul_apply_eq_comp, h2, map_smul, h3, smul_smul, mul_comm]
  refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).apply_of_eigen
    (A := (leftHom D (if p then z else 1) * rightHom D (if q then z else 1)).rTensor Mm)
    (a := fun k ↦ (if p then φ k.1.1 else 1) * (if q then star (φ k.1.1) else 1)) (fun k ↦ ?_) x
  rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, h1, TensorProduct.smul_tmul']

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) {χ : V → m → ℂ}
  (hχ : ∀ v ν, ((matter v).charge z).val (bm ν) = χ v ν • bm ν)

include hφ hl hr hM hχ in
/-- **The central rotation at a vertex is diagonal in the representation basis.** -/
theorem gaugeL2_mulSingle_centre (hb : IsIrrepBasis R b) (v : V)
    (x : E ⊕ V → (Σ J, d J × d J) × m) :
    gaugeL2 b bm Λ matter (Pi.mulSingle v z) (ketL2 x) = centrePhase Λ φ χ v x • ketL2 x := by
  have hg : ∀ w, (Pi.mulSingle v z : V → G) w = if w = v then z else 1 := fun w ↦ by
    rw [Pi.mulSingle_apply]
  have h1 : ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v z)).val
      (configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x) =
        centrePhase Λ φ χ v x • configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x := by
    rw [GaugeSystem.coe_gauge, mul_apply_eq_comp]
    have h2 := noncommProd_apply_eq_smul Finset.univ
      (fun w ↦ (siteSystem b bm Λ matter).matterUnitHom w
        ((siteSystem b bm Λ matter).matterAct w (Pi.mulSingle v z)))
      (fun _ _ _ _ h ↦ (siteSystem b bm Λ matter).matterUnitHom_pairwise h _ _)
      (configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x)
      (fun w ↦ if w = v then χ v (x (.inr v)).2 else 1) fun w _ ↦ by
        change matterAlg E b bm w ((matter w).charge ((Pi.mulSingle v z : V → G) w)).val _ = _
        by_cases hw : w = v
        · subst hw
          rw [hg, ite_eq_left rfl, ite_eq_left rfl]
          exact matterAlg_basis (τ := fun w ↦ ((matter w).charge z).val) hχ w x
        · rw [hg, ite_eq_right hw, ite_eq_right hw, map_one, one_smul]
          change matterAlg E b bm w 1 _ = _
          rw [map_one]
          rfl
    have h3 := noncommProd_apply_eq_smul Finset.univ
      (fun e ↦ (siteSystem b bm Λ matter).linkUnitHom e
        ((siteSystem b bm Λ matter).linkAct e (Pi.mulSingle v z)))
      (fun _ _ _ _ h ↦ (siteSystem b bm Λ matter).linkUnitHom_pairwise h _ _)
      (configBasisL2 (E ⊕ V) ((Σ J, d J × d J) × m) x)
      (fun e ↦ (if Λ.src e = v then φ (x (.inl e)).1.1 else 1) *
        (if Λ.dst e = v then star (φ (x (.inl e)).1.1) else 1)) fun e _ ↦ by
        change linkAlg V b bm e (leftHom D ((Pi.mulSingle v z : V → G) (Λ.src e)) *
          rightHom D ((Pi.mulSingle v z : V → G) (Λ.dst e))) _ = _
        rw [hg, hg]
        exact linkAlg_centre_basis hφ hb e _ _ x
    refine (congrArg _ h2).trans ?_
    rw [Finset.prod_ite_eq' Finset.univ v, ite_eq_left (Finset.mem_univ v), map_smul]
    refine (congrArg _ h3).trans ?_
    rw [smul_smul, centrePhase, mul_comm]
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _), h1, map_smul]

include hφ hl hr hM hχ in
/-- **The conservation of the central charge.** If the central rotation at `v` multiplies `ψ` by `s`
and `ψ` has a nonzero amplitude at `x`, the central charges at `v` in `x` add up to `s`. -/
theorem centrePhase_eq_of_ne_zero (hb : IsIrrepBasis R b) {v : V}
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} {s : ℂ}
    (hψ : gaugeL2 b bm Λ matter (Pi.mulSingle v z) ψ = s • ψ) {x : E ⊕ V → (Σ J, d J × d J) × m}
    (hx : ψ x ≠ 0) : centrePhase Λ φ χ v x = s := by
  set U := gaugeL2 b bm Λ matter (Pi.mulSingle v z) with hU
  have h1 : ContinuousLinearMap.adjoint U (ketL2 x) = star (centrePhase Λ φ χ v x) • ketL2 x := by
    refine lp.ext (funext fun y ↦ ?_)
    rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right,
      gaugeL2_mulSingle_centre hφ hl hr hM hχ hb, inner_smul_left, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, inner_ketL2]
    by_cases hxy : y = x
    · rw [hxy]
      rfl
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero, mul_zero]
  have h2 : (U ψ) x = centrePhase Λ φ χ v x * ψ x := by
    rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left, h1, inner_smul_left, inner_ketL2]
    simp
  rw [hψ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h2
  exact (mul_right_cancel₀ hx h2).symm

end MatterSites

end YangMills

end LGT

end
