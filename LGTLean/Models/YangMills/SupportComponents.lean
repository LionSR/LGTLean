/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExcitedLinks
import LGTLean.Models.YangMills.ForestState
import LGTLean.Models.YangMills.LinkEigenspace
import LGTLean.Realization.LinkGap

/-!
# Components with prescribed link energies

A refinement of the electric lines of arXiv:1503.02312v2, lines
1127–1137. If the electric kernel on a link consists of the constants,
a physical vector is a sum of physical wave functions, each depending
only on the links excited in a nonzero product coefficient.
-/

open Matrix ManyBody LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {V E G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
  [Finite V] [Fintype E] {κM : V → Type*} {κ : Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ)


/-- The diagonal projection specifying the energy on every link. -/
def linkEnergyComponent (ξ : E → ℝ) : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  diagProj (productBasis bM fun _ : E ↦ b) fun p ↦ ev ∘ p.2 = ξ

/-- Only finitely many energy assignments occur in an algebraic vector,
even when the single-link spectrum is infinite. -/
theorem sum_linkEnergyComponent (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∑ ξ ∈ ((productBasis bM fun _ : E ↦ b).repr ψ).support.image (fun p ↦ ev ∘ p.2),
      linkEnergyComponent bM b ev ξ ψ = ψ := by
  let B := productBasis bM fun _ : E ↦ b
  refine B.repr.injective (Finsupp.ext fun p ↦ ?_)
  simp only [map_sum, Finsupp.finsetSum_apply, linkEnergyComponent, B, repr_diagProj]
  by_cases hp : B.repr ψ p = 0
  · simp [B] at hp
    simp [hp]
  have hm := Finset.mem_image_of_mem (fun p ↦ ev ∘ p.2) (Finsupp.mem_support_iff.mpr hp)
  simp [B] at hm
  simp [hm]

variable {b ev} {α : Type*} [Fintype α] {T : α → lieAlgebra D}

theorem dependsOnLinks_linkEnergyComponent
    (h₀ : ∀ i, ev i = 0 → ∀ g h : G, (b i).val g = (b i).val h)
    (ξ : E → ℝ) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    DependsOnLinks (Finset.univ.filter fun e ↦ ξ e ≠ 0) (linkEnergyComponent bM b ev ξ ψ) := by
  intro u v huv
  suffices hh : value u ∘ₗ linkEnergyComponent bM b ev ξ =
      value v ∘ₗ linkEnergyComponent bM b ev ξ from LinearMap.congr_fun hh ψ
  refine (productBasis bM fun _ : E ↦ b).ext fun p ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linkEnergyComponent, diagProj_basis]
  split_ifs with hp
  · rw [productBasis_apply, value_tmul_tprod, value_tmul_tprod]
    refine congrArg (· • _) (Finset.prod_congr rfl fun e _ ↦ ?_)
    by_cases he : ξ e = 0
    · exact h₀ (p.2 e) ((congrFun hp e).trans he) _ _
    rw [huv e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)]
  rw [map_zero, map_zero]

variable [DecidableEq V] [DecidableEq E]

theorem linkEnergyComponent_mem_linkEigenspace (Λ : Lattice V E)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i)
    (ξ : E → ℝ) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    linkEnergyComponent bM b ev ξ ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ e) := by
  refine mem_linkEigenspace_iff.mpr fun e ↦ ?_
  suffices hh : (system Λ matter).linkEmb e (casimir T) ∘ₗ linkEnergyComponent bM b ev ξ =
      (ξ e : ℂ) • linkEnergyComponent bM b ev ξ from LinearMap.congr_fun hh ψ
  refine (productBasis bM fun _ : E ↦ b).ext fun p ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, linkEnergyComponent, diagProj_basis]
  split_ifs with hp
  · rw [linkEmb_casimir_productBasis Λ matter bM hev, ← hp]
    rfl
  rw [map_zero, smul_zero]

/-- The diagonal projection is the identity on the corresponding
joint eigenspace and vanishes on all the others. -/
theorem linkEnergyComponent_of_mem_linkEigenspace
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i) {ξ : E → ℝ}
    (hψ : ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ e)) (η : E → ℝ) :
    linkEnergyComponent bM b ev η ψ = if ξ = η then ψ else 0 := by
  let B := productBasis bM fun _ : E ↦ b
  refine B.repr.injective (Finsupp.ext fun p ↦ ?_)
  rw [linkEnergyComponent, repr_diagProj]
  by_cases hp : B.repr ψ p = 0
  · simp only [B] at hp
    split_ifs <;> simp [B, hp]
  have he : ev ∘ p.2 = ξ := by
    funext e
    have hh := repr_apply_of_eigenbasis B (linkEmb_casimir_productBasis Λ matter bM hev e) ψ p
    rw [mem_linkEigenspace_iff.mp hψ e, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
    exact Complex.ofReal_injective (mul_right_cancel₀ hp hh.symm)
  rw [he]
  split <;> simp [B]

include bM in
theorem dependsOnLinks_of_mem_linkEigenspace {c : ℝ} (hg : HasLinkGap T c)
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i) {ξ : E → ℝ}
    (hψ : ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ e)) :
    DependsOnLinks (Finset.univ.filter fun e ↦ ξ e ≠ 0) ψ := by
  have he := linkEnergyComponent_of_mem_linkEigenspace bM hev hψ ξ
  rw [ite_eq_left rfl] at he
  rw [← he]
  refine dependsOnLinks_linkEnergyComponent bM ?_ ξ ψ
  intro i hi g h
  obtain ⟨r, hr⟩ := hg.casimir_eq_zero_iff.mp
    (show casimir T (b i) = 0 by rw [hev, hi, Complex.ofReal_zero, zero_smul])
  rw [hr]
  rfl

include bM in
omit [Fintype E] in
/-- Distinct assignments of the link energies give a direct sum.
This conclusion applies to arbitrary subspaces of the joint eigenspaces. -/
theorem iSupIndep_of_linkEigenspace [Finite E] {ι : Type*}
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i) {ξ : ι → E → ℝ}
    (hinj : Function.Injective ξ)
    {U : ι → Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hU : ∀ i, U i ≤ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ i e)) :
    iSupIndep U := by
  let _ := Fintype.ofFinite E
  intro i
  have hh : (⨆ j, ⨆ _ : j ≠ i, U j) ≤ LinearMap.ker (linkEnergyComponent bM b ev (ξ i)) := by
    refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
    intro φ hφ
    rw [LinearMap.mem_ker, linkEnergyComponent_of_mem_linkEigenspace bM hev (hU j hφ),
      ite_eq_right (hinj.ne hji)]
  refine Submodule.disjoint_def.mpr fun φ hi hj ↦ ?_
  have he := LinearMap.mem_ker.mp (hh hj)
  rwa [linkEnergyComponent_of_mem_linkEigenspace bM hev (hU i hi), ite_eq_left rfl] at he

variable [DecidableEq α] [Fintype V]

theorem linkEnergyComponent_mem_physical (hT : IsColourBasis T)
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i)
    (hψ : ψ ∈ (system Λ matter).physical) (ξ : E → ℝ) :
    linkEnergyComponent bM b ev ξ ψ ∈ (system Λ matter).physical := by
  refine ((system Λ matter).mem_physical_iff _).mpr fun g ↦ ?_
  have h : Commute ((system Λ matter).gauge g).val (linkEnergyComponent bM b ev ξ) := by
    refine commute_diagProj _ fun p q hp ↦ ?_
    have he : ev ∘ p.2 = ev ∘ q.2 := funext fun e ↦ eq_of_repr_ne_zero _
      (commute_gauge_linkEmb_casimir Λ matter hT g e)
      (linkEmb_casimir_productBasis Λ matter bM hev e) hp
    rw [he]
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp,
    ((system Λ matter).mem_physical_iff _).mp hψ g]

/-- To prove membership in a linear space it suffices to treat the
physical vectors with the link energies of each nonzero coefficient. -/
theorem mem_of_forall_linkEnergies (hT : IsColourBasis T)
    (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i)
    (hψ : ψ ∈ (system Λ matter).physical)
    {U : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h : ∀ p, (productBasis bM fun _ : E ↦ b).repr ψ p ≠ 0 →
      ∀ φ ∈ (system Λ matter).physical,
        φ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ev (p.2 e)) → φ ∈ U) :
    ψ ∈ U := by
  rw [← sum_linkEnergyComponent bM b ev ψ]
  refine U.sum_mem fun ξ hξ ↦ ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hξ
  refine h p (Finsupp.mem_support_iff.mp hp) _ (linkEnergyComponent_mem_physical bM hT hev hψ _)
    (linkEnergyComponent_mem_linkEigenspace bM Λ matter hev _ _)

/-- The algebraic sum of the physical eigenspaces of a weighted
electric Hamiltonian with energies in a prescribed real set. -/
def electricBand (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (T : α → lieAlgebra D) (w : E → ℝ) (I : Set ℝ) :
    Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ⨆ t ∈ I, (system Λ matter).physical ⊓
    Module.End.eigenspace ((system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T)) (t : ℂ)

omit [Finite V] [DecidableEq α] in
theorem electricBand_singleton (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (T : α → lieAlgebra D) (w : E → ℝ) (t : ℝ) :
    electricBand Λ matter T w {t} = (system Λ matter).physical ⊓
      Module.End.eigenspace ((system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T))
        (t : ℂ) := by
  simp [electricBand]

end LGT.YangMills
