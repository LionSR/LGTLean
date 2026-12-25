/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis
import LGTLean.Reduction.FermionElimination.AuxiliaryU1Twirl

/-!
# The physical states modulo the loop fluxes of the auxiliary `U(1)` field

Zohar and Cirac conclude that "the physical Hilbert spaces" of an `SU(N)` theory and of the `U(N)`
theory obtained from it by an auxiliary `U(1)` field "are isomorphic" (arXiv:1905.00652,
lines 828–833). `AuxiliaryU1Physical.lean` and `AuxiliaryU1Twirl.lean` determine the image and the
kernel of the evaluation `ev = ⟨{φ = 0}|` on the physical states of the enlarged theory. This file
states the result as a linear equivalence: the physical states of the enlarged theory modulo the
span of the loop-flux differences `ψ ⊗ (|k⟩ - |k + flow p⟩)` are the physical states of total
charge zero of the original theory; on a forest no quotient is needed.

The equivalence assumes that the states of the original theory are sums of states of definite
auxiliary charges. This is a condition on every matter site separately
(`LGT.GaugeSystem.iSup_auxChargeSpace_eq_top`), and it holds for the fermion sites of the source,
on which `θ` acts by `θ^{n}`, `n` the number of fermions
(`LGT.GaugeSystem.iSup_auxChargeSpace_eq_top_of_fock`).

## Main definitions

* `LGT.GaugeSystem.neutralPhysical` — the physical states of total charge zero.
* `LGT.GaugeSystem.physicalQuotEquiv` — **the physical states of the enlarged theory modulo the
  loop-flux differences are the physical states of total charge zero**.
* `LGT.GaugeSystem.physicalEquivOfIsForest` — **on a forest the physical states of the enlarged
  theory are the physical states of total charge zero**.

## Deviations from the source

* **Corrected (false-source, isomorphism on lattices with loops):** the source has no quotient for
  open boundary conditions; it is needed on every lattice with a closed path that follows no link
  twice (`LGT.GaugeSystem.injOn_evalPhiZero_physical_iff`). Recorded in
  `docs/paper-gaps/zc19_auxiliary_u1_average.tex`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open AuxiliaryU1

namespace GaugeSystem

section Local

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] (GS : GaugeSystem Λ D AL AM (Module.End ℂ M))
  (c : ∀ v, (GS.matter v).AuxCharge circleRep) [Fintype V]

/-- **The states are sums of states of definite auxiliary charges as soon as this holds on every
matter site**: if on every site the identity is a finite sum of operators `P_k` with
`c_v(θ) P_k = θ^k P_k`, then `⨁_q M_q = M`. -/
theorem iSup_auxChargeSpace_eq_top (P : ∀ v, ℤ → AM v) (T : V → Finset ℤ)
    (hT : ∀ v, ∑ k ∈ T v, P v k = 1)
    (hP : ∀ v k (θ : Circle), ((c v).charge θ : AM v) * P v k = ((θ ^ k : Circle) : ℂ) • P v k) :
    ⨆ q, GS.auxChargeSpace c q = ⊤ := by
  classical
  -- the states with definite charges at the vertices of `s`
  let W : Finset V → Set M := fun s ↦ {φ | ∃ q : V → ℤ, ∀ v ∈ s, ∀ θ : Circle,
    GS.matterEmb v ((c v).charge θ) φ = ((θ ^ q v : Circle) : ℂ) • φ}
  have key : ∀ s, Submodule.span ℂ (W s) = ⊤ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact Submodule.eq_top_iff'.2 fun φ ↦ Submodule.subset_span ⟨0, by simp⟩
    | insert v s hv ih =>
      rw [eq_top_iff, ← ih]
      refine Submodule.span_le.2 fun φ ⟨q, hq⟩ ↦ ?_
      have hφ : φ = ∑ k ∈ T v, GS.matterEmb v (P v k) φ := by
        rw [← LinearMap.sum_apply, ← map_sum, hT, map_one, Module.End.one_apply]
      rw [SetLike.mem_coe, hφ]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span
        ⟨Function.update q v k, fun w hw θ ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, ← Module.End.mul_apply, ← map_mul, hP, map_smul,
          LinearMap.smul_apply]
      · rw [Function.update_of_ne hwv, ← Module.End.mul_apply, (GS.matter_commute hwv _ _).eq,
          Module.End.mul_apply, hq w ((Finset.mem_insert.1 hw).resolve_left hwv), map_smul]
  rw [eq_top_iff, ← key Finset.univ]
  refine Submodule.span_le.2 fun φ ⟨q, hq⟩ ↦ Submodule.mem_iSup_of_mem q ?_
  change GS.HasAuxCharge c q φ
  intro a
  rw [auxCharges_apply, MonoidHom.noncommPiCoprod_apply]
  refine (noncommProd_apply_eq_smul _ _ _ φ (fun v ↦ ((a v ^ q v : Circle) : ℂ))
    fun v hv ↦ hq v hv (a v)).trans ?_
  exact congrArg (· • φ) (map_prod Circle.coeHom (fun v ↦ a v ^ q v) Finset.univ).symm

end Local

section Fock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] {M : Type*} [AddCommGroup M] [Module ℂ M]
  (GS : GaugeSystem Λ D AL (fun _ ↦ Module.End ℂ (FermionFock.Fock n)) (Module.End ℂ M))
  (c : ∀ v, (GS.matter v).AuxCharge circleRep) [Fintype V]

/-- **With fermion sites every state is a sum of states of definite auxiliary charges**: if `θ`
acts on every site by the second quantization `Λ(θ 1) = θ^{n}`, as `LGT.AuxiliaryU1.fockCharge`
does, the occupation number basis diagonalizes the charges. Source: arXiv:1905.00652,
lines 508–513. -/
theorem iSup_auxChargeSpace_eq_top_of_fock
    (hc : ∀ v θ, ((c v).charge θ : Module.End ℂ (FermionFock.Fock n)) =
      FermionFock.secondQ (scalarRep n θ)) :
    ⨆ q, GS.auxChargeSpace c q = ⊤ := by
  refine GS.iSup_auxChargeSpace_eq_top c
    (fun _ k ↦ (FermionFock.basis n).constr ℂ fun s ↦
      if (s.card : ℤ) = k then FermionFock.basis n s else 0)
    (fun _ ↦ (Finset.univ : Finset (Finset n)).image fun s ↦ (s.card : ℤ)) (fun _ ↦ ?_)
    fun v k θ ↦ ?_
  · refine (FermionFock.basis n).ext fun s ↦ ?_
    simp only [LinearMap.sum_apply, Module.Basis.constr_basis, Module.End.one_apply]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
  · refine (FermionFock.basis n).ext fun s ↦ ?_
    rw [hc, scalarRep_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.Basis.constr_basis]
    split_ifs with h
    · rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        FermionFock.secondQ_smul_one_basis, ← h, zpow_natCast, Circle.coe_pow]
    · simp

end Fock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] (GS : GaugeSystem Λ D AL AM (Module.End ℂ M))
  (c : ∀ v, (GS.matter v).AuxCharge circleRep) [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- **The physical states of total charge zero**: the physical states of the original theory
invariant under the global auxiliary charge, `∏_v c_v(θ) ψ = ψ`. Source: arXiv:1905.00652, the
condition `Q_tot = 0` used at lines 806–810. -/
def neutralPhysical : Submodule ℂ M :=
  GS.physical ⊓ ⨅ θ : Circle,
    LinearMap.eqLocus (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) LinearMap.id

omit [DecidableEq E] in
theorem mem_neutralPhysical_iff {ψ : M} :
    ψ ∈ GS.neutralPhysical c ↔
      ψ ∈ GS.physical ∧ ∀ θ : Circle, (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) ψ = ψ := by
  simp [neutralPhysical, Submodule.mem_iInf, LinearMap.mem_eqLocus]

/-- **The evaluation at `φ = 0` on the physical states** of the enlarged theory, with values in
the physical states of total charge zero. -/
def evalPhysical : (GS.u1ExtensionRep c).physical →ₗ[ℂ] GS.neutralPhysical c :=
  ((evalPhiZero E M).domRestrict _).codRestrict _ fun χ ↦ (GS.mem_neutralPhysical_iff c).2
    ⟨GS.evalPhiZero_mem_physical c χ.2, GS.auxCharges_const_evalPhiZero c χ.2⟩

@[simp]
theorem coe_evalPhysical (χ : (GS.u1ExtensionRep c).physical) :
    (GS.evalPhysical c χ : M) = evalPhiZero E M χ :=
  rfl

theorem evalPhysical_surjective (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) : Function.Surjective (GS.evalPhysical c) := fun ψ ↦ by
  obtain ⟨χ, hχ, h⟩ :=
    (GS.mem_map_evalPhiZero_physical_iff c hW p ψ).2 ((GS.mem_neutralPhysical_iff c).1 ψ.2)
  exact ⟨⟨χ, hχ⟩, Subtype.ext h⟩

variable [DecidableEq V]

/-- The kernel of the evaluation is the span of the loop-flux differences. -/
theorem ker_evalPhysical :
    LinearMap.ker (GS.evalPhysical c) =
      (Submodule.span ℂ (GS.loopFluxDifferences c)).submoduleOf (GS.u1ExtensionRep c).physical := by
  ext χ
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, ← physical_inf_ker_evalPhiZero,
    Submodule.mem_inf, LinearMap.mem_ker, ← Subtype.coe_inj]
  simp

/-- **The physical states of the enlarged theory modulo the loop-flux differences are the physical
states of total charge zero of the original theory**, on a lattice in which every vertex is joined
to a root by a path, when the states of the original theory are sums of states of definite
auxiliary charges. This is the corrected form of the isomorphism of the physical spaces of
arXiv:1905.00652, lines 828–833. -/
def physicalQuotEquiv (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V} (p : ∀ v, Λ.Path v r) :
    ((GS.u1ExtensionRep c).physical ⧸
      (Submodule.span ℂ (GS.loopFluxDifferences c)).submoduleOf (GS.u1ExtensionRep c).physical)
      ≃ₗ[ℂ] GS.neutralPhysical c :=
  (Submodule.quotEquivOfEq _ _ (GS.ker_evalPhysical c).symm).trans
    ((GS.evalPhysical c).quotKerEquivOfSurjective (GS.evalPhysical_surjective c hW p))

/-- The equivalence is the evaluation at `φ = 0`. -/
@[simp]
theorem physicalQuotEquiv_mk (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) (χ : (GS.u1ExtensionRep c).physical) :
    (GS.physicalQuotEquiv c hW p (Submodule.Quotient.mk χ) : M) = evalPhiZero E M χ :=
  rfl

omit [DecidableEq V] in
/-- **On a forest the physical states of the enlarged theory are the physical states of total
charge zero**: the isomorphism of arXiv:1905.00652, lines 828–833, on a lattice without cycles
in which every vertex is joined to a root, such as a chain with open boundaries. -/
def physicalEquivOfIsForest (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V} (p : ∀ v, Λ.Path v r)
    (hΛ : Λ.IsForest) : (GS.u1ExtensionRep c).physical ≃ₗ[ℂ] GS.neutralPhysical c :=
  LinearEquiv.ofBijective (GS.evalPhysical c)
    ⟨fun χ χ' h ↦ Subtype.ext
        (GS.injOn_evalPhiZero_physical c hΛ χ.2 χ'.2 (congrArg Subtype.val h)),
      GS.evalPhysical_surjective c hW p⟩

omit [DecidableEq V] in
@[simp]
theorem coe_physicalEquivOfIsForest (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) (hΛ : Λ.IsForest) (χ : (GS.u1ExtensionRep c).physical) :
    (GS.physicalEquivOfIsForest c hW p hΛ χ : M) = evalPhiZero E M χ :=
  rfl

end GaugeSystem

end LGT
