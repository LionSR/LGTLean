/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis
import LGTLean.Reduction.FermionElimination.AuxiliaryU1Twirl
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# The auxiliary `U(1)` for fermion Fock sites: states of definite charges, image and quotient

The twirl over the auxiliary `U(1)`, the image of the evaluation `ev = ⟨{φ = 0}|` and the
quotient isomorphism of `AuxiliaryU1Twirl.lean` are stated for a system whose states are sums of
states of definite auxiliary charges, `⨆ q, auxChargeSpace q = ⊤`. This file proves that
hypothesis for the system of arXiv:1905.00652 (lines 752–833): fermions of `N` colours at every
vertex, the Fock space `Λ(ℂⁿ)` of `LGT.FermionFock.matter`, coupled to the auxiliary `U(1)` by
`c(θ) = θ^{n}` (`LGT.AuxiliaryU1.fockCharge`), with arbitrary link spaces.

The proof is general: on the tensor product of matter and link spaces, if the eigenvectors of
the coupling of every site span the site, the product states of eigenvectors have definite
charges and span the whole space. For a Fock site the products `v₁ ∧ ⋯ ∧ v_k` of one-particle
vectors are eigenvectors of `θ^{n}` with eigenvalue `θ^k`, and they span the exterior algebra
(`LGT.AuxiliaryU1.span_fockCharge_eq_top`).

## Main results

* `LGT.GaugeSystem.iSup_auxChargeSpace_tensor_eq_top` — on a tensor product of sites whose
  couplings have spanning sets of eigenvectors, every state is a sum of states of definite
  auxiliary charges.
* `LGT.GaugeSystem.iSup_auxChargeSpace_tensor_fock_eq_top` — the same for fermion Fock sites.
* `LGT.GaugeSystem.mem_map_evalPhiZero_physical_iff_tensor_fock`,
  `LGT.GaugeSystem.map_evalPhiZero_physical_tensor_fock` — **the image of `ev` on the physical
  states is the space of physical states of total charge zero**, unconditionally.
* `LGT.GaugeSystem.range_auxTwirl_tensor_fock`, `LGT.GaugeSystem.evalPhiZero_auxTwirl_tensor_fock`
  — the twirl is the projection onto the states invariant under the auxiliary transformations,
  and `ev ∘ Π = ev` on the physical states.
* `LGT.GaugeSystem.tensorFockQuotEquiv` — **the physical states modulo the loop-flux differences
  are the physical states of total charge zero**, the corrected form of arXiv:1905.00652,
  lines 828–833.
* `LGT.GaugeSystem.tensorFockEquivOfIsForest` — on a tree, the isomorphism of the source.

* `LGT.GaugeSystem.iSup_auxChargeSpace_eq_top`, `LGT.GaugeSystem.iSup_auxChargeSpace_eq_top_of_fock`
  — the spanning statements for an arbitrary realization of the observables on a complex vector
  space.

## Deviations from the source

Recorded in `docs/paper-gaps/zc19_auxiliary_u1_average.tex`. The source's charge `Q_0`
(lines 508–513) includes a staggering constant, a static charge that is not included in the
coupling `θ^{n}`; it shifts every charge by a fixed distribution and changes none of the
statements here except through the condition of total charge zero, which the source imposes on
`Q_0` with the constant.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open AuxiliaryU1

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))

/-! ### Sites with spanning sets of eigenvectors -/

omit [Fintype E] in
/-- **States of definite auxiliary charges span a tensor product of sites whose couplings are
diagonalizable**: if the vectors `x` of every site with `c_v(θ) x = θ^k x` for some `k` span the
site, every state of `(⨂_v M_v) ⊗ (⨂_e L_e)` is a sum of states of definite auxiliary charges.
A product of such eigenvectors with charges `k_v` has the charges `k`, and these products span
the matter factor. -/
theorem iSup_auxChargeSpace_tensor_eq_top (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (c : ∀ v, (matter v).AuxCharge circleRep)
    (hc : ∀ v, Submodule.span ℂ {x : MM v | ∃ k : ℤ, ∀ θ : Circle,
      ((c v).charge θ : Module.End ℂ (MM v)) x = ((θ ^ k : Circle) : ℂ) • x} = ⊤) :
    ⨆ q, (GaugeSystem.tensor Λ link matter).auxChargeSpace c q = ⊤ := by
  classical
  set S : ∀ v, Set (MM v) := fun v ↦ {x : MM v | ∃ k : ℤ, ∀ θ : Circle,
    ((c v).charge θ : Module.End ℂ (MM v)) x = ((θ ^ k : Circle) : ℂ) • x} with hS
  have hgen : ∀ (j : ∀ v, S v) (y : ⨂[ℂ] e, ML e),
      PiTensorProduct.tprod ℂ (fun v ↦ (j v : MM v)) ⊗ₜ[ℂ] y ∈
        ⨆ q, (GaugeSystem.tensor Λ link matter).auxChargeSpace c q := by
    intro j y
    choose k hk using fun v ↦ (j v).property
    refine Submodule.mem_iSup_of_mem k ((mem_auxChargeSpace_iff _ _).2 fun a ↦ ?_)
    rw [tensor_auxCharges_tmul]
    simp_rw [hk]
    rw [MultilinearMap.map_smul_univ, ← TensorProduct.smul_tmul', chargeChar]
    exact congrArg (· • _) (map_prod Circle.coeHom (fun v ↦ a v ^ k v) Finset.univ).symm
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  have hx : x ∈ Submodule.span ℂ
      (Set.range fun j : ∀ v, S v ↦ PiTensorProduct.tprod ℂ fun v ↦ (j v : MM v)) := by
    rw [PiTensorProduct.submodule_span_eq_top (g := fun v (j : S v) ↦ (j : MM v))
      fun v ↦ by rw [Subtype.range_coe]; exact hc v]
    trivial
  refine Submodule.span_le.2 ?_
    (Submodule.apply_mem_span_image_of_mem_span ((TensorProduct.mk ℂ _ _).flip y) hx)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact hgen j y

/-! ### Fermion Fock sites -/

omit [Fintype E] in
variable (Λ) in
/-- **For fermion Fock sites every state is a sum of states of definite auxiliary charges**: the
occupation numbers of the sites, the charges `Q_0` of arXiv:1905.00652, lines 508–513, without
the staggering constant. -/
theorem iSup_auxChargeSpace_tensor_fock_eq_top :
    ⨆ q, (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).auxChargeSpace
      (fun _ ↦ fockCharge D) q = ⊤ :=
  iSup_auxChargeSpace_tensor_eq_top link _ _ fun _ ↦ span_fockCharge_eq_top D

/-- **The image of `ev` for fermion Fock sites**: a state is the evaluation at `φ = 0` of a
physical state of the enlarged theory exactly when it is physical and of total charge zero, on a
lattice in which every vertex is joined to a root. This is the map `|ψ⟩ ↦ |Ψ⟩` of
arXiv:1905.00652, `Psi` (lines 764–770), read through `ev`, with the condition `Q_tot = 0` of
lines 806–810. -/
theorem mem_map_evalPhiZero_physical_iff_tensor_fock {r : V} (p : ∀ v, Λ.Path v r)
    (ψ : (⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ψ ∈ ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
        fun _ ↦ fockCharge D).physical.map (evalPhiZero E _) ↔
      ψ ∈ (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).physical ∧
        ∀ θ : Circle, ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).auxCharges
          (fun _ ↦ fockCharge D) (fun _ ↦ θ) : Module.End ℂ _) ψ = ψ := by
  classical
  exact mem_map_evalPhiZero_physical_iff _ _
    (iSup_auxChargeSpace_tensor_fock_eq_top Λ link) p ψ

/-- The image of the physical states under `ev`, for fermion Fock sites, is the space of
physical states of total charge zero. -/
theorem map_evalPhiZero_physical_tensor_fock {r : V} (p : ∀ v, Λ.Path v r) :
    ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
        fun _ ↦ fockCharge D).physical.map (evalPhiZero E _) =
      (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).physicalChargeZero
        fun _ ↦ fockCharge D := by
  classical
  exact map_evalPhiZero_physical _ _ (iSup_auxChargeSpace_tensor_fock_eq_top Λ link) p

/-- **The twirl for fermion Fock sites is the projection onto the states invariant under every
auxiliary transformation** `(1, a)`: the average of arXiv:1905.00652, `Psi` (lines 764–770). -/
theorem range_auxTwirl_tensor_fock :
    LinearMap.range (((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).auxTwirl
        (fun _ ↦ fockCharge D) (iSup_auxChargeSpace_tensor_fock_eq_top Λ link))) =
      sector ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).auxGauge
        fun _ ↦ fockCharge D) 1 :=
  range_auxTwirl _ _ _

/-- For fermion Fock sites, `ev ∘ Π = ev` on the physical states of the enlarged theory. -/
theorem evalPhiZero_auxTwirl_tensor_fock
    {χ : ((⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] e, ML e)) ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
      fun _ ↦ fockCharge D).physical) :
    evalPhiZero E _ (((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).auxTwirl
        (fun _ ↦ fockCharge D) (iSup_auxChargeSpace_tensor_fock_eq_top Λ link)) χ) =
      evalPhiZero E _ χ :=
  evalPhiZero_auxTwirl _ _ _ hχ

/-- **The quotient isomorphism for fermion Fock sites**: the physical states of the enlarged
theory modulo the loop-flux differences `ψ ⊗ (|k⟩ - |k + flow p⟩)` are, through `[χ] ↦ ev χ`,
the physical states of total charge zero (`LGT.GaugeSystem.physicalChargeZero`), on a lattice in
which every vertex is joined to a root. This is the corrected form of the isomorphism of
arXiv:1905.00652, lines 828–833; its type is that of
`LGT.GaugeSystem.evalPhiZeroQuotEquivChargeZero` for the system
`GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D` and the coupling `fockCharge D`. -/
def tensorFockQuotEquiv {r : V} (p : ∀ v, Λ.Path v r) :=
  evalPhiZeroQuotEquivChargeZero (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D)
    (fun _ ↦ fockCharge D) (iSup_auxChargeSpace_tensor_fock_eq_top Λ link) p

/-- **On a tree, the isomorphism of arXiv:1905.00652, lines 828–833, for fermion Fock sites**:
`ev` identifies the physical states of the enlarged theory with the physical states of total
charge zero. -/
def tensorFockEquivOfIsForest (hΛ : Λ.IsForest) {r : V} (p : ∀ v, Λ.Path v r) :
    ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
        fun _ ↦ fockCharge D).physical ≃ₗ[ℂ]
      (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).physicalChargeZero
        fun _ ↦ fockCharge D :=
  evalPhiZeroEquivOfIsForest _ _ hΛ (iSup_auxChargeSpace_tensor_fock_eq_top Λ link) p

/-! ### Any realization of the observable algebra

The two theorems above are about the tensor product of matter and link spaces. The hypothesis is a
condition on every matter site also for an arbitrary representation of the observables. -/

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
        rw [← LinearMap.sum_apply, ← map_sum, hT, map_one, one_apply_eq_self]
      rw [SetLike.mem_coe, hφ]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span
        ⟨Function.update q v k, fun w hw θ ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, ← mul_apply_eq_comp, ← map_mul, hP, map_smul,
          LinearMap.smul_apply]
      · rw [Function.update_of_ne hwv, ← mul_apply_eq_comp, (GS.matter_commute hwv _ _).eq,
          mul_apply_eq_comp, hq w ((Finset.mem_insert.1 hw).resolve_left hwv), map_smul]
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
    simp only [LinearMap.sum_apply, Module.Basis.constr_basis, one_apply_eq_self]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
  · refine (FermionFock.basis n).ext fun s ↦ ?_
    rw [hc, scalarRep_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      Module.Basis.constr_basis]
    split_ifs with h
    · rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        FermionFock.secondQ_smul_one_basis, ← h, zpow_natCast, Circle.coe_pow]
    · simp

end Fock

end GaugeSystem

end LGT
