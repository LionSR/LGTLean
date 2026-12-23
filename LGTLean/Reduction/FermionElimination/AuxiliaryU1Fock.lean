/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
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
arXiv:1905.00652, `Psi` (lines 782–790), read through `ev`, with the condition `Q_tot = 0` of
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
auxiliary transformation** `(1, a)`: the average of arXiv:1905.00652, `Psi` (lines 782–790). -/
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

theorem tensorFockQuotEquiv_mk {r : V} (p : ∀ v, Λ.Path v r)
    (χ : ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
      fun _ ↦ fockCharge D).physical) :
    (tensorFockQuotEquiv link p (Submodule.Quotient.mk χ) :
        (⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] e, ML e)) =
      evalPhiZero E ((⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] e, ML e)) χ :=
  rfl

/-- **On a tree, the isomorphism of arXiv:1905.00652, lines 828–833, for fermion Fock sites**:
`ev` identifies the physical states of the enlarged theory with the physical states of total
charge zero. -/
def tensorFockEquivOfIsForest (hΛ : Λ.IsForest) {r : V} (p : ∀ v, Λ.Path v r) :
    ((GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).u1ExtensionRep
        fun _ ↦ fockCharge D).physical ≃ₗ[ℂ]
      (GaugeSystem.tensor Λ link fun _ ↦ FermionFock.matter D).physicalChargeZero
        fun _ ↦ fockCharge D :=
  evalPhiZeroEquivOfIsForest _ _ hΛ (iSup_auxChargeSpace_tensor_fock_eq_top Λ link) p

end GaugeSystem

end LGT
