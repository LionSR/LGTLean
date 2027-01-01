/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Models.YangMills.InvariantTransvections
import LGTLean.Net.BasisAdjoint
import LGTLean.Net.TrialTransfer
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.SpinRepresentative
import LGTLean.Reduction.SpinHalfChainGroundState

/-!
# The fermions of a lattice gauge theory with two colours as a chain of fermions of spin one half

The fermion operators with strings of `LGT.YangMills.fermions` satisfy the hypotheses of
`LGT.SpinHalfChain.IsFermion`, with the product of the empty states of the vertices as their vacuum
(`LGT.YangMills.isFermion_jw`), and are adjoint to each other for the product of the occupation
bases (`LGT.YangMills.isAdjoint_jw`). Products of two of them at one vertex have no string. For
`SU(2)` the square of the total colour charge of an initial part of the chain is the operator
`LGT.SpinHalfChain.chargeSquare` (`LGT.YangMills.sum_colourCharge_sq`).
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions SpinHalfChain SU2Irreps

variable {G : Type*} [Group G] {V : Type*} [LinearOrder V] [Fintype V]

section Colours

variable {n : Type*} [Fintype n] [LinearOrder n]

section

variable (V) (D : G →* Matrix n n ℂ)

/-- The creation operator with its string. -/
def jwCd (v : V) (a : n) : Module.End ℂ (⨂[ℂ] _ : V, FermionFock.Fock n) :=
  (matterSystem (fermions V D)).jwCreation (fun _ ↦ FermionFock.parity) v a

/-- The annihilation operator with its string. -/
def jwC (v : V) (a : n) : Module.End ℂ (⨂[ℂ] _ : V, FermionFock.Fock n) :=
  (matterSystem (fermions V D)).jwAnnihilation (fun _ ↦ FermionFock.parity) v a

/-- The state without fermions. -/
def emptyState : ⨂[ℂ] _ : V, FermionFock.Fock n := PiTensorProduct.tprod ℂ fun _ ↦ 1

/-- The product of the occupation bases of the vertices. -/
def occupationBasis :
    Module.Basis (V → Finset n) ℂ (⨂[ℂ] _ : V, FermionFock.Fock n) :=
  Basis.piTensorProduct fun _ ↦ FermionFock.basis n

end

variable {D : G →* Matrix n n ℂ}

/-- Two operators at one vertex have no string. -/
theorem jwCd_mul_jwC (v : V) (a a' : n) :
    jwCd V D v a * jwC V D v a' = siteEnd v (FermionFock.cdag a * FermionFock.c a') :=
  (matterSystem (fermions V D)).jw_same (fun _ ↦ FermionFock.parity)
    (fun _ ↦ FermionFock.parity_mul_self) v _ _

omit [LinearOrder V] in
theorem isAdjoint_c (a : n) :
    IsAdjoint (FermionFock.basis n) (FermionFock.c a) (FermionFock.cdag a) :=
  fun u v ↦ FermionFock.inner_c a u v

omit [LinearOrder V] in
theorem isAdjoint_parity :
    IsAdjoint (FermionFock.basis n) FermionFock.parity FermionFock.parity := fun u v ↦ by
  have h1 := FermionFock.fockInner_parity_left u v
  rwa [FermionFock.fockInner_eq_basisInner] at h1

theorem isUnitary_matterSystem : (matterSystem (fermions V D)).IsUnitary
    (fun _ ↦ FermionFock.parity) (occupationBasis V) where
  link_adjoint e := e.elim
  link_invertible e := e.elim
  link_transpose e := e.elim
  matter_adjoint _ a := (isAdjoint_c a).siteEnd (b := fun _ : V ↦ FermionFock.basis n)
  string_adjoint _ := isAdjoint_parity.siteEnd (b := fun _ : V ↦ FermionFock.basis n)
  string _ := FermionFock.isJWString_parity D
  car _ := FermionFock.isCAR D

/-- The operators with strings are adjoint to each other. -/
theorem isAdjoint_jw (v : V) (a : n) :
    IsAdjoint (occupationBasis V) (jwC V D v a) (jwCd V D v a) :=
  isUnitary_matterSystem.isAdjoint_jwAnnihilation v a

/-- **The fermions of a lattice gauge theory with two colours** satisfy the canonical relations, and
the product of the empty states is their only state without fermions. -/
theorem isFermion_jw : IsFermion (jwCd V D) (jwC V D) (emptyState V) where
  c_cd u v a a' h := by
    have h1 := (matterSystem (fermions V D)).jwAnnihilation_jwCreation
      (fun _ ↦ FermionFock.isJWString_parity D) (fun _ ↦ FermionFock.isCAR D) u v a a'
    rw [ite_eq_right (by tauto)] at h1
    exact eq_neg_of_add_eq_zero_left h1
  c_cd_self v a := by
    have h1 := (matterSystem (fermions V D)).jwAnnihilation_jwCreation
      (fun _ ↦ FermionFock.isJWString_parity D) (fun _ ↦ FermionFock.isCAR D) v v a a
    rw [ite_eq_left ⟨rfl, rfl⟩] at h1
    exact eq_sub_of_add_eq h1
  cd_cd u v a a' := eq_neg_of_add_eq_zero_left ((matterSystem (fermions V D)).jwCreation_anticomm
    (fun _ ↦ FermionFock.isJWString_parity D) (fun _ ↦ FermionFock.isCAR D) u v a a')
  c_c u v a a' := eq_neg_of_add_eq_zero_left ((matterSystem (fermions V D)).jwAnnihilation_anticomm
    (fun _ ↦ FermionFock.isJWString_parity D) (fun _ ↦ FermionFock.isCAR D) u v a a')
  vacuum v a := by
    have h1 : siteEnd v (FermionFock.c a) (emptyState V) = 0 := by
      rw [emptyState, siteEnd_tprod, FermionFock.c_one]
      exact (PiTensorProduct.tprod ℂ).map_update_zero _ _
    exact (congrArg ((matterSystem (fermions V D)).jwString (fun _ ↦ FermionFock.parity) v)
      h1).trans (map_zero _)
  ne_zero h := by
    have h1 : basisInner (occupationBasis V (n := n)) (emptyState V) (emptyState V) = 1 := by
      rw [occupationBasis, emptyState, basisInner_piTensorProduct_tprod]
      exact Finset.prod_eq_one fun _ _ ↦ FermionFock.inner_one_one
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  unique ψ hψ := by
    have h1 : ∀ S : V → Finset n, S ≠ (fun _ ↦ ∅) → (occupationBasis V).repr ψ S = 0 := by
      intro S hS
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hS
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 hv
      have h2 : (jwCd V D v a * jwC V D v a) (occupationBasis V S) = occupationBasis V S := by
        rw [jwCd_mul_jwC, occupationBasis, Basis.piTensorProduct_apply, siteEnd_tprod]
        have h3 : (FermionFock.cdag a * FermionFock.c a) (FermionFock.basis n (S v)) =
            FermionFock.basis n (S v) := by
          have h4 := FermionFock.number_basis a (S v)
          rwa [ite_eq_left ha] at h4
        rw [h3, Function.update_eq_self]
      rw [← basisInner_basis_left, ← h2, mul_apply_eq_comp, (isAdjoint_jw v a).symm, hψ v a,
        map_zero]
    refine Submodule.mem_span_singleton.2 ⟨(occupationBasis V).repr ψ fun _ ↦ ∅, ?_⟩
    have h2 : occupationBasis V (n := n) (fun _ ↦ ∅) = emptyState V := by
      rw [occupationBasis, Basis.piTensorProduct_apply, emptyState]
      simp only [FermionFock.basis_empty]
    rw [← h2]
    refine (occupationBasis V).ext_elem fun S ↦ ?_
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h3
    · rw [← h3, smul_eq_mul, mul_one]
    · rw [smul_zero, h1 S (Ne.symm h3)]

end Colours

variable {D : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- The number of fermions of a vertex. -/
theorem siteNumber_jw (v : V) :
    siteNumber (jwCd V D) (jwC V D) v = siteEnd v (FermionFock.oneBody 1) := by
  rw [siteNumber, jwCd_mul_jwC, jwCd_mul_jwC, ← map_add, FermionFock.oneBody_apply]
  simp [Fin.sum_univ_two]

/-- The squares of the three generators `σ_a / 2`, written with raising and lowering operators. -/
theorem sum_pauli_sq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (E : Fin 2 → Fin 2 → 𝒜) :
    ∑ a, (∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli a) i j • E i j) *
        (∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli a) i j • E i j) =
      (1 / 2 : ℂ) • (E 0 1 * E 1 0 + E 1 0 * E 0 1) +
        (1 / 4 : ℂ) • ((E 0 0 - E 1 1) * (E 0 0 - E 1 1)) := by
  have h1 : (1 / 2 * Complex.I * (1 / 2 * Complex.I) : ℂ) = -(1 / 4) := by
    linear_combination Complex.I_mul_I / 4
  have e0 : ∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli 0) i j • E i j =
      (1 / 2 : ℂ) • (E 0 1 + E 1 0) := by
    simp [SpinCover.pauli_zero, Fin.sum_univ_two]
  have e1 : ∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli 1) i j • E i j =
      (1 / 2 * Complex.I) • (E 1 0 - E 0 1) := by
    simp [SpinCover.pauli_one, Fin.sum_univ_two, smul_sub]
    abel
  have e2 : ∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli 2) i j • E i j =
      (1 / 2 : ℂ) • (E 0 0 - E 1 1) := by
    simp [SpinCover.pauli_two, Fin.sum_univ_two, smul_sub]
    abel
  rw [Fin.sum_univ_three, e0, e1, e2, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    h1]
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  module

/-- **The square of the colour charge of an initial part of the chain** for `SU(2)`. -/
theorem sum_colourCharge_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ι → lieAlgebra (specialUnitaryHom (Fin 2))} (ht : IsColourBasis t) {e : ℕ → V} {n : ℕ}
    {s : Finset V} (hs : ∀ A : V → Module.End ℂ (⨂[ℂ] _ : V, FermionFock.Fock (Fin 2)),
      ∑ v ∈ s, A v = ∑ k ∈ Finset.range n, A (e k)) :
    ∑ a, ((∑ v ∈ s, siteEnd v (colourCharge V (specialUnitaryHom (Fin 2)) v (t a))) *
        ∑ v ∈ s, siteEnd v (colourCharge V (specialUnitaryHom (Fin 2)) v (t a))) =
      chargeSquare (jwCd V (specialUnitaryHom (Fin 2))) (jwC V (specialUnitaryHom (Fin 2)))
        e n := by
  let Φ : lieAlgebra (specialUnitaryHom (Fin 2)) →ₗ[ℂ]
      Module.End ℂ (⨂[ℂ] _ : V, FermionFock.Fock (Fin 2)) :=
    ∑ v ∈ s, (siteEnd v).toLinearMap ∘ₗ colourCharge V (specialUnitaryHom (Fin 2)) v
  have hΦ : ∀ X, Φ X = ∑ v ∈ s, siteEnd v (colourCharge V (specialUnitaryHom (Fin 2)) v X) :=
    fun X ↦ by simp [Φ]
  have h1 := isColourBasis_spinColour.sum_bilin_eq ht ((LinearMap.mul ℂ _).compl₁₂ Φ Φ)
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h1
  simp only [← hΦ]
  rw [h1]
  have h2 : ∀ a, Φ (spinColour a) = ∑ i, ∑ j, ((1 / 2 : ℂ) • SpinCover.pauli a) i j •
      partialSum e (fun v ↦ jwCd V (specialUnitaryHom (Fin 2)) v i *
        jwC V (specialUnitaryHom (Fin 2)) v j) n := fun a ↦ by
    have h3 : (spinColour a).val = (1 / 2 : ℂ) • SpinCover.pauli a := spinGen_one a
    rw [hΦ, hs]
    simp only [h3, colourCharge_apply, FermionFock.oneBody_apply, map_sum, map_smul, partialSum,
      jwCd_mul_jwC, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Matrix.smul_apply, smul_assoc]
  simp only [h2]
  rw [sum_pauli_sq fun i j ↦ partialSum e (fun v ↦
    jwCd V (specialUnitaryHom (Fin 2)) v i * jwC V (specialUnitaryHom (Fin 2)) v j) n, chargeSquare,
    SpinHalfChain.casimir]
  congr 3 <;> simp only [partialSum, SpinHalfChain.weight, Finset.sum_sub_distrib]

end YangMills

end LGT

end
