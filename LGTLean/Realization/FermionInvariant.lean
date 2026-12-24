/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionEmbedding
import LGTLean.Realization.FermionFockHilbert
import LGTLean.Realization.FermionFockMinors
import LGTLean.Realization.FermionGaussian.BondContraction
import LGTLean.Realization.VectorIntegral
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# Invariant vectors of fermionic Fock spaces

Let a group `G` act linearly on a finite set of fermionic modes, by the matrices `R(g)`, and let
`Λ(R(g))` be the action on the Fock space (`LGT.FermionFock.chargeHom`).

* **The dimension of the space of invariant vectors.** For a compact group and a continuous
  representation it is `∫ det(1 + R(g)) dg` (`LGT.FermionFock.finrank_invariants_eq_integral`),
  because `tr Λ(M) = det(1 + M)` (`LGT.FermionFock.trace_secondQ`).
* **Pairs of a representation and its contragredient.** For any group and any representation `D` on
  the modes `n`, the invariant vectors of `Λ(D ⊕ D^∨)` on two copies of the modes are the operators
  on one copy that commute with `Λ(D(g))` (`LGT.FermionFock.invariantsEquivCommutant`). The
  operator `K` is the vector `Σ_S K|S⟩ ⊠ |S⟩` (`LGT.FermionFock.pairVector`).
* If the matrices `D(g)` are closed under transposition, as for a defining representation of `U(N)`
  or `SU(N)`, then the invariant vectors of `D ⊕ D^∨` and of `D^∨ ⊕ D` are the same
  (`LGT.FermionFock.invariants_dualHom_comm`).

These are the spaces `𝒮_e`, `𝒮_o` of the link ends in the transfer matrix of a gauged fermionic
projected entangled pair state. Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115,
`SU2PEPS.tex`, lines 1337–1351, for `SU(2)` and one doublet. The statements for any group and any
number of modes are not in the source.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix MeasureTheory

open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionFock

/-! ### The trace of a second quantized map -/

section Trace

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The matrix entries of `Λ(M)` in the occupation basis are the minors of `M`. -/
theorem repr_secondQ_basis (M : Matrix n n ℂ) {k : ℕ} {S T : Finset n} (hS : S.card = k)
    (hT : T.card = k) :
    (basis n).repr (secondQ M (basis n S)) T =
      (M.submatrix (T.orderEmbOfFin hT) (S.orderEmbOfFin hS)).det := by
  subst hS
  rw [secondQ_basis, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (⟨T, hT⟩ : Set.powersetCard n S.card)]
  · simp
  · intro T' _ hT'
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, smul_zero]
    exact fun h ↦ hT' (Subtype.ext h.symm)
  · simp

/-- `Λ(M)` preserves the number of particles. -/
theorem repr_secondQ_basis_of_card_ne (M : Matrix n n ℂ) {S T : Finset n} (h : S.card ≠ T.card) :
    (basis n).repr (secondQ M (basis n S)) T = 0 := by
  rw [secondQ_basis, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun T' _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, smul_zero]
  rintro rfl
  exact h T'.property.symm

/-- In the occupation basis the matrix of `Λ(Mᵀ)` is the transpose of that of `Λ(M)`. -/
theorem repr_secondQ_transpose_basis (M : Matrix n n ℂ) (S T : Finset n) :
    (basis n).repr (secondQ Mᵀ (basis n S)) T = (basis n).repr (secondQ M (basis n T)) S := by
  by_cases h : S.card = T.card
  · rw [repr_secondQ_basis Mᵀ h rfl, repr_secondQ_basis M rfl h, ← det_transpose]
    rfl
  · rw [repr_secondQ_basis_of_card_ne _ h, repr_secondQ_basis_of_card_ne _ (Ne.symm h)]

/-- **The trace of a second quantized linear map is `det(1 + M)`.** -/
theorem trace_secondQ (M : Matrix n n ℂ) : LinearMap.trace ℂ _ (secondQ M) = (1 + M).det := by
  have h1 : (1 + M).det = ∑ s : Finset n,
      (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
    rw [add_comm]
    have h2 := (detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ).map_add_univ (fun i ↦ M i)
      fun i ↦ (1 : Matrix n n ℂ) i
    refine (show (M + 1).det = _ from h2).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    exact det_piecewise_one_eq_submatrix_det M s
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ (basis n), Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [diag_apply, LinearMap.toMatrix_apply, repr_secondQ_basis M rfl rfl,
    ← det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv]
  rfl

end Trace

/-! ### The dimension of the space of invariant vectors -/

/-- **The dimension of the space of invariant vectors of a compact group is the integral of the
character.** -/
theorem finrank_invariants_eq_integral_trace {G V : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hρ : ∀ φ : Module.Dual ℂ (Module.End ℂ V), Continuous fun g ↦ φ (ρ g)) :
    (Module.finrank ℂ ρ.invariants : ℂ) = ∫ g, LinearMap.trace ℂ V (ρ g) ∂μ := by
  have hb : ManyBody.CoordBounded fun g ↦ ρ g := fun φ ↦
    ManyBody.CoordBounded.of_continuous (hρ φ) LinearMap.id
  have hi := hb.coordIntegrable (μ := μ)
  let P := ManyBody.vectorIntegral μ fun g ↦ ρ g
  have hP : LinearMap.IsProj ρ.invariants P := by
    refine ⟨fun v ↦ (Representation.mem_invariants ρ _).mpr fun h ↦ ?_, fun v hv ↦ ?_⟩
    · refine Module.forall_dual_apply_eq_zero_iff ℂ _ |>.mp ?_ |> sub_eq_zero.mp
      intro φ
      have h1 := ManyBody.apply_vectorIntegral hi
        (φ ∘ₗ LinearMap.applyₗ v : Module.End ℂ V →ₗ[ℂ] ℂ)
      have h2 := ManyBody.apply_vectorIntegral hi
        (φ ∘ₗ ρ h ∘ₗ LinearMap.applyₗ v : Module.End ℂ V →ₗ[ℂ] ℂ)
      rw [map_sub, sub_eq_zero]
      refine h2.trans (Eq.trans ?_ h1.symm)
      refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_))
        (integral_mul_left_eq_self (fun g ↦ φ (ρ g v)) h)
      change φ (ρ h (ρ g v)) = φ (ρ (h * g) v)
      rw [map_mul]
      rfl
    · refine Module.forall_dual_apply_eq_zero_iff ℂ _ |>.mp ?_ |> sub_eq_zero.mp
      intro φ
      have h1 := ManyBody.apply_vectorIntegral hi
        (φ ∘ₗ LinearMap.applyₗ v : Module.End ℂ V →ₗ[ℂ] ℂ)
      rw [map_sub, sub_eq_zero]
      refine h1.trans ((integral_congr_ae (.of_forall fun g ↦ ?_)).trans
        ((integral_const (φ v)).trans (by simp)))
      exact congrArg φ ((Representation.mem_invariants ρ _).mp hv g)
  rw [← hP.trace]
  exact ManyBody.apply_vectorIntegral hi (LinearMap.trace ℂ V)

/-- The action of a group on the modes, as a representation on the Fock space. -/
def fockRep {G n : Type*} [Group G] [Fintype n] [DecidableEq n] (R : G →* Matrix n n ℂ) :
    Representation ℂ G (Fock n) :=
  chargeHom R

theorem mem_invariants_fockRep_iff {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
    {R : G →* Matrix n n ℂ} {v : Fock n} :
    v ∈ (fockRep R).invariants ↔ ∀ g, secondQ (R g) v = v :=
  Representation.mem_invariants _ _

/-- The direct sum of two representations, on two sets of modes. -/
def pairHom {G m k : Type*} [Group G] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (R : G →* Matrix m m ℂ) (R' : G →* Matrix k k ℂ) : G →* Matrix (m ⊕ k) (m ⊕ k) ℂ where
  toFun g := fromBlocks (R g) 0 0 (R' g)
  map_one' := by rw [map_one, map_one, fromBlocks_one]
  map_mul' g h := by simp [fromBlocks_multiply]

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **The dimension of the space of the vectors of a Fock space that are invariant under a compact
group is `∫ det(1 + R(g)) dg`.** -/
theorem finrank_invariants_eq_integral {n : Type*} [Fintype n] [DecidableEq n]
    {R : G →* Matrix n n ℂ} (hR : Continuous R) :
    (Module.finrank ℂ (fockRep R).invariants : ℂ) = ∫ g, (1 + R g).det ∂μ := by
  have hφ : ∀ φ : Module.Dual ℂ (Module.End ℂ (Fock n)),
      Continuous fun g ↦ φ (fockRep R g) := fun φ ↦ by
    let b := Module.finBasis ℂ (Fock n)
    have h : ∀ X : Module.End ℂ (Fock n), φ X = ∑ i, φ ((b.coord i).smulRight (X (b i))) :=
      fun X ↦ by
        rw [← map_sum]
        refine congrArg φ (b.ext fun j ↦ ?_)
        rw [LinearMap.sum_apply, Finset.sum_eq_single j]
        · rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_same, one_smul]
        · intro i _ hij
          rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hij, zero_smul]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    rw [show (fun g ↦ φ (fockRep R g)) = fun g ↦ ∑ i, φ ((b.coord i).smulRight (fockRep R g (b i)))
      from funext fun g ↦ h _]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    let L : Fock n →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.smulRightₗ (b.coord i)
    exact (LinearMap.toContinuousLinearMap L).continuous.comp
      ((continuous_secondQ_apply (b i)).comp hR)
  rw [finrank_invariants_eq_integral_trace (μ := μ) (fockRep R) hφ]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  let := LinearOrder.lift' _ (Fintype.equivFin n).injective
  change LinearMap.trace ℂ (Fock n) (secondQ (R g)) = _
  convert trace_secondQ (R g)

/-- For a pair of representations the integrand is the product. -/
theorem finrank_invariants_pairHom_eq_integral {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {R : G →* Matrix m m ℂ} {R' : G →* Matrix k k ℂ}
    (hR : Continuous R) (hR' : Continuous R') :
    (Module.finrank ℂ (fockRep (pairHom R R')).invariants : ℂ) =
      ∫ g, (1 + R g).det * (1 + R' g).det ∂μ := by
  rw [finrank_invariants_eq_integral (μ := μ)
    (hR.matrix_fromBlocks continuous_const continuous_const hR')]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change (1 + fromBlocks (R g) 0 0 (R' g)).det = _
  rw [← fromBlocks_one, fromBlocks_add, zero_add, zero_add, det_fromBlocks_zero₂₁]

end Compact

/-! ### A representation and its contragredient -/

section Pair

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **An operator `K` as a vector `Σ_S K|S⟩ ⊠ |S⟩`** of the Fock space of two copies of the modes.
Source: arXiv:1607.08115, lines 1298–1310, for the transfer operators as vectors. -/
def pairVector : Module.End ℂ (Fock n) ≃ₗ[ℂ] Fock (n ⊕ n) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    (∑ S : Finset n, ((prodVec : Fock n →ₗ[ℂ] _).flip (basis n S)) ∘ₗ LinearMap.applyₗ (basis n S))
    (by
      refine (injective_iff_map_eq_zero _).mpr fun K hK ↦ ?_
      have h1 : ∑ S : Finset n, K (basis n S) ⊗ₜ[ℂ] basis n S = 0 := by
        refine (FermionFock.prodEquiv n n).injective ?_
        rw [map_sum, map_zero, ← hK, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun S _ ↦ FermionFock.prodEquiv_tmul _ _
      refine (basis n).ext fun S ↦ ?_
      have h2 := TensorProduct.sum_tmul_basis_right_eq_zero (basis n)
        (Finsupp.equivFunOnFinite.symm fun S ↦ K (basis n S))
        (by
          rw [Finsupp.sum_fintype _ _ fun i ↦ TensorProduct.zero_tmul _ (basis n i)]
          exact h1)
      exact DFunLike.congr_fun h2 S)
    (by
      have : FiniteDimensional ℂ (Fock n) := Module.Basis.finiteDimensional_of_finite (basis n)
      rw [Module.finrank_linearMap, finrank_fock, finrank_fock, Fintype.card_sum, pow_add])

theorem pairVector_apply (K : Module.End ℂ (Fock n)) :
    pairVector K = ∑ S : Finset n, prodVec (K (basis n S)) (basis n S) := by
  change (∑ S : Finset n, _ : _ →ₗ[ℂ] _) K = _
  rw [LinearMap.sum_apply]
  rfl

/-- **A transformation of the two copies of the modes** acts on operators from the left and, with
the transposed matrix, from the right. -/
theorem secondQ_fromBlocks_pairVector (A B : Matrix n n ℂ) (K : Module.End ℂ (Fock n)) :
    secondQ (fromBlocks A 0 0 B) (pairVector K) = pairVector (secondQ A * K * secondQ Bᵀ) := by
  have h1 : ∀ (M : Matrix n n ℂ) S, secondQ M (basis n S) =
      ∑ T, (basis n).repr (secondQ M (basis n S)) T • basis n T := fun M S ↦
    ((basis n).sum_repr _).symm
  rw [pairVector_apply, pairVector_apply, map_sum]
  simp only [secondQ_fromBlocks_prodVec, mul_apply_eq_comp]
  conv_lhs => enter [2, S]; rw [h1 B S, map_sum]
  conv_rhs => enter [2, S]; rw [h1 Bᵀ S, map_sum, map_sum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  rw [repr_secondQ_transpose_basis, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply]

variable {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- The operators on the Fock space that commute with the action of the group. -/
def fockCommutant : Subalgebra ℂ (Module.End ℂ (Fock n)) :=
  Subalgebra.centralizer ℂ (Set.range fun g ↦ secondQ (D g))

variable {D}

theorem mem_fockCommutant_iff {K : Module.End ℂ (Fock n)} :
    K ∈ fockCommutant D ↔ ∀ g, secondQ (D g) * K = K * secondQ (D g) :=
  Set.forall_mem_range

/-- **The vector of an operator is invariant under `D ⊕ D^∨` if and only if the operator commutes
with the action of the group.** -/
theorem pairVector_mem_invariants_iff {K : Module.End ℂ (Fock n)} :
    pairVector K ∈ (fockRep (pairHom D (dualHom D))).invariants ↔ K ∈ fockCommutant D := by
  rw [mem_invariants_fockRep_iff, mem_fockCommutant_iff]
  refine forall_congr' fun g ↦ ?_
  change secondQ (fromBlocks (D g) 0 0 (dualHom D g)) (pairVector K) = _ ↔ _
  have h1 : secondQ (D g⁻¹) * secondQ (D g) = 1 := by
    rw [← secondQ_mul, ← map_mul, inv_mul_cancel, map_one, secondQ_one]
  have h2 : secondQ (D g) * secondQ (D g⁻¹) = 1 := by
    rw [← secondQ_mul, ← map_mul, mul_inv_cancel, map_one, secondQ_one]
  rw [secondQ_fromBlocks_pairVector, dualHom_apply, transpose_transpose,
    pairVector.injective.eq_iff]
  constructor <;> intro h
  · conv_rhs => rw [← h, mul_assoc, h1, mul_one]
  · rw [h, mul_assoc, h2, mul_one]

variable (D) in
/-- **The invariant vectors of `Λ(D ⊕ D^∨)` are the operators that commute with `Λ(D)`**, for every
group and every representation `D` on finitely many modes. -/
def invariantsEquivCommutant :
    fockCommutant D ≃ₗ[ℂ] (fockRep (pairHom D (dualHom D))).invariants :=
  LinearEquiv.ofSubmodules pairVector (Subalgebra.toSubmodule (fockCommutant D)) _ (by
    ext v
    rw [Submodule.mem_map_equiv, Subalgebra.mem_toSubmodule, ← pairVector_mem_invariants_iff,
      LinearEquiv.apply_symm_apply])

/-- **If the matrices `D(g)` are closed under transposition, then the invariant vectors of
`D ⊕ D^∨` and of `D^∨ ⊕ D` are the same.** Source: arXiv:1607.08115, lines 1339–1346, `𝒮_e = 𝒮_o`
for `SU(2)`. -/
theorem invariants_dualHom_comm (hD : ∀ g, ∃ h, D h = (D g)ᵀ) :
    (fockRep (pairHom D (dualHom D))).invariants =
      (fockRep (pairHom (dualHom D) D)).invariants := by
  have key : ∀ g, ∃ h, D h = dualHom D g ∧ dualHom D h = D g := fun g ↦ by
    obtain ⟨h, hh⟩ := hD g⁻¹
    refine ⟨h, hh, ?_⟩
    have h1 : D g * (D h)ᵀ = 1 := by
      rw [hh, transpose_transpose, ← map_mul, mul_inv_cancel, map_one]
    have h2 : (D h)ᵀ * (D h⁻¹)ᵀ = 1 := by
      rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
    exact (left_inv_eq_right_inv h1 h2).symm
  ext v
  rw [mem_invariants_fockRep_iff, mem_invariants_fockRep_iff]
  constructor <;> intro hv g <;> obtain ⟨h, h1, h2⟩ := key g
  · have := hv h
    change secondQ (fromBlocks (D h) 0 0 (dualHom D h)) v = v at this
    rw [h1, h2] at this
    exact this
  · have := hv h
    change secondQ (fromBlocks (dualHom D h) 0 0 (D h)) v = v at this
    rw [h1, h2] at this
    exact this

end Pair

end FermionFock

end LGT

end
