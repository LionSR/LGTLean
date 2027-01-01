/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.MatrixRepresentation
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Representation.Twirl.UnitaryCommutant
import Mathlib.RepresentationTheory.Maschke

/-!
# The invariants of tensor powers of the special unitary group

Schur–Weyl duality in the direction of the first fundamental theorem of invariant theory: a matrix
from `(ℂ^Ω)^{⊗J}` to `(ℂ^Ω)^{⊗I}`, `|I| = |J|`, that intertwines `U^{⊗J}` and `U^{⊗I}` for every
`U ∈ SU(Ω)` is a combination of the matrices `δ_{x, y ∘ σ}` of the matchings `σ : I ≃ J` of the
two families of factors (`Matrix.mem_span_matching`).

QICLean proves that an operator commuting with all unitary tensor powers commutes with the
commutant of the copy permutations
(`TensorPower.commute_of_mem_commutant_of_forall_unitary`). Here it is concluded, by Maschke's
theorem and the Jacobson density theorem, that such an operator is a combination of the copy
permutations (`PermutationRepresentation.mem_span_permOp_of_finite`), and the determinant is removed: a
unitary matrix is a scalar times a special unitary one, and the scalar acts by the same power on
both sides.

For `|I| ≠ |J|` the invariants of `SU(Ω)` also contain the determinants; see
`LGTLean/Rep/SpecialUnitaryInvariants.lean`.

The statements mention no gauge theory and move to QICLean.
-/

open Matrix

noncomputable section

namespace PermutationRepresentation

variable {G Y : Type*} [Group G] [Finite G] [Fintype Y] [DecidableEq Y]

open scoped MonoidAlgebra in
/-- **The double commutant of the permutation operators of a finite group**: a matrix commuting
with every matrix that commutes with the permutation operators is a combination of them. -/
theorem mem_span_permOp_of_finite (φ : G →* Equiv.Perm Y) {X : Matrix Y Y ℂ}
    (hX : ∀ Z : Matrix Y Y ℂ, (∀ g, Commute (permOp φ g) Z) → Commute X Z) :
    X ∈ Submodule.span ℂ (Set.range (permOp φ)) := by
  classical
  let ρ : Representation ℂ G (Y → ℂ) := mulVecRepresentation (permOp φ)
  have hρ : ∀ g (v : ρ.asModule), MonoidAlgebra.single g (1 : ℂ) • v = permOp φ g *ᵥ v :=
    fun g v ↦ (Representation.single_smul ρ (1 : ℂ) g v).trans (one_smul _ _)
  let f : Module.End (Module.End ℂ[G] ρ.asModule) ρ.asModule :=
    { toFun := fun v ↦ X *ᵥ v
      map_add' := fun v w ↦ mulVec_add X v w
      map_smul' := fun ψ v ↦ by
        let Z : Matrix Y Y ℂ := LinearMap.toMatrix' (ψ.restrictScalars ℂ : (Y → ℂ) →ₗ[ℂ] (Y → ℂ))
        have hZ : ∀ w : Y → ℂ, Z *ᵥ w = ψ w := fun w ↦ LinearMap.toMatrix'_mulVec _ w
        have hcomm : Commute X Z := hX Z fun g ↦ by
          refine mulVec_injective (funext fun w ↦ ?_)
          rw [← mulVec_mulVec, ← mulVec_mulVec, hZ, hZ]
          have h := ψ.map_smul (MonoidAlgebra.single g (1 : ℂ)) w
          exact ((congrArg ψ (hρ g w)).symm.trans (h.trans (hρ g (ψ w)))).symm
        have h : ∀ w : Y → ℂ, X *ᵥ (Z *ᵥ w) = Z *ᵥ (X *ᵥ w) := fun w ↦ by
          rw [mulVec_mulVec, mulVec_mulVec, hcomm.eq]
        exact (congrArg (X *ᵥ ·) (hZ v)).symm.trans ((h v).trans (hZ _)) }
  have : Module.Finite (Module.End ℂ[G] ρ.asModule) ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := ℂ[G]) (M := ρ.asModule) f
  have hspan : ∀ r : ℂ[G], ∃ T ∈ Submodule.span ℂ (Set.range (permOp φ)),
      ∀ v : ρ.asModule, r • v = T *ᵥ v := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, zero_mem _, fun v ↦ (zero_smul _ v).trans (zero_mulVec (α := ℂ) _).symm⟩
    | add r s hr hs =>
      obtain ⟨T, hT, hr⟩ := hr
      obtain ⟨T', hT', hs⟩ := hs
      refine ⟨T + T', add_mem hT hT', fun v ↦ (add_smul r s v).trans ?_⟩
      rw [hr, hs]
      exact (add_mulVec T T' v).symm
    | single g c =>
      exact ⟨c • permOp φ g, Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩), fun v ↦
        (Representation.single_smul ρ c g v).trans (smul_mulVec c _ _).symm⟩
  obtain ⟨T, hT, hr'⟩ := hspan r
  have hXT : X = T := mulVec_injective (funext fun v ↦
    (LinearMap.congr_fun hr v).symm.trans (hr' v))
  rwa [hXT]

end PermutationRepresentation

namespace Matrix

open TensorPower PermutationRepresentation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A unitary matrix is a scalar times a special unitary matrix. -/
theorem exists_smul_mem_specialUnitaryGroup {U : Matrix Ω Ω ℂ} (hU : U ∈ unitaryGroup Ω ℂ) :
    ∃ c : ℂ, ∃ W ∈ specialUnitaryGroup Ω ℂ, U = c • W := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exact ⟨1, 1, one_mem _, Subsingleton.elim _ _⟩
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq U.det (Fintype.card_pos (α := Ω))
    have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU)
    have hc1 : ‖c‖ = 1 := by
      rw [← hc, norm_pow] at hdet
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hdet
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc1
    refine ⟨c, c⁻¹ • U, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, by
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp hU]
      have : c⁻¹ * star c⁻¹ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hc1]
        simp
      rw [this, one_smul]
    · rw [det_smul, inv_pow, hc, inv_mul_cancel₀]
      exact fun h ↦ by simp [h] at hdet

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **The matrix of a matching** `σ : I ≃ J` of the tensor factors: `δ_{x, y ∘ σ}`. -/
def matching (Ω : Type*) [DecidableEq Ω] (σ : I ≃ J) : Matrix (I → Ω) (J → Ω) ℂ :=
  Matrix.of fun x y ↦ if ∀ i, x i = y (σ i) then 1 else 0

/-- **Schur–Weyl duality for `SU(Ω)`**: a matrix from `(ℂ^Ω)^{⊗J}` to `(ℂ^Ω)^{⊗I}`, with as many
factors on both sides, that intertwines the tensor powers of every special unitary matrix is a
combination of the matrices of the matchings of the factors. -/
theorem mem_span_matching (hcard : Fintype.card I = Fintype.card J)
    {X : Matrix (I → Ω) (J → Ω) ℂ}
    (hX : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * X = X * piKronecker fun _ : J ↦ U) :
    X ∈ Submodule.span ℂ (Set.range (matching (I := I) (J := J) Ω)) := by
  classical
  let e : I ≃ Fin (Fintype.card J) := (Fintype.equivFin I).trans (finCongr hcard)
  let e' : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let ε : (Fin (Fintype.card J) → Ω) ≃ (I → Ω) := (Equiv.arrowCongr e (Equiv.refl Ω)).symm
  let ε' : (Fin (Fintype.card J) → Ω) ≃ (J → Ω) := (Equiv.arrowCongr e' (Equiv.refl Ω)).symm
  have hpow : ∀ U : Matrix Ω Ω ℂ, tensorPow U = (piKronecker fun _ : I ↦ U).submatrix ε ε := by
    intro U
    ext x y
    rw [tensorPow_apply, submatrix_apply, piKronecker_apply]
    exact (e.prod_comp fun j ↦ U (x j) (y j)).symm
  have hpow' : ∀ U : Matrix Ω Ω ℂ, tensorPow U = (piKronecker fun _ : J ↦ U).submatrix ε' ε' := by
    intro U
    ext x y
    rw [tensorPow_apply, submatrix_apply, piKronecker_apply]
    exact (e'.prod_comp fun j ↦ U (x j) (y j)).symm
  have hU : ∀ U ∈ unitaryGroup Ω ℂ, Commute (X.submatrix ε ε') (tensorPow U) := by
    intro U hU
    obtain ⟨c, W, hW, rfl⟩ := exists_smul_mem_specialUnitaryGroup hU
    have hc : tensorPow (k := Fintype.card J) (c • W) = c ^ Fintype.card J • tensorPow W := by
      ext x y
      simp [tensorPow_apply, Finset.prod_mul_distrib]
    rw [hc]
    refine Commute.smul_right ?_ _
    change X.submatrix ε ε' * tensorPow W = tensorPow W * X.submatrix ε ε'
    conv_lhs => rw [hpow']
    rw [hpow, submatrix_mul_equiv, submatrix_mul_equiv, hX W hW]
  have h := mem_span_permOp_of_finite (copyPerm Ω (Fintype.card J)) (X := X.submatrix ε ε') fun Z hZ ↦
    commute_of_mem_commutant_of_forall_unitary hU Z hZ
  have h' := Submodule.apply_mem_span_image_of_mem_span
    ((reindexLinearEquiv ℂ ℂ ε ε').toLinearMap) h
  have hX' : reindexLinearEquiv ℂ ℂ ε ε' (X.submatrix ε ε') = X := by
    ext x y
    simp
  rw [LinearEquiv.coe_toLinearMap, hX'] at h'
  refine Submodule.span_mono ?_ h'
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  refine ⟨(e.trans σ⁻¹).trans e'.symm, ?_⟩
  ext x y
  change (if ∀ i, x i = y (((e.trans σ⁻¹).trans e'.symm) i) then (1 : ℂ) else 0) =
    permOp (copyPerm Ω (Fintype.card J)) σ (ε.symm x) (ε'.symm y)
  rw [permOp_apply_apply]
  congr 1
  rw [eq_iff_iff, funext_iff]
  constructor
  · intro h j
    have := h (e.symm j)
    simpa [ε, ε', Equiv.arrowCongr] using this.symm
  · intro h i
    have := h (e i)
    simpa [ε, ε', Equiv.arrowCongr] using this.symm

end Matrix
