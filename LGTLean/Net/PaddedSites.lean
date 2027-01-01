/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.NearProductState
import LGTLean.Net.PoissonWordOmissionSites
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.RootChannel
import QICLean.Channel.Schmidt.SurprisalMoment
import QICLean.ManyBody.Sites.RegionExpectation

/-!
# Sites with an additional tensor factor in a fixed state

Let the space of every site `v` of a finite system be a product, `Z_v ≃ X_v × Y_v` on the basis
labels. For a vector `Ω` of the system with the sites `X_v` and a configuration `y₀` of the `Y_v`
we consider the **padded vector** `Ω' = Ω ⊗ |y₀⟩` (`ManyBody.paddedVector`), and for an operator
`A` the operator `A ⊗ 1` (`ManyBody.padOperator`).

* The state of `Ω'` on a region is that of `Ω`, with the state `|y₀⟩` of the additional factors. So
  the entropies, the mutual informations and the tails of the spectra are the same
  (`ManyBody.regionEntropy_paddedVector`, `ManyBody.regionMutualInformation_paddedVector`,
  `ManyBody.surprisalTail_paddedVector`).
* The region expectation is a normalized partial trace, and commutes with `A ↦ A ⊗ 1`
  (`ManyBody.regionExpectation_padOperator` in `LGTLean.Net.PoissonWordOmissionSites`).
* If the state of `Ω'` on two regions is close to a product state, so is that of `Ω`, with the same
  error: the partial trace over the additional factors maps product states to product states
  (`ManyBody.IsNearProduct.of_paddedVector`).

This makes the dimensions of all sites equal, without a change of any of these quantities.

This file mentions no gauge theory and belongs in QICLean.
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### Spectra with additional zeros -/

section Spectra

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem sum_eigenvalues_eq_sum_roots {A : Matrix m m ℂ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ∑ i, φ (hA.eigenvalues i) = (A.charpoly.roots.map fun z : ℂ ↦ φ z.re).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp

/-- **The spectra of `A B` and `B A`** agree up to zeros: sums of a function that vanishes at zero
are the same. -/
theorem sum_eigenvalues_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) (hAB : (A * B).IsHermitian)
    (hBA : (B * A).IsHermitian) {φ : ℝ → ℝ} (hφ : φ 0 = 0) :
    ∑ i, φ (hAB.eigenvalues i) = ∑ i, φ (hBA.eigenvalues i) := by
  rw [sum_eigenvalues_eq_sum_roots, sum_eigenvalues_eq_sum_roots]
  have hroots : (Polynomial.X ^ Fintype.card n * (A * B).charpoly).roots =
      (Polynomial.X ^ Fintype.card m * (B * A).charpoly).roots := by
    rw [Matrix.charpoly_mul_comm']
  rw [Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X] at hroots
  have key := congrArg (fun s ↦ (Multiset.map (fun z : ℂ ↦ φ z.re) s).sum) hroots
  simpa only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, hφ, smul_zero, zero_add]
    using key

end Spectra

/-! ### The configurations -/

section Split

variable {ι : Type*} {X Y Z : ι → Type*} (ε : ∀ i, Z i ≃ X i × Y i)

theorem splitSites_apply (c : ∀ i, Z i) :
    splitSites ε c = (fun i ↦ (ε i (c i)).1, fun i ↦ (ε i (c i)).2) := rfl

end Split

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y Z : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] [∀ v, DecidableEq (Z v)]
  (ε : ∀ v, Z v ≃ X v × Y v)

/-- The configurations of a region as pairs. -/
def splitRegion (D : Finset V) : RegionConfig Z D ≃ RegionConfig X D × RegionConfig Y D :=
  splitSites fun v : {v // v ∈ D} ↦ ε v

/-- The configurations outside a region as pairs. -/
def splitCompl (D : Finset V) : ComplConfig Z D ≃ ComplConfig X D × ComplConfig Y D :=
  splitSites fun v : {v // v ∉ D} ↦ ε v

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] [∀ v, DecidableEq (Z v)] in
theorem splitSites_cutEquiv_symm (D : Finset V) (a : RegionConfig Z D) (d : ComplConfig Z D) :
    splitSites ε ((cutEquiv Z D).symm (a, d)) =
      ((cutEquiv X D).symm ((splitRegion ε D a).1, (splitCompl ε D d).1),
        (cutEquiv Y D).symm ((splitRegion ε D a).2, (splitCompl ε D d).2)) := by
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) <;>
  · rw [splitSites_apply]
    by_cases hv : v ∈ D
    · dsimp only
      rw [cutEquiv_symm_apply_mem _ _ hv, cutEquiv_symm_apply_mem _ _ hv]
      rfl
    · dsimp only
      rw [cutEquiv_symm_apply_not_mem _ _ hv, cutEquiv_symm_apply_not_mem _ _ hv]
      rfl

/-- The part of a configuration on a region. -/
def regionPart (y : ∀ v, Y v) (D : Finset V) : RegionConfig Y D := fun v ↦ y v.val

/-- The part of a configuration outside a region. -/
def complPart (y : ∀ v, Y v) (D : Finset V) : ComplConfig Y D := fun v ↦ y v.val

/-! ### The padded vector -/

/-- **The padded vector** `Ω ⊗ |y₀⟩`. -/
def paddedVector (y₀ : ∀ v, Y v) (Ω : EuclideanSpace ℂ (∀ v, X v)) :
    EuclideanSpace ℂ (∀ v, Z v) :=
  WithLp.toLp 2 fun c ↦ if (splitSites ε c).2 = y₀ then Ω (splitSites ε c).1 else 0

variable {ε} {y₀ : ∀ v, Y v} {Ω : EuclideanSpace ℂ (∀ v, X v)}

theorem norm_paddedVector : ‖paddedVector ε y₀ Ω‖ = ‖Ω‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← (splitSites ε).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y₀]
  · simp [paddedVector]
  · intro y _ hy
    simp [paddedVector, hy]
  · simp

/-- **The state of the padded vector** on a region: that of `Ω`, in the state `y₀` of the additional
factors. -/
theorem regionState_paddedVector (D : Finset V) (a b : RegionConfig Z D) :
    regionState (paddedVector ε y₀ Ω) D a b =
      if (splitRegion ε D a).2 = regionPart y₀ D ∧ (splitRegion ε D b).2 = regionPart y₀ D then
        regionState Ω D (splitRegion ε D a).1 (splitRegion ε D b).1 else 0 := by
  have hcut : ∀ (y : RegionConfig Y D) (d : ComplConfig Y D),
      (cutEquiv Y D).symm (y, d) = y₀ ↔ y = regionPart y₀ D ∧ d = complPart y₀ D := by
    intro y d
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
    rfl
  simp only [regionState, regionMatrix_apply, vecMulVec_apply, Pi.star_apply, paddedVector,
    splitSites_cutEquiv_symm, hcut]
  rw [← (splitCompl ε D).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases ha : (splitRegion ε D a).2 = regionPart y₀ D
  · by_cases hb : (splitRegion ε D b).2 = regionPart y₀ D
    · simp only [ha, hb, true_and, and_self, ite_true]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (complPart y₀ D)]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · simp [hb]
  · simp [ha]

/-- The matrix of the isometry `x ↦ (x, y₀)`. -/
private def padIsometry (ε : ∀ v, Z v ≃ X v × Y v) (y₀ : ∀ v, Y v) (D : Finset V) :
    Matrix (RegionConfig Z D) (RegionConfig X D) ℂ :=
  Matrix.of fun a x ↦ if splitRegion ε D a = (x, regionPart y₀ D) then 1 else 0

theorem regionState_paddedVector_eq_mul (D : Finset V) :
    regionState (paddedVector ε y₀ Ω) D =
      (padIsometry ε y₀ D * regionState Ω D) * (padIsometry ε y₀ D)ᴴ := by
  ext a b
  rw [regionState_paddedVector, Matrix.mul_apply]
  simp only [Matrix.mul_apply, padIsometry, of_apply, conjTranspose_apply, Prod.ext_iff]
  by_cases ha : (splitRegion ε D a).2 = regionPart y₀ D <;>
    by_cases hb : (splitRegion ε D b).2 = regionPart y₀ D <;>
      simp [ha, hb, apply_ite star, Finset.sum_ite_eq]

theorem padIsometry_conjTranspose_mul_self (D : Finset V) :
    (padIsometry ε y₀ D)ᴴ * padIsometry ε y₀ D = 1 := by
  ext x x'
  rw [Matrix.mul_apply, ← (splitRegion ε D).symm.sum_comp,
    Finset.sum_eq_single (x, regionPart y₀ D)]
  · simp [padIsometry, Matrix.one_apply]
  · intro p _ hp
    simp [padIsometry, hp]
  · simp

/-- Sums over the spectrum of the state of the padded vector. -/
theorem sum_eigenvalues_paddedVector (D : Finset V) {φ : ℝ → ℝ} (hφ : φ 0 = 0) :
    ∑ i, φ ((regionState_isHermitian D (paddedVector ε y₀ Ω)).eigenvalues i) =
      ∑ i, φ ((regionState_isHermitian D Ω).eigenvalues i) := by
  have e1 := regionState_paddedVector_eq_mul (ε := ε) (y₀ := y₀) (Ω := Ω) D
  have e2 : (padIsometry ε y₀ D)ᴴ * (padIsometry ε y₀ D * regionState Ω D) = regionState Ω D := by
    rw [← Matrix.mul_assoc, padIsometry_conjTranspose_mul_self, Matrix.one_mul]
  have h1 := regionState_isHermitian D (paddedVector ε y₀ Ω)
  have h2 := regionState_isHermitian D Ω
  have key := sum_eigenvalues_mul_comm (padIsometry ε y₀ D * regionState Ω D)
    (padIsometry ε y₀ D)ᴴ (e1 ▸ h1) (e2.symm ▸ h2) hφ
  rw [sum_eigenvalues_eq_sum_roots, sum_eigenvalues_eq_sum_roots] at key ⊢
  rwa [← e1, e2] at key

theorem regionEntropy_paddedVector (D : Finset V) :
    regionEntropy (paddedVector ε y₀ Ω) D = regionEntropy Ω D :=
  sum_eigenvalues_paddedVector D Real.negMulLog_zero

theorem regionMutualInformation_paddedVector (D E : Finset V) :
    regionMutualInformation (paddedVector ε y₀ Ω) D E = regionMutualInformation Ω D E := by
  simp only [regionMutualInformation, regionEntropy_paddedVector]

theorem surprisalTail_paddedVector (D : Finset V) (S w : ℝ) :
    Entropy.surprisalTail (regionState_isHermitian D (paddedVector ε y₀ Ω)).eigenvalues S w =
      Entropy.surprisalTail (regionState_isHermitian D Ω).eigenvalues S w :=
  sum_eigenvalues_paddedVector D (φ := fun p ↦ if w < |-Real.log p - S| then p else 0) (by simp)

/-! ### Product states -/

/-- The partial trace over the additional factors of a region. -/
private def padTrace (ε : ∀ v, Z v ≃ X v × Y v) (D : Finset V)
    (α : Matrix (RegionConfig Z D) (RegionConfig Z D) ℂ) :
    Matrix (RegionConfig X D) (RegionConfig X D) ℂ :=
  partialTraceRight (α.submatrix (splitRegion ε D).symm (splitRegion ε D).symm)

/-- **Removing the additional factors** keeps the distance from the product states. -/
theorem IsNearProduct.of_paddedVector {D J : Finset V} (hDJ : Disjoint D J) (hΩ : ‖Ω‖ = 1) {δ : ℝ}
    (h : IsNearProduct (paddedVector ε y₀ Ω) (D ∪ J) D J δ) : IsNearProduct Ω (D ∪ J) D J δ := by
  obtain ⟨hD, hJ, α, γ, hα, hγ, hα1, hγ1, hd⟩ := h
  have htr : ∀ {E : Finset V} (α : Matrix (RegionConfig Z E) (RegionConfig Z E) ℂ),
      (padTrace ε E α).trace = α.trace := fun α ↦ by
    rw [padTrace, trace_partialTraceRight, trace_submatrix_equiv]
  refine ⟨hD, hJ, padTrace ε D α, padTrace ε J γ, (hα.submatrix _).partialTraceRight,
    (hγ.submatrix _).partialTraceRight, by rw [htr, hα1], by rw [htr, hγ1], ?_⟩
  have hprodH : (productMatrix hD hJ α γ).PosSemidef := by
    rw [productMatrix_eq_submatrix hDJ]
    exact (hα.kronecker hγ).submatrix _
  have hprod1 : (productMatrix hD hJ α γ).trace = 1 := by
    rw [productMatrix_eq_submatrix hDJ, trace_submatrix_equiv, trace_kronecker, hα1, hγ1, one_mul]
  have hΩ' : ‖paddedVector ε y₀ Ω‖ = 1 := norm_paddedVector.trans hΩ
  set e := (splitRegion ε (D ∪ J)).symm
  have h1 : padTrace ε (D ∪ J) (regionState (paddedVector ε y₀ Ω) (D ∪ J)) =
      regionState Ω (D ∪ J) := by
    ext x x'
    rw [padTrace, partialTraceRight_apply, Finset.sum_eq_single (regionPart y₀ (D ∪ J))]
    · simp only [submatrix_apply, regionState_paddedVector, Equiv.apply_symm_apply, and_self,
        ite_true]
    · intro y _ hy
      simp only [submatrix_apply, regionState_paddedVector, Equiv.apply_symm_apply, hy, and_self,
        ite_false]
    · simp
  have h2 : padTrace ε (D ∪ J) (productMatrix hD hJ α γ) =
      productMatrix hD hJ (padTrace ε D α) (padTrace ε J γ) := by
    ext x x'
    simp only [padTrace, partialTraceRight_apply, productMatrix, of_apply, submatrix_apply]
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
      ← (regionUnionEquiv (β := Y) hDJ).sum_comp]
    rfl
  rw [← h1, ← h2]
  refine (traceDistance_partialTraceRight_le ((regionState_isHermitian _ _).submatrix _)
    (hprodH.isHermitian.submatrix _) ?_).trans
      ((traceDistance_submatrix_equiv e (regionState_isHermitian _ _) hprodH.isHermitian).trans_le
        hd)
  rw [trace_submatrix_equiv, trace_submatrix_equiv, trace_regionState_eq_one hΩ', hprod1]

/-! ### Operators -/

theorem padOperator_eq_ite (A : Matrix (∀ v, X v) (∀ v, X v) ℂ) (a b : ∀ v, Z v) :
    padOperator ε A a b = if (splitSites ε a).2 = (splitSites ε b).2 then
      A (splitSites ε a).1 (splitSites ε b).1 else 0 := by
  rw [padOperator_apply, mul_ite, mul_one, mul_zero]
  exact if_congr funext_iff.symm rfl rfl

theorem padOperator_mulVec_paddedVector {A : Matrix (∀ v, X v) (∀ v, X v) ℂ}
    (hA : A *ᵥ WithLp.ofLp Ω = 0) :
    padOperator ε A *ᵥ WithLp.ofLp (paddedVector ε y₀ Ω) = 0 := by
  funext a
  rw [mulVec, dotProduct, ← (splitSites ε).symm.sum_comp, Fintype.sum_prod_type]
  have h1 := congrFun hA (splitSites ε a).1
  rw [mulVec, dotProduct] at h1
  simp only [padOperator_eq_ite, paddedVector, WithLp.ofLp_toLp, Equiv.apply_symm_apply]
  by_cases ha : (splitSites ε a).2 = y₀
  · refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) h1
    rw [Finset.sum_eq_single y₀]
    · rw [ite_eq_left ha, ite_eq_left rfl]
    · intro y _ hy
      rw [ite_eq_right hy, mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = y₀
    · rw [ite_eq_right fun h ↦ ha (h.trans hy), zero_mul]
    · rw [ite_eq_right hy, mul_zero]

/-! ### The constraints that fix the additional factors -/

variable (ε y₀) in
/-- **The constraint** `1 - |y₀(v)⟩⟨y₀(v)|` on the additional factor of the site `v`. -/
def padConstraint (v : V) : Matrix (∀ v, Z v) (∀ v, Z v) ℂ :=
  Matrix.diagonal fun c ↦ if (ε v (c v)).2 = y₀ v then 0 else 1

theorem padConstraint_nonneg (v : V) : 0 ≤ padConstraint ε y₀ v :=
  nonneg_iff_posSemidef.2 (posSemidef_diagonal_iff.2 fun c ↦ by split_ifs <;> simp)

theorem padConstraint_le_one (v : V) : padConstraint ε y₀ v ≤ 1 := by
  rw [← sub_nonneg, ← diagonal_one, padConstraint, diagonal_sub]
  exact nonneg_iff_posSemidef.2 (posSemidef_diagonal_iff.2 fun c ↦ by split_ifs <;> simp)

theorem padConstraint_mulVec (v : V) :
    padConstraint ε y₀ v *ᵥ WithLp.ofLp (paddedVector ε y₀ Ω) = 0 := by
  funext a
  rw [padConstraint, mulVec_diagonal]
  by_cases ha : (splitSites ε a).2 = y₀
  · have h1 : (ε v (a v)).2 = y₀ v := congrFun ha v
    simp [h1]
  · simp [paddedVector, ha]

theorem regionExpectation_padConstraint {D : Finset V} {v : V} (hv : v ∈ D)
    [∀ v, Nonempty (Z v)] : regionExpectation D (padConstraint ε y₀ v) = padConstraint ε y₀ v := by
  refine regionExpectation_of_mem_supportedOperators ⟨fun σ τ ⟨u, _, hu⟩ ↦ ?_,
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · exact diagonal_apply_ne _ fun h ↦ hu (congrFun h u)
  · simp only [padConstraint, diagonal_apply]
    have h5 : σ = τ ↔ σ' = τ' := by
      constructor <;> intro h <;> funext u <;> by_cases hu : u ∈ D
      · rw [← h1 u hu, ← h2 u hu, h]
      · exact h4 u hu
      · rw [h1 u hu, h2 u hu, h]
      · exact h3 u hu
    simp only [h5, h1 v hv]

/-- **The gap of the padded constraints.** If `g (1 - |Ω⟩⟨Ω|) ≤ Q`, `Q ≥ 0` and `g ≤ 1`, then
`g (1 - |Ω'⟩⟨Ω'|) ≤ Q ⊗ 1 + ∑_v (1 - |y₀(v)⟩⟨y₀(v)|)`. -/
theorem padded_gap {Q : Matrix (∀ v, X v) (∀ v, X v) ℂ} (hQ : 0 ≤ Q) {g : ℝ} (hg : g ≤ 1)
    (h : (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Q) :
    (g : ℂ) • (1 - vecMulVec (WithLp.ofLp (paddedVector ε y₀ Ω))
      (star (WithLp.ofLp (paddedVector ε y₀ Ω)))) ≤
        padOperator ε Q + ∑ v, padConstraint ε y₀ v := by
  classical
  let e₀ : (∀ v, Y v) → ℂ := fun y ↦ if y = y₀ then 1 else 0
  let e₁ : (∀ v, Y v) → ℂ := fun y ↦ if y = y₀ then 0 else 1
  let k : (∀ v, Y v) → ℂ := fun y ↦ (∑ v, if y v = y₀ v then (0 : ℂ) else 1) - g * e₁ y
  have hk : ∀ y, 0 ≤ k y := fun y ↦ by
    by_cases hy : y = y₀
    · simp [k, e₁, hy]
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
      have h1 : (1 : ℂ) ≤ ∑ v, if y v = y₀ v then (0 : ℂ) else 1 := by
        refine le_trans (le_of_eq (by rw [ite_eq_right hv])) (Finset.single_le_sum
          (f := fun v ↦ if y v = y₀ v then (0 : ℂ) else 1) (fun u _ ↦ ?_) (Finset.mem_univ v))
        split_ifs <;> simp
      have h2 : (g : ℂ) ≤ 1 := by exact_mod_cast hg
      simp only [k, e₁, ite_eq_right hy, mul_one]
      exact sub_nonneg.2 (h2.trans h1)
  have h1 : (((Q - (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) ⊗ₖ
      diagonal e₀) + Q ⊗ₖ diagonal e₁ +
        (1 : Matrix (∀ v, X v) (∀ v, X v) ℂ) ⊗ₖ diagonal k).PosSemidef := by
    refine (((nonneg_iff_posSemidef.1 (sub_nonneg.2 h)).kronecker ?_).add
      ((nonneg_iff_posSemidef.1 hQ).kronecker ?_)).add (PosSemidef.one.kronecker ?_)
    · exact posSemidef_diagonal_iff.2 fun y ↦ by dsimp only [e₀]; split_ifs <;> simp
    · exact posSemidef_diagonal_iff.2 fun y ↦ by dsimp only [e₁]; split_ifs <;> simp
    · exact posSemidef_diagonal_iff.2 hk
  rw [← sub_nonneg]
  refine nonneg_iff_posSemidef.2 ?_
  convert h1.submatrix (splitSites ε) using 1
  ext a b
  have hab : a = b ↔ (splitSites ε a).1 = (splitSites ε b).1 ∧
      (splitSites ε a).2 = (splitSites ε b).2 := by
    rw [← Prod.ext_iff, (splitSites ε).injective.eq_iff]
  have hsum : (∑ v, padConstraint ε y₀ v) a b = if a = b then
      ∑ v, (if (splitSites ε a).2 v = y₀ v then (0 : ℂ) else 1) else 0 := by
    rw [Matrix.sum_apply]
    simp only [padConstraint, diagonal_apply]
    split_ifs with h
    · rfl
    · simp
  simp only [Matrix.sub_apply, Matrix.add_apply, hsum, padOperator_eq_ite, submatrix_apply,
    kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply,
    paddedVector, diagonal_apply, hab, smul_eq_mul, k, e₀, e₁]
  by_cases h2 : (splitSites ε a).2 = (splitSites ε b).2
  · by_cases h3 : (splitSites ε b).2 = y₀
    · by_cases h4 : (splitSites ε a).1 = (splitSites ε b).1 <;> simp [h2, h3, h4]
    · by_cases h4 : (splitSites ε a).1 = (splitSites ε b).1
      · simp [h2, h3, h4]
        ring
      · simp [h2, h3, h4]
  · by_cases h3 : (splitSites ε a).2 = y₀
    · have h5 : (splitSites ε b).2 ≠ y₀ := fun h ↦ h2 (h3.trans h.symm)
      simp [h2, h5]
    · simp [h2, h3]

end ManyBody

end
