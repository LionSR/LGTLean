/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.ProductSymmetry
import QICLean.ManyBody.Hamiltonian.PlaneLocalization
import QICLean.ManyBody.Sites.PairSwapPermutation
import QICLean.ManyBody.Sites.Relabel

/-!
# A local symmetry on two copies, and the exchange on a region

Two copies of a finite system with `q` states at a site are a system with `q²` states at a site. Let
`F_A` be the exchange of the copies on the region `A`. For matrices `P`, `P'` of one copy that are
supported on a set of sites inside of `A` one has `F_A (P ⊗ P') F_A = P' ⊗ P`, and `P ⊗ P'` does not
change if the set is outside of `A`. So `F_A` changes the projection `P_w ⊗ P_w` of a member `w` of
a local symmetry only if the sites of `w` cross `A`.

* `ManyBody.pairOp P P'`: the matrix `P ⊗ P'` on the paired copies; `ManyBody.exchangeOp A`.
* `ManyBody.fixedMatrix_union`: the projection onto the vectors that are fixed by two commuting sets
  of matrices is the product of the two projections.
* `ManyBody.LocalSymmetry.projOn s`: the projection onto the vectors that are invariant under the
  members in `s`.

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### Two copies -/

section Pair

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

variable (V q) in
/-- The configurations of two copies as configurations with `q²` states at a site. -/
abbrev pairCoords : (V → Fin q) × (V → Fin q) ≃ (V → Fin (q * q)) :=
  (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q).symm.trans
    (Equiv.arrowCongr (Equiv.refl V) finProdFinEquiv)

/-- The matrix `P ⊗ P'` on the paired copies. -/
def pairOp (P P' : Matrix (V → Fin q) (V → Fin q) ℂ) :
    Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ :=
  reindex (pairCoords V q) (pairCoords V q) (P ⊗ₖ P')

/-- The exchange of the two copies on `A`. -/
def exchangeOp (A : Finset V) : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ :=
  reindex (pairCoords V q) (pairCoords V q)
    (reindex (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q)
      (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q) (pairSwapOp A))

/-- The labels of the paired sites. -/
private abbrev siteCoords (V : Type*) (q : ℕ) : (V → Fin q × Fin q) ≃ (V → Fin (q * q)) :=
  siteConfigurationEquiv (X := fun _ : V ↦ Fin q × Fin q) (X' := fun _ : V ↦ Fin (q * q))
    (Equiv.refl V) fun _ ↦ finProdFinEquiv

omit [Fintype V] [DecidableEq V] in
private theorem pairOp_eq (P P' : Matrix (V → Fin q) (V → Fin q) ℂ) :
    pairOp P P' = reindex (siteCoords V q) (siteCoords V q)
      (reindex (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q).symm
        (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q).symm (P ⊗ₖ P')) := by
  ext x y
  rfl

private theorem exchangeOp_eq (A : Finset V) : exchangeOp (q := q) A =
    reindex (siteCoords V q) (siteCoords V q) (pairSwapOp A) := by
  ext x y
  rfl

private theorem reindex_mul' {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) : reindex e e (A * B) = reindex e e A * reindex e e B := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem pairOp_mul (P P' P₁ P₁' : Matrix (V → Fin q) (V → Fin q) ℂ) :
    pairOp (P * P₁) (P' * P₁') = pairOp P P' * pairOp P₁ P₁' := by
  rw [pairOp, mul_kronecker_mul, reindex_mul']
  rfl

omit [Fintype V] [DecidableEq V] in
theorem conjTranspose_pairOp (P P' : Matrix (V → Fin q) (V → Fin q) ℂ) :
    (pairOp P P')ᴴ = pairOp Pᴴ P'ᴴ := by
  rw [pairOp, conjTranspose_reindex, conjTranspose_kronecker]
  rfl

theorem pairOp_mem {S : Finset V} {P P' : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hP : P ∈ supportedOperators (fun _ ↦ Fin q) S)
    (hP' : P' ∈ supportedOperators (fun _ ↦ Fin q) S) :
    pairOp P P' ∈ supportedOperators (fun _ ↦ Fin (q * q)) S := by
  rw [pairOp_eq]
  have h1 := reindex_kronecker_mem_supportedOperators hP hP'
  rw [Finset.union_self] at h1
  exact reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl V)
    (X' := fun _ ↦ Fin (q * q)) (fun _ ↦ finProdFinEquiv) (fun _ ↦ Iff.rfl) h1

theorem conjTranspose_exchangeOp (A : Finset V) :
    (exchangeOp (q := q) A)ᴴ = exchangeOp A := by
  rw [exchangeOp_eq, conjTranspose_reindex, conjTranspose_pairSwapOp]

theorem exchangeOp_mul_self (A : Finset V) : exchangeOp (q := q) A * exchangeOp A = 1 := by
  rw [exchangeOp_eq, ← reindex_mul', pairSwapOp_mul_self]
  simp

theorem exchangeOp_conj_mem (A : Finset V) {S : Finset V}
    {B : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ}
    (hB : B ∈ supportedOperators (fun _ ↦ Fin (q * q)) S) :
    exchangeOp A * B * exchangeOp A ∈ supportedOperators (fun _ ↦ Fin (q * q)) S := by
  obtain ⟨B, rfl⟩ := (reindex (siteCoords V q) (siteCoords V q)).surjective B
  have h1 : B ∈ supportedOperators (fun _ ↦ Fin q × Fin q) S := by
    have h2 := reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl V)
      (X := fun _ ↦ Fin (q * q)) (X' := fun _ ↦ Fin q × Fin q) (fun _ ↦ finProdFinEquiv.symm)
      (D := S) (D' := S) (fun _ ↦ Iff.rfl) hB
    convert h2 using 1
    ext x y
    simp only [reindex_apply, submatrix_apply]
    congr 1 <;> funext v <;> exact (finProdFinEquiv.symm_apply_apply _).symm
  rw [exchangeOp_eq, ← reindex_mul', ← reindex_mul']
  refine reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl V)
    (X' := fun _ ↦ Fin (q * q)) (fun _ ↦ finProdFinEquiv) (fun _ ↦ Iff.rfl) ?_
  have h3 := pairSwapOp_mul_mul_conjTranspose_mem_supportedOperators A h1
  rwa [conjTranspose_pairSwapOp] at h3

/-- The exchange on `A` maps `P ⊗ P'` to `P' ⊗ P` for matrices on sites of `A`. -/
theorem exchangeOp_conj_pairOp_of_subset {A S : Finset V} (hS : S ⊆ A)
    {P P' : Matrix (V → Fin q) (V → Fin q) ℂ} (hP : P ∈ supportedOperators (fun _ ↦ Fin q) S)
    (hP' : P' ∈ supportedOperators (fun _ ↦ Fin q) S) :
    exchangeOp A * pairOp P P' * exchangeOp A = pairOp P' P := by
  rw [exchangeOp_eq, pairOp_eq, pairOp_eq, ← reindex_mul', ← reindex_mul']
  congr 1
  have h1 := pairSwapOp_mul_mul_conjTranspose_kronecker (supportedOperators_mono hS hP)
    (supportedOperators_mono hS hP')
  rwa [conjTranspose_pairSwapOp] at h1

/-- The exchange on `A` does not change `P ⊗ P'` for matrices on sites outside of `A`. -/
theorem exchangeOp_conj_pairOp_of_disjoint {A S : Finset V} (hS : Disjoint S A)
    {P P' : Matrix (V → Fin q) (V → Fin q) ℂ} (hP : P ∈ supportedOperators (fun _ ↦ Fin q) S)
    (hP' : P' ∈ supportedOperators (fun _ ↦ Fin q) S) :
    exchangeOp A * pairOp P P' * exchangeOp A = pairOp P P' := by
  have h1 := reindex_kronecker_mem_supportedOperators hP hP'
  rw [Finset.union_self] at h1
  have h2 := pairSwapOp_mul_mul_conjTranspose_of_disjoint hS h1
  rw [exchangeOp_eq, pairOp_eq, ← reindex_mul', ← reindex_mul']
  congr 1
  rwa [conjTranspose_pairSwapOp] at h2

end Pair

/-! ### The projections of a local symmetry -/

section Union

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The projection onto the vectors fixed by two commuting sets** is the product. -/
theorem fixedMatrix_union {s t : Set (Matrix m m ℂ)} (hs : ∀ u ∈ s, uᴴ ∈ s) (ht : ∀ u ∈ t, uᴴ ∈ t)
    (hst : ∀ u ∈ s, ∀ v ∈ t, Commute u v) :
    fixedMatrix (s ∪ t) = fixedMatrix s * fixedMatrix t := by
  have h1 : Commute (fixedMatrix s) (fixedMatrix t) :=
    commute_fixedMatrix ht fun v hv ↦
      (commute_fixedMatrix hs fun u hu ↦ (hst u hu v hv).symm).symm
  have h2 : fixedMatrix (s ∪ t) * (fixedMatrix s * fixedMatrix t) =
      fixedMatrix s * fixedMatrix t := by
    refine toEuclideanLin.injective (LinearMap.ext fun ψ ↦ ?_)
    rw [toEuclideanLin_mul_apply]
    refine fixedMatrix_apply_eq_self_iff.2 fun u hu ↦ ?_
    rw [← toEuclideanLin_mul_apply]
    rcases hu with hu | hu
    · rw [← Matrix.mul_assoc, mul_fixedMatrix hu]
    · rw [h1.eq, ← Matrix.mul_assoc, mul_fixedMatrix hu]
  have h3 : fixedMatrix s * fixedMatrix t * fixedMatrix (s ∪ t) = fixedMatrix (s ∪ t) := by
    have h4 : ∀ r : Set (Matrix m m ℂ), r ⊆ s ∪ t →
        fixedMatrix r * fixedMatrix (s ∪ t) = fixedMatrix (s ∪ t) := fun r hr ↦ by
      refine toEuclideanLin.injective (LinearMap.ext fun ψ ↦ ?_)
      rw [toEuclideanLin_mul_apply]
      refine fixedMatrix_apply_eq_self_iff.2 fun u hu ↦ ?_
      rw [← toEuclideanLin_mul_apply, mul_fixedMatrix (hr hu)]
    rw [Matrix.mul_assoc, h4 t Set.subset_union_right, h4 s Set.subset_union_left]
  have h5 := congrArg Matrix.conjTranspose h3
  rw [conjTranspose_mul, conjTranspose_mul, isHermitian_fixedMatrix.eq, isHermitian_fixedMatrix.eq,
    isHermitian_fixedMatrix.eq, ← h1.eq, h2] at h5
  exact h5.symm

end Union

namespace LocalSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {W : Type*} (L : LocalSymmetry X W)

/-- The projection onto the vectors that are invariant under the members in `s`. -/
def projOn (s : Set W) : Matrix (Config X) (Config X) ℂ := fixedMatrix (⋃ w ∈ s, L.carrier w)

variable {L} {s t : Set W}

private theorem conjTranspose_mem_iUnion {u : Matrix (Config X) (Config X) ℂ}
    (hu : u ∈ ⋃ w ∈ s, L.carrier w) : uᴴ ∈ ⋃ w ∈ s, L.carrier w := by
  obtain ⟨w, hw, hu⟩ := Set.mem_iUnion₂.1 hu
  exact Set.mem_iUnion₂.2 ⟨w, hw, L.conjTranspose_mem w u hu⟩

theorem isStarProjection_projOn : IsStarProjection (L.projOn s) := isStarProjection_fixedMatrix

theorem projOn_apply_eq_self_iff {ψ : EuclideanSpace ℂ (Config X)} :
    toEuclideanLin (L.projOn s) ψ = ψ ↔ ∀ w ∈ s, ∀ u ∈ L.carrier w, toEuclideanLin u ψ = ψ := by
  rw [projOn, fixedMatrix_apply_eq_self_iff]
  simp only [Set.mem_iUnion₂, forall_exists_index]
  exact ⟨fun h w hw u hu ↦ h u w hw hu, fun h u w hw hu ↦ h w hw u hu⟩

theorem projOn_univ_apply_eq_self_iff {ψ : EuclideanSpace ℂ (Config X)} :
    toEuclideanLin (L.projOn Set.univ) ψ = ψ ↔ L.toOnsite.IsInvariantVector ψ := by
  rw [projOn_apply_eq_self_iff]
  refine ⟨fun h u hu ↦ ?_, fun h w _ u hu ↦ h u (Set.mem_iUnion.2 ⟨w, hu⟩)⟩
  obtain ⟨w, hu⟩ := Set.mem_iUnion.1 hu
  exact h w (Set.mem_univ w) u hu

theorem projOn_union (h : Disjoint s t) : L.projOn (s ∪ t) = L.projOn s * L.projOn t := by
  rw [projOn, Set.biUnion_union]
  refine fixedMatrix_union (fun _ ↦ conjTranspose_mem_iUnion) (fun _ ↦ conjTranspose_mem_iUnion)
    fun u hu v hv ↦ ?_
  obtain ⟨w, hw, hu⟩ := Set.mem_iUnion₂.1 hu
  obtain ⟨w', hw', hv⟩ := Set.mem_iUnion₂.1 hv
  exact L.commute w w' (fun h' ↦ Set.disjoint_left.1 h hw (h' ▸ hw')) u hu v hv

theorem commute_projOn {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ w ∈ s, ∀ u ∈ L.carrier w, Commute A u) : Commute A (L.projOn s) :=
  commute_fixedMatrix (fun _ ↦ conjTranspose_mem_iUnion) fun u hu ↦ by
    obtain ⟨w, hw, hu⟩ := Set.mem_iUnion₂.1 hu
    exact hA w hw u hu

theorem projOn_mem {S : Finset V} (hS : ∀ w ∈ s, L.region w ⊆ S) :
    L.projOn s ∈ supportedOperators X S :=
  mem_supportedOperators_iff_forall_commute.2 fun _ hB ↦
    (commute_projOn fun w hw u hu ↦
      (commute_of_mem_supportedOperators_of_disjoint (supportedOperators_mono (hS w hw)
        (L.mem w u hu)) hB disjoint_compl_right).symm).symm

end LocalSymmetry

end ManyBody

end
