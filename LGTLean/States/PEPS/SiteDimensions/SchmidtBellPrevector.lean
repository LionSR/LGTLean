/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Replica.LowDefect.GlobalSchmidtBell

/-!
# The choice of the labels of the scan, for sites of different dimensions

Let `Ω` be a unit eigenvector, `H Ω = E₀ Ω`, on sites with dimensions `q v`, and let `E` be a set of
eigenvalues of its state on a region `X`, with positive weight. There is one sequence `ell k` of
labels of the symmetric groups such that the replica prevectors of `Ω` on `k` copies, with two
auxiliary sites of dimension `|E|`,

* are nonzero, of norm at most one, symmetric under the permutations of the copies, with the label
  `ell k` on both auxiliary sites, and eigenvectors of the replica mean of `H` with eigenvalue `E₀`;
* have for large `k` an overlap with the copies of the typical vector that is bounded below by the
  inverse of a power of `k`;
* have labels with `log dim (ell k) = k s + o(k)`, `s` the entropy of the typical vector

(`exists_schmidtBellPrevector_sites`). No bound of the dimensions is used.

The statement and proof are those of QICLean for one dimension at all sites
(`ManyBody.exists_global_schmidtBellPrevector`,
`QICLean/ManyBody/Replica/LowDefect/GlobalSchmidtBell.lean`), where the construction of the labels
is already stated for one arbitrary space. The file belongs in QICLean, in place of that theorem.
The source is OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, as cited there.
-/

noncomputable section

open Matrix TensorPower PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LGT.SiteDimensions

open Classical in
/-- **The labels of the scan.** A unit eigenvector `Ω` of `H` and a set `E` of eigenvalues of its
state on `X` with positive weight determine one sequence of labels, with which the replica
prevectors have the energy, the symmetries, the overlap and the growth of the label dimensions that
the comparisons of the scan use. -/
theorem exists_schmidtBellPrevector_sites
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ v, NeZero (q v)]
    (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))) (E₀ : ℝ)
    (hΩ : ‖Ω‖ = 1) (hE : H *ᵥ Ω.ofLp = (E₀ : ℂ) • Ω.ofLp)
    (X : Finset ι) (E : Finset (ManyBody.RegionConfig (fun v : ι => Fin (q v)) X)) :
    let β := fun v : ι => Fin (q v)
    let split := ManyBody.cutEquiv β X
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split Ω
    0 < Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E →
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x =>
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      (∀ k : ℕ, 0 < k →
        let d := E.card
        let eₖ := TensorPower.globalReplicaCopiesEquiv β (Fin d) (Fin d) k
        let ξ := WithLp.toLp 2
          (TensorPower.replicaPrevector Ω d k (ell k) ∘ eₖ)
        let L := PermutationRepresentation.labelProj
          (TensorPower.copyPerm (Fin d) k) (ell k)
        let I := (1 : Matrix (Fin k → ∀ v, Fin (q v)) (Fin k → ∀ v, Fin (q v)) ℂ)
        let Pe := PermutationRepresentation.symProj
          (TensorPower.copyPerm
            ((v : Option (Option ι)) →
              TensorPower.addedSiteSpace (TensorPower.addedSiteSpace β (Fin d))
                (Fin d) v) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧
          (((((k : ℝ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
            (1 : Matrix ((Fin k → Fin d) × (Fin k → Fin d))
              ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)).submatrix eₖ eₖ) *ᵥ ξ =
            (E₀ : ℂ) • ξ.ofLp) ∧
          Pe *ᵥ ξ = ξ.ofLp ∧
          ((I ⊗ₖ (L ⊗ₖ (1 : Matrix (Fin k → Fin d)
            (Fin k → Fin d) ℂ))).submatrix eₖ eₖ) *ᵥ ξ = ξ.ofLp ∧
          ((I ⊗ₖ ((1 : Matrix (Fin k → Fin d)
            (Fin k → Fin d) ℂ) ⊗ₖ L)).submatrix eₖ eₖ) *ᵥ ξ = ξ.ofLp) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
          ‖WithLp.toLp 2
            (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
              (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
              PermutationRepresentation.labelProj
                (TensorPower.copyPerm (Fin E.card) k) (ell k)) *ᵥ
              (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                (Fin k → Fin E.card) => ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) *
          vonNeumannEntropy
            (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
            (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian)
        (fun k : ℕ => (k : ℝ)) := by
  classical
  intro β split ΩX hz ψ
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((Equiv.prodComm E (ManyBody.ComplConfig β X)).trans
        ((Equiv.refl (ManyBody.ComplConfig β X)).prodCongr
          (Finset.equivFin E)))).norm_map
      (compressedTypicalPureState ΩX E)).trans
      (norm_compressedTypicalPureState ΩX E hz)
  obtain ⟨ell, hpre, hmass, hdim⟩ :=
    exists_label_sequence_replicaPrevector Ω hΩ ψ hψ H E₀ hE
  refine ⟨ell, ?_, hmass, hdim⟩
  intro k hk d eₖ ξ L I Pe
  let u := replicaPrevector Ω d k (ell k)
  obtain ⟨hne, hnorm, henergy, hC, hR, hsym⟩ := hpre k hk
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eₖ.symm
  have hξ : ξ = U (WithLp.toLp 2 u) := rfl
  have hξne : ξ ≠ 0 := fun h => hne
    (U.injective (((hξ.symm.trans h).trans U.map_zero.symm)))
  have hξnorm : ‖ξ‖ ≤ 1 :=
    (congrArg norm hξ).trans_le ((U.norm_map (WithLp.toLp 2 u)).trans_le hnorm)
  have htransport
      (K : Matrix ((Fin k → ∀ v, Fin (q v)) × ((Fin k → Fin d) × (Fin k → Fin d)))
        ((Fin k → ∀ v, Fin (q v)) × ((Fin k → Fin d) × (Fin k → Fin d))) ℂ)
      (c : ℂ) (hu : K *ᵥ u = c • u) :
      K.submatrix eₖ eₖ *ᵥ ξ = c • ξ.ofLp := by
    exact congrArg
      (fun v : EuclideanSpace ℂ
        (TensorPower.Config k (addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d))) => v.ofLp)
      ((toEuclideanLin_reindex_piLpCongrLeft eₖ.symm K
        (WithLp.toLp 2 u)).trans
        ((congrArg U (show toEuclideanLin K (WithLp.toLp 2 u) =
            c • WithLp.toLp 2 u from WithLp.ofLp_injective 2 hu)).trans
          (U.map_smul c (WithLp.toLp 2 u))))
  have hjoint : symProj (replicaJointCopyPerm (∀ v, Fin (q v)) (Fin d) (Fin d) k) *ᵥ u = u :=
    symProj_mulVec_of_mem _ fun σ => by
      rw [permOp_replicaJointCopyPerm]
      exact hsym σ
  have hsite : Pe *ᵥ ξ = ξ.ofLp := by
    change symProj (copyPerm ((v : Option (Option ι)) →
      addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d) v) k) *ᵥ ξ = ξ.ofLp
    rw [← symProj_replicaJointCopyPerm_submatrix_globalReplicaCopiesEquiv
      β (Fin d) (Fin d) k]
    simpa only [one_smul] using
      htransport (symProj (replicaJointCopyPerm (∀ v, Fin (q v)) (Fin d) (Fin d) k)) 1
        (by simpa only [one_smul] using hjoint)
  refine ⟨hξne, hξnorm,
    htransport _ (E₀ : ℂ) henergy, hsite, ?_, ?_⟩
  · simpa only [one_smul] using htransport
      ((1 : Matrix (Fin k → ∀ v, Fin (q v)) (Fin k → ∀ v, Fin (q v)) ℂ) ⊗ₖ
        (L ⊗ₖ (1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ))) 1
      (by simpa only [one_smul] using hC)
  · simpa only [one_smul] using htransport
      ((1 : Matrix (Fin k → ∀ v, Fin (q v)) (Fin k → ∀ v, Fin (q v)) ℂ) ⊗ₖ
        ((1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) ⊗ₖ L)) 1
      (by simpa only [one_smul] using hR)

end LGT.SiteDimensions

end
