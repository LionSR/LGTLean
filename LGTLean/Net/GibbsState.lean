/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixNet
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Gibbs states of a finite system and the mutual information across a cut

For a Hermitian matrix `K`, in applications `K = β H`, the Gibbs state is `e^{-K} / tr e^{-K}`.
More generally let `V` be an isometry onto a subspace. The Gibbs state of `K` on the subspace is
`ρ = V (e^{-V† K V} / Z) V†`; for `V = 1` it is the Gibbs state of `K`, and if the projection
`P = V V†` commutes with `K` it is `P e^{-K} / tr (P e^{-K})`.

**The variational principle** (`ManyBody.vonNeumannEntropy_sub_le_of_isSubspaceGibbs`). For every
density matrix `σ` on the subspace

`S(σ) - tr (σ K) ≤ S(ρ) - tr (ρ K)`.

**The mutual information across a cut** (`ManyBody.cutInformation_le`). Let `K = ∑_i h_i`, where
`h_i` acts on the sites in `S_i`. For a set `A` of sites the Gibbs state on all states satisfies

`S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ) ≤ 2 ∑_i ‖h_i‖`, the sum over the terms that act on both sides of the cut.

The terms on one side do not enter, however large they are, and the dimensions of the sites do not
enter either. The proof compares `ρ` with `ρ_A ⊗ ρ_{Aᶜ}`, which has the same energy of every term
on one side of the cut. This is the argument of arXiv:0704.3906v2, `MIPRL.tex`, lines 248–270.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

noncomputable section

namespace ManyBody

section Gibbs

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- **The Gibbs state** `e^{-K} / tr e^{-K}`. -/
def gibbsState (K : Matrix r r ℂ) : Matrix r r ℂ :=
  ((NormedSpace.exp (-K)).trace.re)⁻¹ • NormedSpace.exp (-K)

theorem trace_exp_neg_pos [Nonempty r] {K : Matrix r r ℂ} (hK : K.IsHermitian) :
    0 < (NormedSpace.exp (-K)).trace.re :=
  (Complex.pos_iff.1 hK.neg.posDef_exp.trace_pos).1

theorem posDef_gibbsState [Nonempty r] {K : Matrix r r ℂ} (hK : K.IsHermitian) :
    (gibbsState K).PosDef :=
  hK.neg.posDef_exp.smul (inv_pos.2 (trace_exp_neg_pos hK))

theorem trace_gibbsState [Nonempty r] {K : Matrix r r ℂ} (hK : K.IsHermitian) :
    (gibbsState K).trace = 1 := by
  have h1 := Complex.pos_iff.1 hK.neg.posDef_exp.trace_pos
  rw [gibbsState, trace_smul]
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ h1.1.ne', Complex.one_re]
  · rw [Complex.smul_im, ← h1.2, smul_zero, Complex.one_im]

/-- The relative entropy to the Gibbs state is a difference of free energies. -/
theorem quantumRelativeEntropy_gibbsState [Nonempty r] {K σ : Matrix r r ℂ} (hK : K.IsHermitian)
    (hσ : σ.IsHermitian) (hσ1 : σ.trace = 1) :
    quantumRelativeEntropy σ (gibbsState K) = (σ * K).trace.re - vonNeumannEntropy σ hσ +
      Real.log (NormedSpace.exp (-K)).trace.re := by
  rw [gibbsState, quantumRelativeEntropy_smul_right _ hK.neg.posDef_exp
    (inv_pos.2 (trace_exp_neg_pos hK)), quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hσ,
    CFC.log_exp _ hK.neg.isSelfAdjoint, hσ1, Real.log_inv, Matrix.mul_neg, trace_neg,
    Complex.neg_re, Complex.one_re]
  ring

/-- **The variational principle of the Gibbs state**: it maximizes `S(σ) - tr (σ K)`. -/
theorem vonNeumannEntropy_sub_le_gibbsState [Nonempty r] {K σ : Matrix r r ℂ} (hK : K.IsHermitian)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    vonNeumannEntropy σ hσ.isHermitian - (σ * K).trace.re ≤
      vonNeumannEntropy (gibbsState K) (posDef_gibbsState hK).isHermitian -
        (gibbsState K * K).trace.re := by
  have h1 := quantumRelativeEntropy_nonneg hσ hσ1 (posDef_gibbsState hK).posSemidef
    (trace_gibbsState hK) (isUnit_iff_ne_zero.2 (posDef_gibbsState hK).det_pos.ne')
  have h2 := quantumRelativeEntropy_gibbsState hK (posDef_gibbsState hK).isHermitian
    (trace_gibbsState hK)
  rw [quantumRelativeEntropy_gibbsState hK hσ.isHermitian hσ1] at h1
  rw [quantumRelativeEntropy_self] at h2
  linarith

/-- **`ρ` is the Gibbs state of `K` on the range of the isometry `V`.** -/
structure IsSubspaceGibbs (V : Matrix n r ℂ) (K ρ : Matrix n n ℂ) : Prop where
  /-- `V` is an isometry. -/
  isometry : Vᴴ * V = 1
  /-- `ρ = V (e^{-V† K V} / Z) V†`. -/
  eq : ρ = V * gibbsState (Vᴴ * K * V) * Vᴴ

theorem isSubspaceGibbs_one (K : Matrix n n ℂ) :
    IsSubspaceGibbs (1 : Matrix n n ℂ) K (gibbsState K) :=
  ⟨by simp, by simp⟩

namespace IsSubspaceGibbs

variable [Nonempty r] {V : Matrix n r ℂ} {K ρ : Matrix n n ℂ}

theorem posSemidef (h : IsSubspaceGibbs V K ρ) (hK : K.IsHermitian) : ρ.PosSemidef := by
  rw [h.eq]
  exact (posDef_gibbsState (isHermitian_conjTranspose_mul_mul V hK)).posSemidef
    |>.mul_mul_conjTranspose_same V

theorem trace_eq_one (h : IsSubspaceGibbs V K ρ) (hK : K.IsHermitian) : ρ.trace = 1 := by
  rw [h.eq, trace_mul_comm, ← Matrix.mul_assoc, h.isometry, Matrix.one_mul,
    trace_gibbsState (isHermitian_conjTranspose_mul_mul V hK)]

/-- **The variational principle on a subspace**: among the density matrices on the range of `V` the
Gibbs state maximizes `S(σ) - tr (σ K)`. -/
theorem vonNeumannEntropy_sub_le (h : IsSubspaceGibbs V K ρ) (hK : K.IsHermitian)
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hσV : V * Vᴴ * σ = σ) :
    vonNeumannEntropy σ hσ.isHermitian - (σ * K).trace.re ≤
      vonNeumannEntropy ρ (h.posSemidef hK).isHermitian - (ρ * K).trace.re := by
  have hK' : (Vᴴ * K * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hK
  -- a state on the subspace in the coordinates of the subspace
  have key : ∀ {τ : Matrix r r ℂ} (hτ : τ.IsHermitian) {M : Matrix n n ℂ} (hM : M.IsHermitian),
      V * τ * Vᴴ = M → vonNeumannEntropy M hM = vonNeumannEntropy τ hτ ∧
        (M * K).trace = (τ * (Vᴴ * K * V)).trace := by
    rintro τ hτ _ hτ' rfl
    have h1 : Vᴴ * (V * τ) = τ := by rw [← Matrix.mul_assoc, h.isometry, Matrix.one_mul]
    constructor
    · rw [vonNeumannEntropy_mul_comm (V * τ) Vᴴ hτ' (by rwa [h1])]
      exact vonNeumannEntropy_congr h1 _ _
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
  have hτ : (Vᴴ * σ * V).PosSemidef := hσ.conjTranspose_mul_mul_same V
  have h2 : V * (Vᴴ * σ * V) * Vᴴ = σ := by
    have h3 : σ * (V * Vᴴ) = σ := by
      have := congrArg conjTranspose hσV
      rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hσ.isHermitian.eq] at this
    calc _ = V * Vᴴ * σ * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = σ := by rw [hσV, h3]
  have h4 := vonNeumannEntropy_sub_le_gibbsState hK' hτ (by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hσV, hσ1])
  obtain ⟨h5, h6⟩ := key hτ.isHermitian hσ.isHermitian h2
  obtain ⟨h7, h8⟩ := key (posDef_gibbsState hK').isHermitian (h.posSemidef hK).isHermitian
    h.eq.symm
  rwa [← h5, ← h6, ← h7, ← h8] at h4

end IsSubspaceGibbs

end Gibbs

/-! ### The mutual information across a cut -/

section Cut

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)]

/-- **The mutual information** `S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ)` of a density matrix between the sites in
`A` and the others. -/
def cutInformation {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (A : Finset E) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ A) (regionMatrix_posSemidef X hρ A).isHermitian +
    vonNeumannEntropy (regionMatrix ρ Aᶜ) (regionMatrix_posSemidef X hρ Aᶜ).isHermitian -
      vonNeumannEntropy ρ hρ.isHermitian

/-- Two matrices with the same regional matrix give the same expectation values of the operators on
the region. -/
theorem trace_mul_eq_of_regionMatrix_eq {ρ σ h : Matrix (Config X) (Config X) ℂ} {A : Finset E}
    (hρσ : regionMatrix σ A = regionMatrix ρ A) (hh : h ∈ supportedOperators X A) :
    (σ * h).trace = (ρ * h).trace := by
  obtain ⟨B, rfl⟩ := exists_eq_place_of_mem_supportedOperators hh
  have key : ∀ τ : Matrix (Config X) (Config X) ℂ,
      (τ * place A B).trace = (regionMatrix τ A * B).trace := fun τ ↦ by
    rw [regionMatrix, trace_partialTraceRight_mul, ← trace_submatrix_equiv (cutEquiv X A).symm,
      ← submatrix_mul_equiv _ _ _ (cutEquiv X A).symm, place, reindex_apply, submatrix_submatrix]
    simp
  rw [key, key, hρσ]

variable {ι : Type*} [Fintype ι] {S : ι → Finset E} {h : ι → Matrix (Config X) (Config X) ℂ}

/-- **The energies of two states with the same marginals** on both sides of a cut differ by at most
`2 ‖h_i‖` for every term on both sides of the cut. -/
theorem re_trace_mul_sum_sub_le (hS : ∀ i, h i ∈ supportedOperators X (S i)) {A : Finset E}
    {C : Finset ι} (hC : ∀ i ∉ C, S i ⊆ A ∨ S i ⊆ Aᶜ) {ρ σ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hA : regionMatrix σ A = regionMatrix ρ A) (hAc : regionMatrix σ Aᶜ = regionMatrix ρ Aᶜ) :
    (σ * ∑ i, h i).trace.re - (ρ * ∑ i, h i).trace.re ≤ 2 * ∑ i ∈ C, ‖h i‖ := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ C) fun i _ hi ↦ ?_]
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ∀ {τ : Matrix (Config X) (Config X) ℂ}, τ.PosSemidef → τ.trace = 1 →
        |(τ * h i).trace.re| ≤ ‖h i‖ := fun {τ} hτ hτ1 ↦ by
      have h2 := hτ.norm_trace_mul_le (h i)
      rw [hτ1, Complex.one_re, one_mul] at h2
      exact (Complex.abs_re_le_norm _).trans h2
    have h3 := abs_le.1 (h1 hσ hσ1)
    have h4 := abs_le.1 (h1 hρ hρ1)
    linarith
  · rcases hC i hi with h1 | h1
    · rw [trace_mul_eq_of_regionMatrix_eq hA (supportedOperators_mono h1 (hS i)), sub_self]
    · rw [trace_mul_eq_of_regionMatrix_eq hAc (supportedOperators_mono h1 (hS i)), sub_self]

/-- The product of the marginals of a state on the two sides of a cut. -/
def marginalProduct (ρ : Matrix (Config X) (Config X) ℂ) (A : Finset E) :
    Matrix (Config X) (Config X) ℂ :=
  (regionMatrix ρ A ⊗ₖ partialTraceLeft (ρ.submatrix (cutEquiv X A).symm (cutEquiv X A).symm))
    |>.submatrix (cutEquiv X A) (cutEquiv X A)

theorem submatrix_marginalProduct (ρ : Matrix (Config X) (Config X) ℂ) (A : Finset E) :
    (marginalProduct ρ A).submatrix (cutEquiv X A).symm (cutEquiv X A).symm =
      regionMatrix ρ A ⊗ₖ
        partialTraceLeft (ρ.submatrix (cutEquiv X A).symm (cutEquiv X A).symm) := by
  rw [marginalProduct, submatrix_submatrix]
  simp

variable {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
  (A : Finset E)

include hρ in
theorem posSemidef_marginalProduct : (marginalProduct ρ A).PosSemidef :=
  ((regionMatrix_posSemidef X hρ A).kronecker (hρ.submatrix _).partialTraceLeft).submatrix _

include hρ1

theorem trace_marginalProduct : (marginalProduct ρ A).trace = 1 := by
  rw [marginalProduct, trace_submatrix_equiv, trace_kronecker, trace_regionMatrix,
    trace_partialTraceLeft, trace_submatrix_equiv, hρ1, one_mul]

theorem regionMatrix_marginalProduct :
    regionMatrix (marginalProduct ρ A) A = regionMatrix ρ A := by
  rw [regionMatrix, submatrix_marginalProduct, partialTraceRight_kronecker,
    trace_partialTraceLeft, trace_submatrix_equiv, hρ1, one_smul]

theorem regionMatrix_marginalProduct_compl :
    regionMatrix (marginalProduct ρ A) Aᶜ = regionMatrix ρ Aᶜ := by
  rw [regionMatrix_compl_eq_partialTraceLeft, submatrix_marginalProduct,
    partialTraceLeft_kronecker, trace_regionMatrix, hρ1, one_smul,
    regionMatrix_compl_eq_partialTraceLeft]

/-- The entropy of the product of the marginals. -/
theorem vonNeumannEntropy_marginalProduct :
    vonNeumannEntropy (marginalProduct ρ A) (posSemidef_marginalProduct hρ A).isHermitian =
      vonNeumannEntropy (regionMatrix ρ A) (regionMatrix_posSemidef X hρ A).isHermitian +
        vonNeumannEntropy (regionMatrix ρ Aᶜ) (regionMatrix_posSemidef X hρ Aᶜ).isHermitian := by
  have hL : (partialTraceLeft
      (ρ.submatrix (cutEquiv X A).symm (cutEquiv X A).symm)).PosSemidef :=
    (hρ.submatrix _).partialTraceLeft
  have h1 : vonNeumannEntropy (regionMatrix ρ Aᶜ) (regionMatrix_posSemidef X hρ Aᶜ).isHermitian =
      vonNeumannEntropy _ hL.isHermitian := by
    rw [vonNeumannEntropy_congr (regionMatrix_compl_eq_partialTraceLeft X ρ A) _
      (hL.submatrix (complementEquiv X A).symm).isHermitian]
    exact vonNeumannEntropy_submatrix_equiv (complementEquiv X A).symm _ hL.isHermitian
  rw [h1, ← vonNeumannEntropy_kronecker (regionMatrix_posSemidef X hρ A) hL
    (by rw [trace_regionMatrix, hρ1])
    (by rw [trace_partialTraceLeft, trace_submatrix_equiv, hρ1])]
  exact vonNeumannEntropy_submatrix_equiv (cutEquiv X A) _ _

omit hρ1 in
/-- **The thermal area law for the mutual information.** Let `K = ∑_i h_i` be Hermitian, `h_i` an
operator on the sites in `S_i`. The mutual information of the Gibbs state `e^{-K} / tr e^{-K}`
between `A` and `Aᶜ` is at most `2 ∑_i ‖h_i‖`, with the sum over any set `C` of terms that contains
all those acting on both sides. The other terms are arbitrary. -/
theorem cutInformation_le [Nonempty (Config X)] (hS : ∀ i, h i ∈ supportedOperators X (S i))
    (hK : (∑ i, h i).IsHermitian) (A : Finset E) {C : Finset ι}
    (hC : ∀ i ∉ C, S i ⊆ A ∨ S i ⊆ Aᶜ) :
    cutInformation (posDef_gibbsState hK).posSemidef A ≤ 2 * ∑ i ∈ C, ‖h i‖ := by
  have h0 := (posDef_gibbsState hK).posSemidef
  have h1 := trace_gibbsState hK
  have h2 := vonNeumannEntropy_sub_le_gibbsState hK (posSemidef_marginalProduct h0 A)
    (trace_marginalProduct h1 A)
  have h3 := re_trace_mul_sum_sub_le hS hC h0 h1 (posSemidef_marginalProduct h0 A)
    (trace_marginalProduct h1 A) (regionMatrix_marginalProduct h1 A)
    (regionMatrix_marginalProduct_compl h1 A)
  rw [vonNeumannEntropy_marginalProduct h0 h1 A] at h2
  rw [cutInformation]
  linarith

end Cut

end ManyBody

end
