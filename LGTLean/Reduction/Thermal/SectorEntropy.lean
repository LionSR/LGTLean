/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Thermal.GibbsState
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Algebra.Matrix.DependentBlockDiagonal
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Entropy.StrongSubadditivity.Basic

/-!
# The entropy of a direct sum of bipartite systems

A state `ρ` on `⨁_q 𝓐_q ⊗ 𝓑_q`, where `q` runs over a finite set of labels. This is the form of the
gauge-invariant states of a lattice cut in two: `q` is the electric flux through the cut, and the
two factors are the states of the two sides with that flux. The label has the probability
`p_q = LGT.Thermal.weight ρ q`, and the diagonal blocks `ρ_q` have the marginals `ρ_q^A` and
`ρ_q^B`.

* `LGT.Thermal.entropy_le_sum_blockDiag'`: the entropy grows when the blocks off the diagonal are
  removed.
* `LGT.Thermal.marginalEntropy`: the sum `∑_q S(ρ_q^A) + S(ρ_q^B)` for the unnormalized marginals.
* `LGT.Thermal.entropy_add_sum_negMulLog_le`: `S(ρ) + ∑_q -p_q log p_q ≤ ∑_q S(ρ_q^A) + S(ρ_q^B)`,
  which is the subadditivity of the entropy in every sector.
* `LGT.Thermal.sectorProduct`: the state `⨁_q ρ_q^A ⊗ ρ_q^B / p_q`, which has the same marginals in
  every sector and no correlations but those of `q`; its entropy is
  `LGT.Thermal.entropy_sectorProduct`.
* `LGT.Thermal.marginalEntropy_gibbs_le`: the marginal entropies of the Gibbs state of
  `H = ⨁_q (A_q ⊗ 1 + 1 ⊗ B_q) + W` are at most `S(ρ) + ∑_q -p_q log p_q + 2 ‖W‖`, by the Gibbs
  variational principle for the state `sectorProduct`.

The last statement is the argument of Wolf, Verstraete, Hastings and Cirac, arXiv:0704.3906, for the
area law of the mutual information, in every sector at once. The decomposition of the entropy of a
region over the flux through its boundary is in Van Acoleyen, Bultinck, Haegeman, Marien, Scholz and
Verstraete, arXiv:1511.04369. This file mentions no gauge theory and moves to QICLean with
`LGTLean.Reduction.Thermal.GibbsState`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace LGT

namespace Thermal

/-! ### Bipartite states that are not normalized -/

section Bipartite

variable {α β n : Type*} [Fintype α] [Fintype β] [Fintype n] [DecidableEq α] [DecidableEq β]
  [DecidableEq n]

theorem isSelfAdjoint_ofReal (c : ℝ) : IsSelfAdjoint (c : ℂ) := by
  simp [isSelfAdjoint_iff]

/-- The entropy of `c ω` for a density matrix `ω`. -/
theorem entropy_of_eq_smul {A ω : Matrix n n ℂ} {c : ℝ} (hA : A.IsHermitian)
    (hω : ω.PosSemidef) (htr : ω.trace = 1) (h : A = (c : ℂ) • ω) :
    vonNeumannEntropy A hA = c * vonNeumannEntropy ω hω.isHermitian + Real.negMulLog c := by
  rw [vonNeumannEntropy_congr h hA (hω.isHermitian.smul (isSelfAdjoint_ofReal c))]
  exact vonNeumannEntropy_smul hω htr c

omit [DecidableEq n] in
/-- A positive semidefinite matrix of trace `p > 0` is `p` times a density matrix. -/
theorem density_of_trace_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p)
    (htr : A.trace = p) :
    (((p⁻¹ : ℝ) : ℂ) • A).PosSemidef ∧ (((p⁻¹ : ℝ) : ℂ) • A).trace = 1 ∧
      A = (p : ℂ) • (((p⁻¹ : ℝ) : ℂ) • A) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨hA.smul (by exact_mod_cast (inv_pos.2 hp).le), ?_, ?_⟩
  · rw [trace_smul, htr, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀ hp']
  · rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hp', one_smul]

omit [DecidableEq n] in
theorem nonneg_of_trace_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (htr : A.trace = p) :
    0 ≤ p := by
  have h := hA.trace_nonneg
  rw [htr] at h
  exact_mod_cast h

/-- **The entropy of the product of two marginals** with the same trace `p`:
`S(p⁻¹ R ⊗ T) = S(R) + S(T) - η(p)` with `η(p) = -p log p`. -/
theorem entropy_smul_kronecker {R : Matrix α α ℂ} {T : Matrix β β ℂ} (hR : R.PosSemidef)
    (hT : T.PosSemidef) {p : ℝ} (hRp : R.trace = p) (hTp : T.trace = p)
    (h : (((p⁻¹ : ℝ) : ℂ) • (R ⊗ₖ T)).IsHermitian) :
    vonNeumannEntropy (((p⁻¹ : ℝ) : ℂ) • (R ⊗ₖ T)) h =
      vonNeumannEntropy R hR.isHermitian + vonNeumannEntropy T hT.isHermitian -
        Real.negMulLog p := by
  rcases (nonneg_of_trace_eq hR hRp).eq_or_lt with rfl | hp
  · have h1 : R = 0 := hR.trace_eq_zero_iff.mp (by rw [hRp, Complex.ofReal_zero])
    have h2 : T = 0 := hT.trace_eq_zero_iff.mp (by rw [hTp, Complex.ofReal_zero])
    subst h1 h2
    rw [vonNeumannEntropy_congr (show ((((0 : ℝ)⁻¹ : ℝ) : ℂ) • ((0 : Matrix α α ℂ) ⊗ₖ
      (0 : Matrix β β ℂ))) = 0 by simp) h isHermitian_zero]
    simp
  · obtain ⟨hr, hr1, hr2⟩ := density_of_trace_eq hR hp hRp
    obtain ⟨ht, ht1, ht2⟩ := density_of_trace_eq hT hp hTp
    set r := ((p⁻¹ : ℝ) : ℂ) • R
    set t := ((p⁻¹ : ℝ) : ℂ) • T
    have hrt : ((p⁻¹ : ℝ) : ℂ) • (R ⊗ₖ T) = (p : ℂ) • (r ⊗ₖ t) := by
      conv_lhs => rw [ht2]
      rw [kronecker_smul, smul_smul, mul_comm, ← smul_smul, ← smul_kronecker]
    rw [entropy_of_eq_smul h (hr.kronecker ht) (by rw [trace_kronecker, hr1, ht1, one_mul]) hrt,
      entropy_of_eq_smul hR.isHermitian hr hr1 hr2, entropy_of_eq_smul hT.isHermitian ht ht1 ht2,
      vonNeumannEntropy_kronecker hr ht hr1 ht1]
    ring

/-- Subadditivity for a positive semidefinite matrix of trace `p`:
`S(M) ≤ S(M_A) + S(M_B) - η(p)`. -/
theorem entropy_le_marginals {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) {p : ℝ}
    (hp : M.trace = p) :
    vonNeumannEntropy M hM.isHermitian ≤
      vonNeumannEntropy (partialTraceRight M) hM.partialTraceRight.isHermitian +
        vonNeumannEntropy (partialTraceLeft M) hM.partialTraceLeft.isHermitian -
          Real.negMulLog p := by
  rcases (nonneg_of_trace_eq hM hp).eq_or_lt with rfl | hp0
  · have h1 : M = 0 := hM.trace_eq_zero_iff.mp (by rw [hp, Complex.ofReal_zero])
    subst h1
    have h2 : partialTraceRight (0 : Matrix (α × β) (α × β) ℂ) = 0 := by ext; simp
    have h3 : partialTraceLeft (0 : Matrix (α × β) (α × β) ℂ) = 0 := by ext; simp
    rw [vonNeumannEntropy_congr h2 _ isHermitian_zero,
      vonNeumannEntropy_congr h3 _ isHermitian_zero]
    simp
  · obtain ⟨hm, hm1, hm2⟩ := density_of_trace_eq hM hp0 hp
    set m := ((p⁻¹ : ℝ) : ℂ) • M
    have hA : partialTraceRight M = (p : ℂ) • partialTraceRight m := by
      conv_lhs => rw [hm2]
      exact partialTraceRight_smul _ _
    have hB : partialTraceLeft M = (p : ℂ) • partialTraceLeft m := by
      conv_lhs => rw [hm2]
      ext i j
      simp [Finset.mul_sum]
    rw [entropy_of_eq_smul hM.isHermitian hm hm1 hm2,
      entropy_of_eq_smul hM.partialTraceRight.isHermitian hm.partialTraceRight
        (by rw [trace_partialTraceRight, hm1]) hA,
      entropy_of_eq_smul hM.partialTraceLeft.isHermitian hm.partialTraceLeft
        (by rw [trace_partialTraceLeft, hm1]) hB]
    nlinarith [Entropy.subadditivity m hm hm1]

end Bipartite

/-! ### Direct sums -/

section Sectors

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {α β : Q → Type*} [∀ q, Fintype (α q)]
  [∀ q, Fintype (β q)] [∀ q, DecidableEq (α q)] [∀ q, DecidableEq (β q)]

/-- **The probability of the sector `q`** in the state `ρ`. -/
def weight {m : Q → Type*} [∀ q, Fintype (m q)] (ρ : Matrix (Σ q, m q) (Σ q, m q) ℂ) (q : Q) : ℝ :=
  (blockDiag' ρ q).trace.re

section Pinching

variable {m : Q → Type*} [∀ q, Fintype (m q)] [∀ q, DecidableEq (m q)]
  {ρ : Matrix (Σ q, m q) (Σ q, m q) ℂ}

omit [Fintype Q] [DecidableEq Q] [∀ q, Fintype (m q)] [∀ q, DecidableEq (m q)] in
theorem posSemidef_blockDiag' (hρ : ρ.PosSemidef) (q : Q) :
    (blockDiag' ρ q).PosSemidef :=
  hρ.submatrix (Sigma.mk q)

omit [Fintype Q] [DecidableEq Q] [∀ q, DecidableEq (m q)] in
theorem trace_blockDiag' (hρ : ρ.PosSemidef) (q : Q) :
    (blockDiag' ρ q).trace = (weight ρ q : ℂ) := by
  have h := (posSemidef_blockDiag' hρ q).trace_nonneg
  rw [Complex.le_def] at h
  exact Complex.ext rfl h.2.symm

omit [DecidableEq Q] [∀ q, DecidableEq (m q)] in
theorem sum_weight (htr : ρ.trace = 1) : ∑ q, weight ρ q = 1 := by
  have h : ∑ q, (blockDiag' ρ q).trace = 1 := by
    rw [← htr]
    simp only [trace, diag, blockDiag'_apply, Fintype.sum_sigma]
  have h1 := congrArg Complex.re h
  rwa [Complex.re_sum, Complex.one_re] at h1

omit [∀ q, DecidableEq (m q)] in
/-- The pairing with a block diagonal matrix sees the diagonal blocks only. -/
theorem trace_mul_blockDiagonal' (ρ : Matrix (Σ q, m q) (Σ q, m q) ℂ)
    (K : ∀ q, Matrix (m q) (m q) ℂ) :
    (ρ * blockDiagonal' K).trace = ∑ q, (blockDiag' ρ q * K q).trace := by
  rw [trace_mul_comm, trace_blockDiagonal'_mul]
  exact Finset.sum_congr rfl fun q _ ↦ trace_mul_comm _ _

/-- **Pinching increases the entropy**: `S(ρ) ≤ ∑_q S(ρ_q)` for the diagonal blocks `ρ_q` of a
density matrix `ρ`. -/
theorem entropy_le_sum_blockDiag' (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumannEntropy ρ hρ.isHermitian ≤
      ∑ q, vonNeumannEntropy (blockDiag' ρ q) (posSemidef_blockDiag' hρ q).isHermitian := by
  set σ := blockDiagonal' (blockDiag' ρ) with hσdef
  have hσ : σ.PosSemidef :=
    (posSemidef_blockDiagonal'_iff _).mpr fun q ↦ posSemidef_blockDiag' hρ q
  have hσtr : σ.trace = 1 := by
    rw [← htr]
    simp only [hσdef, trace, diag, blockDiagonal'_blockDiag'_apply, ite_true]
  -- the logarithm of a block diagonal matrix is block diagonal
  have hlog : CFC.log σ = blockDiagonal' (blockDiag' (CFC.log σ)) := by
    ext x y
    rw [blockDiagonal'_blockDiag'_apply]
    split_ifs with h
    · rfl
    · set P : Matrix (Σ q, m q) (Σ q, m q) ℂ := diagonal fun z ↦ if z.1 = x.1 then 1 else 0
      have hc : Commute σ P := by
        ext z w
        rw [mul_diagonal, diagonal_mul, hσdef, blockDiagonal'_blockDiag'_apply]
        by_cases hzw : z.1 = w.1
        · simp [hzw, mul_comm]
        · simp [hzw]
      have h1 := congrFun (congrFun (hc.cfc_real Real.log).eq x) y
      rw [mul_diagonal, diagonal_mul, ite_eq_left rfl, ite_eq_right (Ne.symm h), mul_zero,
        one_mul] at h1
      exact h1.symm
  have hcross : (ρ * CFC.log σ).trace = (σ * CFC.log σ).trace := by
    rw [hlog, trace_mul_blockDiagonal', trace_mul_blockDiagonal', hσdef,
      blockDiag'_blockDiagonal']
  have hsupp (v : (Σ q, m q) → ℂ) (hv : σ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
    -- the components of `v` in the sectors are annihilated one by one
    set u : Q → (Σ q, m q) → ℂ := fun q z ↦ if z.1 = q then v z else 0
    have hu (q : Q) : ρ *ᵥ u q = 0 := by
      refine hρ.dotProduct_mulVec_zero_iff.mp ?_
      have h1 : star (u q) ⬝ᵥ (ρ *ᵥ u q) = ∑ z, star (u q z) * (σ *ᵥ v) z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Pi.star_apply]
        by_cases hz : z.1 = q
        · congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change ρ z w * u q w = σ z w * v w
          rw [hσdef, blockDiagonal'_blockDiag'_apply]
          by_cases hw : w.1 = q
          · simp [u, hz, hw]
          · simp [u, hz, hw, Ne.symm hw]
        · simp [u, hz]
      rw [h1, hv]
      simp
    have h2 : v = ∑ q, u q := by
      funext z
      simp [u, Finset.sum_apply]
    rw [h2, mulVec_sum]
    exact Finset.sum_eq_zero fun q _ ↦ hu q
  have h := quantumRelativeEntropy_nonneg_general hρ htr hσ hσtr hsupp
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, hcross] at h
  rw [← vonNeumannEntropy_blockDiagonal' _ _ hσ.isHermitian,
    vonNeumannEntropy_eq_neg_trace_mul_log, vonNeumannEntropy_eq_neg_trace_mul_log]
  linarith

end Pinching

variable {ρ : Matrix (Σ q, α q × β q) (Σ q, α q × β q) ℂ}

/-- The sum of the entropies of the marginals of the diagonal blocks of `ρ`. If the label `q` of
the sector can be read off from either subsystem, it is the sum of the entropies of the two
marginals of `ρ`. -/
def marginalEntropy (hρ : ρ.PosSemidef) : ℝ :=
  ∑ q, (vonNeumannEntropy (partialTraceRight (blockDiag' ρ q))
      (posSemidef_blockDiag' hρ q).partialTraceRight.isHermitian +
    vonNeumannEntropy (partialTraceLeft (blockDiag' ρ q))
      (posSemidef_blockDiag' hρ q).partialTraceLeft.isHermitian)

/-- **The entropy of the label is a lower bound**:
`S(ρ) + H(p) ≤ ∑_q (S(ρ_q^A) + S(ρ_q^B))`. -/
theorem entropy_add_sum_negMulLog_le (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumannEntropy ρ hρ.isHermitian + ∑ q, Real.negMulLog (weight ρ q) ≤
      marginalEntropy hρ := by
  rw [marginalEntropy, ← le_sub_iff_add_le, ← Finset.sum_sub_distrib]
  exact (entropy_le_sum_blockDiag' hρ htr).trans (Finset.sum_le_sum fun q _ ↦
    entropy_le_marginals (posSemidef_blockDiag' hρ q) (trace_blockDiag' hρ q))

/-- The sum over the sectors of the Hamiltonians `A_q ⊗ 1 + 1 ⊗ B_q`: the terms that act on one of
the two subsystems and preserve the label `q`. -/
def sumHamiltonian (A : ∀ q, Matrix (α q) (α q) ℂ) (B : ∀ q, Matrix (β q) (β q) ℂ) :
    Matrix (Σ q, α q × β q) (Σ q, α q × β q) ℂ :=
  blockDiagonal' fun q ↦ A q ⊗ₖ 1 + 1 ⊗ₖ B q

/-- The state `⊕_q p_q⁻¹ ρ_q^A ⊗ ρ_q^B` with the same marginals in every sector as `ρ`. -/
def sectorProduct (ρ : Matrix (Σ q, α q × β q) (Σ q, α q × β q) ℂ) :
    Matrix (Σ q, α q × β q) (Σ q, α q × β q) ℂ :=
  blockDiagonal' fun q ↦ (((weight ρ q)⁻¹ : ℝ) : ℂ) •
    (partialTraceRight (blockDiag' ρ q) ⊗ₖ partialTraceLeft (blockDiag' ρ q))

omit [Fintype Q] [∀ q, DecidableEq (α q)] [∀ q, DecidableEq (β q)] in
theorem posSemidef_sectorProduct [Finite Q] (hρ : ρ.PosSemidef) : (sectorProduct ρ).PosSemidef := by
  refine (posSemidef_blockDiagonal'_iff _).mpr fun q ↦ ?_
  have h := posSemidef_blockDiag' hρ q
  refine (h.partialTraceRight.kronecker h.partialTraceLeft).smul ?_
  exact_mod_cast inv_nonneg.2 (nonneg_of_trace_eq h (trace_blockDiag' hρ q))

/-- The product of the marginals has the same energy as `ρ`, for a Hamiltonian that is a sum of
terms on the two subsystems. -/
theorem trace_sectorProduct_mul (hρ : ρ.PosSemidef) (A : ∀ q, Matrix (α q) (α q) ℂ)
    (B : ∀ q, Matrix (β q) (β q) ℂ) :
    (sectorProduct ρ * sumHamiltonian A B).trace = (ρ * sumHamiltonian A B).trace := by
  rw [sumHamiltonian, trace_mul_blockDiagonal', trace_mul_blockDiagonal', sectorProduct,
    blockDiag'_blockDiagonal']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h := posSemidef_blockDiag' hρ q
  have ht := trace_blockDiag' hρ q
  set M := blockDiag' ρ q
  have h1 : (partialTraceRight M ⊗ₖ partialTraceLeft M * (A q ⊗ₖ 1 + 1 ⊗ₖ B q)).trace =
      (weight ρ q : ℂ) * (M * (A q ⊗ₖ 1 + 1 ⊗ₖ B q)).trace := by
    rw [mul_add, mul_add, trace_add, trace_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      trace_kronecker, trace_kronecker, mul_one, mul_one, trace_partialTraceLeft,
      trace_partialTraceRight, ht, trace_partialTraceLeft_mul, trace_partialTraceRight_mul]
    ring
  rw [smul_mul_assoc, trace_smul, h1, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  by_cases hp : weight ρ q = 0
  · have h0 : M = 0 := h.trace_eq_zero_iff.mp (by rw [ht, hp, Complex.ofReal_zero])
    rw [h0, zero_mul, trace_zero, mul_zero]
  · rw [inv_mul_cancel₀ hp, Complex.ofReal_one, one_mul]

omit [∀ q, DecidableEq (α q)] [∀ q, DecidableEq (β q)] in
theorem trace_sectorProduct (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (sectorProduct ρ).trace = 1 := by
  have h (q : Q) : (blockDiag' (sectorProduct ρ) q).trace = (weight ρ q : ℂ) := by
    rw [sectorProduct, blockDiag'_blockDiagonal', trace_smul, trace_kronecker,
      trace_partialTraceRight, trace_partialTraceLeft, trace_blockDiag' hρ q, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    by_cases hp : weight ρ q = 0
    · simp [hp]
    · rw [inv_mul_cancel_left₀ hp]
  have h1 : (sectorProduct ρ).trace = ∑ q, (blockDiag' (sectorProduct ρ) q).trace := by
    simp only [trace, diag, blockDiag'_apply, Fintype.sum_sigma]
  rw [h1, Finset.sum_congr rfl fun q _ ↦ h q, ← Complex.ofReal_sum, sum_weight htr,
    Complex.ofReal_one]

theorem entropy_sectorProduct (hρ : ρ.PosSemidef) :
    vonNeumannEntropy (sectorProduct ρ) (posSemidef_sectorProduct hρ).isHermitian =
      marginalEntropy hρ - ∑ q, Real.negMulLog (weight ρ q) := by
  have hq (q : Q) : ((((weight ρ q)⁻¹ : ℝ) : ℂ) •
      (partialTraceRight (blockDiag' ρ q) ⊗ₖ partialTraceLeft (blockDiag' ρ q))).IsHermitian :=
    ((posSemidef_blockDiag' hρ q).partialTraceRight.kronecker
      (posSemidef_blockDiag' hρ q).partialTraceLeft).isHermitian.smul (isSelfAdjoint_ofReal _)
  refine (vonNeumannEntropy_blockDiagonal' _ hq _).trans ?_
  rw [marginalEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h := posSemidef_blockDiag' hρ q
  exact entropy_smul_kronecker h.partialTraceRight h.partialTraceLeft
    (by rw [trace_partialTraceRight, trace_blockDiag' hρ q])
    (by rw [trace_partialTraceLeft, trace_blockDiag' hρ q]) (hq q)

/-- **The area law for one Gibbs state.** For the Gibbs state `ρ` of
`H = ⊕_q (A_q ⊗ 1 + 1 ⊗ B_q) + W` on `⊕_q ℂ^{α q} ⊗ ℂ^{β q}`,
`∑_q (S(ρ_q^A) + S(ρ_q^B)) - S(ρ) ≤ H(p) + 2 ‖W‖`, where `p` is the distribution of `q`. -/
theorem marginalEntropy_gibbs_le [Nonempty (Σ q, α q × β q)] {A : ∀ q, Matrix (α q) (α q) ℂ}
    {B : ∀ q, Matrix (β q) (β q) ℂ} {W : Matrix (Σ q, α q × β q) (Σ q, α q × β q) ℂ}
    (hH : (sumHamiltonian A B + W).IsHermitian) :
    marginalEntropy (posDef_gibbs hH).posSemidef ≤
      vonNeumannEntropy (gibbs (sumHamiltonian A B + W)) (posDef_gibbs hH).isHermitian +
        ∑ q, Real.negMulLog (weight (gibbs (sumHamiltonian A B + W)) q) + 2 * ‖W‖ := by
  have hρ := (posDef_gibbs hH).posSemidef
  have htr := trace_gibbs hH
  have h1 := entropy_sub_le_log_trace hH (posSemidef_sectorProduct hρ)
    (trace_sectorProduct hρ htr)
  have h2 := entropy_gibbs hH
  rw [mul_add, trace_add, Complex.add_re] at h1 h2
  rw [entropy_sectorProduct hρ, trace_sectorProduct_mul hρ] at h1
  have h3 := (posSemidef_sectorProduct hρ).norm_trace_mul_le W
  have h4 := hρ.norm_trace_mul_le W
  rw [trace_sectorProduct hρ htr, Complex.one_re, one_mul] at h3
  rw [htr, Complex.one_re, one_mul] at h4
  have h5 : (sectorProduct (gibbs (sumHamiltonian A B + W)) * W).trace.re ≤ ‖W‖ :=
    (Complex.re_le_norm _).trans h3
  have h6 : -(gibbs (sumHamiltonian A B + W) * W).trace.re ≤ ‖W‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h4)
  rw [h2]
  linarith

end Sectors

end Thermal

end LGT
