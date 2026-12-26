/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.Algebra
import LGTLean.Realization.UnitaryLinkHaar
import QICLean.Analysis.Majorization.CompoundMatrix
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The embedding algebra of the antisymmetric representations of `SU(N)`

For the gauge group `SU(N)` the simplest qubit regularization of arXiv:2112.02090v1 keeps the
antisymmetric representations `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}`. The matrix elements of `⋀^k N` are the
`k × k` minors of the group element, so that `H_Q` is spanned by the minors of size less than `N`
(`LGT.QubitEmbedding.minorSpace`), a space of dimension at most `D = binom(2N, N) - 1`.

The source conjectures, from numerical results for small `N`, that the embedding algebra is that of
`SU(D)`. **This is false for every even `N`**
(`LGT.QubitEmbedding.isEmpty_embeddingAlgebra_equiv_sl`). For even `N` the matrix `-1` belongs to
`SU(N)`, and `H_Q` is closed under complex conjugation, which maps `⋀^k N` to `⋀^{N-k} N`; the
algebra therefore preserves the symmetric form `∫ f(g) h(-g) dg`
(`LGT.QubitEmbedding.embeddingAlgebra_le_skewAdjoint_minorSpace`) and has dimension at most
`D(D-1)/2`, while `sl(D)` has dimension `D² - 1`. At `N = 2` this agrees with the algebra of
`SO(5)` found by the source.

The algebra is determined in `LGTLean/Models/QubitEmbedding/Antisymmetric.lean`: `so(D)` for even
`N` and `sl(D)` for odd `N ≥ 3`.

The closure under conjugation is Jacobi's theorem on complementary minors
(`LGT.QubitEmbedding.det_submatrix_eq_of_mul_eq_one`): for a unitary matrix of determinant one, the
conjugate of a minor is, up to a sign, the complementary minor.

## Reference

* H. Liu, S. Chandrasekharan, arXiv:2112.02090v1, `body.tex`, line 621 (the conjecture) and
  `eq:qr-suN` (the representations).
-/

open Matrix MeasureTheory Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

open RepFunctions

/-! ### Complementary minors -/

/-- **Jacobi's theorem on complementary minors** for a matrix `A` of determinant one with inverse
`B`: a minor of `A` is up to a sign the complementary minor of `B`. The rows and the columns are
split by the bijections `e` and `f`. -/
theorem det_submatrix_eq_of_mul_eq_one {R n m m' : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {A B : Matrix n n R}
    (hAB : A * B = 1) (hA : A.det = 1) (e f : m ⊕ m' ≃ n) :
    (A.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)).det =
      (Equiv.Perm.sign (e.symm.trans f) : R) *
        (B.submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  have hdet : (A.submatrix e f).det = (Equiv.Perm.sign (e.symm.trans f) : R) := by
    have h : A.submatrix e f = (A.submatrix id (e.symm.trans f)).submatrix e e := by
      ext i j
      simp
    rw [h, det_submatrix_equiv_self, det_permute', hA, mul_one]
  have hmul : A.submatrix e f * B.submatrix f e = 1 := by
    rw [submatrix_mul_equiv, hAB, submatrix_one_equiv]
  have hA' := (fromBlocks_toBlocks (A.submatrix e f)).symm
  have hB' := (fromBlocks_toBlocks (B.submatrix f e)).symm
  rw [hA', hB', fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hmul
  have hprod : A.submatrix e f *
      fromBlocks 1 (B.submatrix f e).toBlocks₁₂ 0 (B.submatrix f e).toBlocks₂₂ =
        fromBlocks (A.submatrix e f).toBlocks₁₁ 0 (A.submatrix e f).toBlocks₂₁ 1 := by
    conv_lhs => rw [hA']
    rw [fromBlocks_multiply, hmul.2.1, hmul.2.2.2]
    simp
  have h := congrArg det hprod
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one,
    hdet] at h
  exact h.symm

/-! ### The regularized link space -/

variable {N : ℕ}

/-- **The matrix element `D^{⋀^k N}_{IJ}(g)`**: the `k × k` minor of `g` with the rows `I` and the
columns `J`, as a function on `SU(N)`. -/
def minor {k : ℕ} (I J : CompoundIndex N k) : Space (specialUnitaryHom (Fin N)) :=
  ((Matrix.of fun a b ↦ coeff (specialUnitaryHom (Fin N)) a b).submatrix
    (compoundEmb I) (compoundEmb J)).det

theorem minor_apply {k : ℕ} (I J : CompoundIndex N k) (g : specialUnitaryGroup (Fin N) ℂ) :
    (minor I J).val g = compoundMatrix k g.val I J := by
  change eval g (minor I J) = _
  rw [minor, AlgHom.map_det]
  rfl

/-- The labels `(k, I, J)` of the matrix elements of `1, N, ⋀²N, …, ⋀^{N-1}N`. -/
abbrev MinorIndex (N : ℕ) : Type :=
  Σ k : Fin N, CompoundIndex N k × CompoundIndex N k

variable (N) in
/-- **The regularized link space `H_Q`** for `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}`: the span of the matrix
elements of these representations in `L²(SU(N))`. -/
def minorSpace : Submodule ℂ (Space (specialUnitaryHom (Fin N))) :=
  Submodule.span ℂ (Set.range fun p : MinorIndex N ↦ minor p.2.1 p.2.2)

instance : FiniteDimensional ℂ (minorSpace N) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The number of labels is `∑_{k<N} binom(N,k)² = binom(2N,N) - 1`. -/
theorem card_minorIndex : Fintype.card (MinorIndex N) = (2 * N).choose N - 1 := by
  rw [← Nat.sum_range_choose_sq, Finset.sum_range_succ, Nat.choose_self, one_pow,
    Nat.add_sub_cancel, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range fun k ↦ N.choose k ^ 2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, sq]

/-- `dim H_Q ≤ binom(2N,N) - 1`. -/
theorem finrank_minorSpace_le : finrank ℂ (minorSpace N) ≤ (2 * N).choose N - 1 :=
  (finrank_range_le_card _).trans_eq card_minorIndex

theorem minor_mem {k : ℕ} (hk : k < N) (I J : CompoundIndex N k) : minor I J ∈ minorSpace N :=
  Submodule.subset_span ⟨⟨⟨k, hk⟩, I, J⟩, rfl⟩

/-- The complement of a set of `k` indices. -/
def complIndex {k : ℕ} (I : CompoundIndex N k) : CompoundIndex N (N - k) :=
  ⟨I.valᶜ, by rw [Finset.card_compl, I.property, Fintype.card_fin]⟩

/-- **The conjugate of a minor is the complementary minor**, up to a sign. -/
theorem conj_minor {k : ℕ} (I J : CompoundIndex N k) :
    ∃ s : ℂ, conj specialUnitaryHom_mem_unitaryGroup (minor I J) =
      s • minor (complIndex I) (complIndex J) := by
  let e := finSumEquivOfFinset J.property (complIndex J).property
  let f := finSumEquivOfFinset I.property (complIndex I).property
  refine ⟨((Equiv.Perm.sign (e.symm.trans f) : ℤ) : ℂ), RepFunctions.ext fun g ↦ ?_⟩
  have hg := mem_specialUnitaryGroup_iff.1 g.property
  have h := det_submatrix_eq_of_mul_eq_one (A := g.valᴴ) (B := g.val)
    (mem_unitaryGroup_iff'.1 hg.1) (by rw [det_conjTranspose, hg.2, star_one]) e f
  rw [conj_apply, RepFunctions.smul_apply, minor_apply, minor_apply, compoundMatrix,
    compoundMatrix, ← det_conjTranspose, conjTranspose_submatrix]
  exact h

theorem conj_mem_minorSpace {f : Space (specialUnitaryHom (Fin N))} (hf : f ∈ minorSpace N) :
    conj specialUnitaryHom_mem_unitaryGroup f ∈ minorSpace N := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k, I, J⟩, rfl⟩ := hf
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have h1 : minor I J = 1 := by
        have : IsEmpty (Fin (k : ℕ)) := by rw [hk]; infer_instance
        exact det_isEmpty
      have h2 : conj specialUnitaryHom_mem_unitaryGroup (minor I J) = minor I J := by
        rw [h1]
        exact RepFunctions.ext fun g ↦ by simp
      change conj _ (minor I J) ∈ _
      rw [h2]
      exact minor_mem k.isLt I J
    · obtain ⟨s, hs⟩ := conj_minor I J
      change conj _ (minor I J) ∈ _
      rw [hs]
      exact Submodule.smul_mem _ _ (minor_mem (by have := k.isLt; omega) _ _)
  | zero =>
    rw [show conj specialUnitaryHom_mem_unitaryGroup (0 : Space (specialUnitaryHom (Fin N))) = 0
      from RepFunctions.ext fun g ↦ by simp]
    exact Submodule.zero_mem _
  | add f h _ _ hf hh =>
    rw [conj_add]
    exact Submodule.add_mem _ hf hh
  | smul r f _ hf =>
    rw [conj_smul]
    exact Submodule.smul_mem _ _ hf

/-! ### The centre -/

/-- The element `-1` of `SU(N)` for even `N`. -/
def negOne (hN : Even N) : specialUnitaryGroup (Fin N) ℂ :=
  ⟨-1, mem_specialUnitaryGroup_iff.2 
    ⟨mem_unitaryGroup_iff.2 (by simp), by simp [det_neg, hN.neg_one_pow]⟩⟩

theorem specialUnitaryHom_negOne (hN : Even N) : specialUnitaryHom (Fin N) (negOne hN) = -1 :=
  rfl

theorem leftHom_minor (hN : Even N) {k : ℕ} (I J : CompoundIndex N k) :
    leftHom (specialUnitaryHom (Fin N)) (negOne hN) (minor I J) = (-1 : ℂ) ^ k • minor I J := by
  refine RepFunctions.ext fun g ↦ ?_
  have h : ((negOne hN)⁻¹ * g).val = -g.val := by
    change star (-1 : Matrix (Fin N) (Fin N) ℂ) * g.val = _
    simp
  rw [leftHom_apply, leftTranslate_apply, RepFunctions.smul_apply, minor_apply, minor_apply, h,
    compoundMatrix, compoundMatrix, submatrix_neg]
  change (-(g.val.submatrix _ _)).det = _
  rw [det_neg, Fintype.card_fin]

theorem leftHom_mem_minorSpace (hN : Even N) {f : Space (specialUnitaryHom (Fin N))}
    (hf : f ∈ minorSpace N) : leftHom (specialUnitaryHom (Fin N)) (negOne hN) f ∈ minorSpace N := by
  refine (Submodule.span_le 
    (p := (minorSpace N).comap (leftHom (specialUnitaryHom (Fin N)) (negOne hN)))).2 ?_ hf
  rintro _ ⟨⟨k, I, J⟩, rfl⟩
  change leftHom (specialUnitaryHom (Fin N)) (negOne hN) (minor I J) ∈ minorSpace N
  rw [leftHom_minor]
  exact Submodule.smul_mem _ _ (minor_mem k.isLt _ _)

/-! ### The embedding algebra -/

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- **For even `N` the embedding algebra of `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}` preserves the symmetric
form `∫ f(g) h(-g) dg`.** -/
theorem embeddingAlgebra_le_skewAdjoint_minorSpace (hN : Even N) :
    embeddingAlgebra μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
        (minorSpace N) ≤
      skewAdjointLieSubalgebra (form μ continuous_specialUnitaryHom (minorSpace N) (negOne hN)) :=
  embeddingAlgebra_le_skewAdjoint μ _ _ (specialUnitaryHom_negOne hN)
    (fun _ ↦ conj_mem_minorSpace) fun _ ↦ leftHom_mem_minorSpace hN

/-- For even `N` the embedding algebra has dimension at most `D(D-1)/2` with
`D = binom(2N,N) - 1`. At `N = 2` this is `10`, the dimension of `so(5)`. -/
theorem finrank_embeddingAlgebra_minorSpace_le (hN : Even N) :
    finrank ℂ (embeddingAlgebra μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
        (minorSpace N)) ≤
      ((2 * N).choose N - 1) * ((2 * N).choose N - 1 - 1) / 2 :=
  finrank_le_of_le_skewAdjoint (form_symm μ _ (specialUnitaryHom_negOne hN))
    (form_nondegenerate μ _ specialUnitaryHom_mem_unitaryGroup (specialUnitaryHom_negOne hN)
      (fun _ ↦ conj_mem_minorSpace) fun _ ↦ leftHom_mem_minorSpace hN)
    (embeddingAlgebra_le_skewAdjoint_minorSpace μ hN) finrank_minorSpace_le

/-- **The conjecture of arXiv:2112.02090v1 on the antisymmetric representations is false for every
even `N`**: the qubit embedding algebra of `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}` is not the Lie algebra of
`SU(binom(2N,N) - 1)`. Here `μ` is the Haar measure of `SU(N)`, up to normalization, and the Lie
algebras are complex. The source states the conjecture in `body.tex`, line 621; at `N = 2` it
finds the algebra of `SO(5)` itself, so that the conjecture concerns `N ≥ 3`. -/
theorem isEmpty_embeddingAlgebra_equiv_sl (hN : Even N) (h2 : 2 ≤ N) :
    IsEmpty (embeddingAlgebra μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      (minorSpace N) ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin ((2 * N).choose N - 1)) ℂ) := by
  have h := Nat.choose_le_centralBinom 1 N
  rw [Nat.choose_one_right, Nat.centralBinom_eq_two_mul_choose] at h
  exact isEmpty_equiv_sl (form_symm μ _ (specialUnitaryHom_negOne hN))
    (form_nondegenerate μ _ specialUnitaryHom_mem_unitaryGroup (specialUnitaryHom_negOne hN)
      (fun _ ↦ conj_mem_minorSpace) fun _ ↦ leftHom_mem_minorSpace hN)
    (embeddingAlgebra_le_skewAdjoint_minorSpace μ hN) (by omega) finrank_minorSpace_le

end QubitEmbedding

end LGT

end
