/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RedundantInformation
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Conditional mutual information of regions from a symmetry that is a product over three regions

Let `Ω` be a normalized vector of a finite system of sites, and let `A`, `B`, `C` be disjoint
regions. Let a finite abelian group `Z` act by unitaries `t_z` on `C` and `u_z` on `A ∪ B` with
`t_z Ω = u_z Ω`. The statements of `LGTLean/Net/RedundantInformation.lean` for this case, with the
conditional mutual information `I(A : C | B)` of the regional states
(`ManyBody.conditionalMutualInformation`):

* `ManyBody.log_card_le_conditionalMutualInformation`: if `⟨Ω, K t_z Ω⟩ = 0` for every `z ≠ 0` and
  every operator `K` on `B`, then **`I(A : C | B) ≥ log |Z|`**; with errors,
  `ManyBody.log_card_sub_le_conditionalMutualInformation`.
* `ManyBody.exists_visible_charge`, **the converse**: if `I(A : C | B) ≤ log |Z| - η`, then there is
  `z ≠ 0` such that every vector `ψ` with `t_z ψ = ω u_z ψ`, `|ω| ≤ 1`, satisfies
  `η² |1 - ω| ≤ 8 (|Z| - 1) log(e |Z|)² (δ₁ + δ₂)`, where `δ₁`, `δ₂` are the trace norms of the
  differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`. Such a charge can be seen on
  one of these two regions.
* `ManyBody.norm_one_sub_mul_norm_inner_le`: such a vector satisfies
  `|1 - ω| |⟨Ω, t_z Ω⟩| ≤ δ₁ + δ₂`, so `|1 - ω| ≤ δ₁ + δ₂` if `t_z Ω = Ω`
  (`ManyBody.norm_one_sub_le_of_charge`).

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

open Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*} [∀ v, Fintype (β v)]
  [∀ v, DecidableEq (β v)]

omit [Fintype V] [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] in
private theorem union_associate {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (a : RegionConfig β A) (b : RegionConfig β B) (c : RegionConfig β C) :
    configurationCongr β (Finset.union_assoc A B C)
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)).symm
        ((regionUnionEquiv (β := β) hAB).symm (a, b), c)) =
      (regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)).symm
        (a, (regionUnionEquiv (β := β) hBC).symm (b, c)) := by
  funext v
  by_cases ha : (v : V) ∈ A
  · simp [configurationCongr_apply, regionUnionEquiv, ha]
  · by_cases hb : (v : V) ∈ B
    · simp [configurationCongr_apply, regionUnionEquiv, ha, hb]
    · simp [configurationCongr_apply, regionUnionEquiv, ha, hb]

section Three

variable {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)

/-- The state of three disjoint regions as a matrix on the product of their configurations. -/
def threeState (Ω : EuclideanSpace ℂ (Config β)) :
    Matrix (RegionConfig β A × RegionConfig β B × RegionConfig β C)
      (RegionConfig β A × RegionConfig β B × RegionConfig β C) ℂ :=
  (regionState Ω (A ∪ (B ∪ C))).submatrix
    ((regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)).trans
      ((Equiv.refl _).prodCongr (regionUnionEquiv (β := β) hBC))).symm
    ((regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)).trans
      ((Equiv.refl _).prodCongr (regionUnionEquiv (β := β) hBC))).symm

variable (Ω : EuclideanSpace ℂ (Config β))

omit [∀ v, DecidableEq (β v)] in
theorem threeState_posSemidef : (threeState hAB hAC hBC Ω).PosSemidef :=
  (regionState_posSemidef _ Ω).submatrix _

omit [∀ v, DecidableEq (β v)] in
theorem trace_threeState : (threeState hAB hAC hBC Ω).trace = ((‖Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [threeState, trace_submatrix_equiv, trace_regionState]

omit [∀ v, DecidableEq (β v)] in
private theorem reassoc_threeState : reassoc (threeState hAB hAC hBC Ω) =
    (regionState Ω ((A ∪ B) ∪ C)).submatrix
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)).trans
        ((regionUnionEquiv (β := β) hAB).prodCongr (Equiv.refl _))).symm
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)).trans
        ((regionUnionEquiv (β := β) hAB).prodCongr (Equiv.refl _))).symm := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  change regionState Ω (A ∪ (B ∪ C))
    ((regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)).symm
      (a, (regionUnionEquiv (β := β) hBC).symm (b, c)))
    ((regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)).symm
      (a', (regionUnionEquiv (β := β) hBC).symm (b', c'))) =
    regionState Ω ((A ∪ B) ∪ C)
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)).symm
        ((regionUnionEquiv (β := β) hAB).symm (a, b), c))
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)).symm
        ((regionUnionEquiv (β := β) hAB).symm (a', b'), c'))
  rw [← union_associate hAB hAC hBC a b c, ← union_associate hAB hAC hBC a' b' c']
  exact congrFun (congrFun (regionMatrix_congr_region β
    (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) (Finset.union_assoc A B C)) _) _

omit [∀ v, DecidableEq (β v)] in
theorem partialTraceRight_threeState : partialTraceRight (reassoc (threeState hAB hAC hBC Ω)) =
    (regionState Ω (A ∪ B)).submatrix (regionUnionEquiv (β := β) hAB).symm
      (regionUnionEquiv (β := β) hAB).symm := by
  rw [reassoc_threeState]
  have h := partialTraceRight_regionState_union (X := β) (B := A ∪ B) (C := C)
    (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩) Ω
  rw [← h, Matrix.partialTraceRight_submatrix_left]
  rfl

omit [∀ v, DecidableEq (β v)] in
theorem partialTraceLeft_threeState : partialTraceLeft (threeState hAB hAC hBC Ω) =
    (regionState Ω (B ∪ C)).submatrix (regionUnionEquiv (β := β) hBC).symm
      (regionUnionEquiv (β := β) hBC).symm := by
  have h := partialTraceLeft_regionMatrix_union β
    (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) A (B ∪ C)
    (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩)
  rw [regionState, ← h]
  ext i j
  simp only [partialTraceLeft_apply, submatrix_apply]
  rfl

/-- The combination of entropies is the conditional mutual information of the regions. -/
theorem entropies_threeState :
    vonNeumannEntropy (partialTraceRight (reassoc (threeState hAB hAC hBC Ω)))
        (partialTraceRight_isHermitian
          ((threeState_posSemidef hAB hAC hBC Ω).isHermitian.submatrix _)) +
      vonNeumannEntropy (partialTraceLeft (threeState hAB hAC hBC Ω))
        (partialTraceLeft_isHermitian (threeState_posSemidef hAB hAC hBC Ω).isHermitian) -
      vonNeumannEntropy (partialTraceRight (partialTraceLeft (threeState hAB hAC hBC Ω)))
        (partialTraceRight_isHermitian
          (partialTraceLeft_isHermitian (threeState_posSemidef hAB hAC hBC Ω).isHermitian)) -
      vonNeumannEntropy (threeState hAB hAC hBC Ω)
        (threeState_posSemidef hAB hAC hBC Ω).isHermitian =
    conditionalMutualInformation β Ω A C B := by
  have hB : partialTraceRight (partialTraceLeft (threeState hAB hAC hBC Ω)) = regionState Ω B := by
    rw [partialTraceLeft_threeState]
    exact partialTraceRight_regionState_union hBC Ω
  rw [vonNeumannEntropy_congr hB _ (regionState_posSemidef B Ω).isHermitian,
    vonNeumannEntropy_congr (partialTraceRight_threeState hAB hAC hBC Ω) _
      ((regionState_posSemidef (A ∪ B) Ω).submatrix _).isHermitian,
    vonNeumannEntropy_congr (partialTraceLeft_threeState hAB hAC hBC Ω) _
      ((regionState_posSemidef (B ∪ C) Ω).submatrix _).isHermitian,
    vonNeumannEntropy_submatrix_equiv (regionUnionEquiv (β := β) hAB).symm _
      (regionState_posSemidef (A ∪ B) Ω).isHermitian,
    vonNeumannEntropy_submatrix_equiv (regionUnionEquiv (β := β) hBC).symm _
      (regionState_posSemidef (B ∪ C) Ω).isHermitian]
  unfold threeState
  rw [vonNeumannEntropy_submatrix_equiv _ _ (regionState_posSemidef (A ∪ (B ∪ C)) Ω).isHermitian,
    conditionalMutualInformation, Finset.union_comm C B, Finset.union_assoc A C B,
    Finset.union_comm C B]
  rfl

/-- An identity of operators on the vector is one of matrices on the state. -/
theorem threeState_mul_eq {t : Matrix (RegionConfig β C) (RegionConfig β C) ℂ}
    {u : Matrix (RegionConfig β (A ∪ B)) (RegionConfig β (A ∪ B)) ℂ} {ω : ℂ}
    (h : toEuclideanLin (place C t) Ω = ω • toEuclideanLin (place (A ∪ B) u) Ω) :
    ((1 : Matrix (RegionConfig β A × RegionConfig β B) (RegionConfig β A × RegionConfig β B) ℂ) ⊗ₖ
        t) * reassoc (threeState hAB hAC hBC Ω) =
      ω • ((u.submatrix (regionUnionEquiv (β := β) hAB).symm (regionUnionEquiv (β := β) hAB).symm ⊗ₖ
        (1 : Matrix (RegionConfig β C) (RegionConfig β C) ℂ)) *
          reassoc (threeState hAB hAC hBC Ω)) := by
  have hD : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [reassoc_threeState]
  set f := (regionUnionEquiv (β := β) hD).trans
    ((regionUnionEquiv (β := β) hAB).prodCongr (Equiv.refl _)) with hf
  have key (K : Matrix (RegionConfig β (A ∪ B)) (RegionConfig β (A ∪ B)) ℂ)
      (L : Matrix (RegionConfig β C) (RegionConfig β C) ℂ) :
      place (A ∪ B ∪ C) ((K.submatrix (regionUnionEquiv (β := β) hAB).symm
        (regionUnionEquiv (β := β) hAB).symm ⊗ₖ L).submatrix f f) =
        place (A ∪ B) K * place C L := by
    rw [← place_union_kronecker hD K L]
    congr 1
    ext i j
    simp [hf, kroneckerMap_apply]
  refine Matrix.ext_iff_trace_mul_right.mpr fun N ↦ ?_
  have h1 (M : Matrix ((RegionConfig β A × RegionConfig β B) × RegionConfig β C)
      ((RegionConfig β A × RegionConfig β B) × RegionConfig β C) ℂ) :
      ((M * (regionState Ω (A ∪ B ∪ C)).submatrix f.symm f.symm) * N).trace =
        ⟪Ω, toEuclideanLin (place (A ∪ B ∪ C) (N.submatrix f f))
          (toEuclideanLin (place (A ∪ B ∪ C) (M.submatrix f f)) Ω)⟫_ℂ := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      trace_regionState_submatrix_mul f Ω (N * M), ← submatrix_mul_equiv N M f f f, place_mul]
    congr 1
    rw [toLpLin_mul_same]
    rfl
  have h2 := key 1 t
  have h3 := key u 1
  rw [place_one, Matrix.one_mul, submatrix_one_equiv] at h2
  rw [place_one, Matrix.mul_one] at h3
  rw [Matrix.smul_mul, trace_smul, h1, h1, h2, h3, h, map_smul, inner_smul_right, smul_eq_mul]

/-- The operators that remain on `B`. -/
theorem trace_tracedState_threeState (t : Matrix (RegionConfig β C) (RegionConfig β C) ℂ)
    (K : Matrix (RegionConfig β B) (RegionConfig β B) ℂ) :
    (tracedState t (threeState hAB hAC hBC Ω) * K).trace =
      ⟪Ω, toEuclideanLin (place B K) (toEuclideanLin (place C t) Ω)⟫_ℂ := by
  rw [tracedState_eq_right, trace_partialTraceRight_mul, partialTraceLeft_threeState,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, trace_regionState_submatrix_mul]
  have h : (K ⊗ₖ t).submatrix (regionUnionEquiv hBC) (regionUnionEquiv hBC) =
      reindex (regionUnionEquiv hBC).symm (regionUnionEquiv hBC).symm (K ⊗ₖ t) := by
    rw [reindex_apply, Equiv.symm_symm]
  rw [h, place_union_kronecker]
  congr 1
  rw [toLpLin_mul_same]
  rfl

end Three

/-! ### The bound -/

section Group

variable {Z : Type*} [AddCommGroup Z] [Fintype Z] [DecidableEq Z] {A B C : Finset V}
  {t : Z → Matrix (RegionConfig β C) (RegionConfig β C) ℂ}
  {u : Z → Matrix (RegionConfig β (A ∪ B)) (RegionConfig β (A ∪ B)) ℂ}
  {Ω : EuclideanSpace ℂ (Config β)}

omit [Fintype Z] [DecidableEq Z] in
private theorem isUnitaryFamily_submatrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {u : Z → Matrix n n ℂ} (hu : IsUnitaryFamily u) (e : m ≃ n) :
    IsUnitaryFamily fun z ↦ (u z).submatrix e e where
  zero := by rw [hu.zero, submatrix_one_equiv]
  add z w := by rw [hu.add, submatrix_mul_equiv]
  star z := by rw [conjTranspose_submatrix, hu.star]

private theorem log_card_sub_le_of_traceNorm (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) (hΩ : ‖Ω‖ = 1)
    (h : ∀ z, toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω) {δ : ℝ}
    (hδ : (∑ z ∈ Finset.univ.erase 0,
      traceNorm (tracedState (t z) (threeState hAB hAC hBC Ω))) / 2 ≤ δ) :
    Real.log (Fintype.card Z) - 4 * √δ * Real.log (Real.exp 1 * Fintype.card Z) ≤
      conditionalMutualInformation β Ω A C B := by
  rw [← entropies_threeState hAB hAC hBC Ω]
  refine log_card_sub_le_condMutualInfo ht
    (isUnitaryFamily_submatrix hu (regionUnionEquiv (β := β) hAB).symm)
    (threeState_posSemidef hAB hAC hBC Ω) (by rw [trace_threeState, hΩ]; simp) (fun z ↦ ?_) hδ
  have h1 := threeState_mul_eq hAB hAC hBC Ω (ω := 1) (by rw [one_smul]; exact h z)
  rwa [one_smul] at h1

/-- **Conditional mutual information from a symmetry that is a product over three regions.** Let
`t` and `u` be unitary representations of a finite abelian group `Z` on `C` and on `A ∪ B`, and let
the normalized vector `Ω` satisfy `t_z Ω = u_z Ω` for all `z`. If `|⟨Ω, K t_z Ω⟩| ≤ ε_z ‖K‖` for
`z ≠ 0` and every operator `K` on `B`, then `log |Z| - 4 √δ log(e |Z|) ≤ I(A : C | B)` with
`2 δ = ∑_{z ≠ 0} ε_z`. The dimensions do not enter. -/
theorem log_card_sub_le_conditionalMutualInformation (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) (hΩ : ‖Ω‖ = 1)
    (h : ∀ z, toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    {ε : Z → ℝ} (hε : ∀ z ≠ 0, ∀ K : Matrix (RegionConfig β B) (RegionConfig β B) ℂ,
      ‖⟪Ω, toEuclideanLin (place B K) (toEuclideanLin (place C (t z)) Ω)⟫_ℂ‖ ≤ ε z * ‖K‖) :
    Real.log (Fintype.card Z) - 4 * √((∑ z ∈ Finset.univ.erase 0, ε z) / 2) *
        Real.log (Real.exp 1 * Fintype.card Z) ≤
      conditionalMutualInformation β Ω A C B := by
  refine log_card_sub_le_of_traceNorm hAB hAC hBC ht hu hΩ h (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun z hz ↦ ?_) zero_le_two)
  have hz0 := Finset.ne_of_mem_erase hz
  refine traceNorm_le_of_forall_contraction _ _ fun U hU ↦ ?_
  have h1 : ((tracedState (t z) (threeState hAB hAC hBC Ω))ᴴ * U).trace =
      star ((tracedState (t z) (threeState hAB hAC hBC Ω) * Uᴴ).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  have h2 : 0 ≤ ε z := by
    have h3 := (norm_nonneg _).trans (hε z hz0 1)
    by_contra h4
    have h5 : ‖(1 : Matrix (RegionConfig β B) (RegionConfig β B) ℂ)‖ = 0 := by
      have := norm_nonneg (1 : Matrix (RegionConfig β B) (RegionConfig β B) ℂ)
      nlinarith
    have h6 := norm_eq_zero.1 h5
    have h7 : (Ω : EuclideanSpace ℂ (Config β)) = 0 := by
      have h8 : place B (1 : Matrix (RegionConfig β B) (RegionConfig β B) ℂ) = 1 := place_one
      rw [h6, place_zero] at h8
      have h9 := congrArg (fun M ↦ toEuclideanLin M Ω) h8
      simpa using h9.symm
    rw [h7, norm_zero] at hΩ
    exact zero_ne_one hΩ
  rw [h1, norm_star, trace_tracedState_threeState]
  refine (hε z hz0 _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_right h2 hU

omit [DecidableEq Z] in
/-- **The exact case**: if `⟨Ω, K t_z Ω⟩ = 0` for every `z ≠ 0` and every operator `K` on `B`, then
`I(A : C | B) ≥ log |Z|`. -/
theorem log_card_le_conditionalMutualInformation (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) (hΩ : ‖Ω‖ = 1)
    (h : ∀ z, toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    (h0 : ∀ z ≠ 0, ∀ K : Matrix (RegionConfig β B) (RegionConfig β B) ℂ,
      ⟪Ω, toEuclideanLin (place B K) (toEuclideanLin (place C (t z)) Ω)⟫_ℂ = 0) :
    Real.log (Fintype.card Z) ≤ conditionalMutualInformation β Ω A C B := by
  classical
  have h1 := log_card_sub_le_conditionalMutualInformation hAB hAC hBC ht hu hΩ h (ε := 0)
    fun z hz K ↦ by rw [h0 z hz K, norm_zero, Pi.zero_apply, zero_mul]
  simpa using h1

/-! ### Charges -/

/-- The trace norms of the differences of two states on `A ∪ B` and on `B ∪ C`. -/
def annulusDistance (A B C : Finset V) (Ω ψ : EuclideanSpace ℂ (Config β)) : ℝ :=
  traceNorm (regionState Ω (A ∪ B) - regionState ψ (A ∪ B)) +
    traceNorm (regionState Ω (B ∪ C) - regionState ψ (B ∪ C))

private theorem traceNorm_submatrix_sub_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e : m ≃ n) (M N : Matrix m m ℂ) :
    traceNorm (M.submatrix e.symm e.symm - N.submatrix e.symm e.symm) ≤ traceNorm (M - N) := by
  have h2 : M.submatrix e.symm e.symm - N.submatrix e.symm e.symm = reindex e e (M - N) := rfl
  rw [h2, traceNorm_reindex]

omit [Fintype Z] [DecidableEq Z] in
private theorem mul_traceNorm_le_annulusDistance (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) {z : Z}
    (h : toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    {ψ : EuclideanSpace ℂ (Config β)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : toEuclideanLin (place C (t z)) ψ = ω • toEuclideanLin (place (A ∪ B) (u z)) ψ) :
    ‖1 - ω‖ * traceNorm (tracedState (t z) (threeState hAB hAC hBC Ω)) ≤
      annulusDistance A B C Ω ψ := by
  have h1 := threeState_mul_eq hAB hAC hBC Ω (ω := 1) (by rw [one_smul]; exact h)
  rw [one_smul] at h1
  have h2 := threeState_mul_eq hAB hAC hBC ψ hψ
  have h3 := (isUnitaryFamily_submatrix hu
    (regionUnionEquiv (β := β) hAB).symm).conjTranspose_mul_self z
  have h4 : traceNorm (partialTraceRight (reassoc (threeState hAB hAC hBC Ω)) -
      partialTraceRight (reassoc (threeState hAB hAC hBC ψ))) ≤
        traceNorm (regionState Ω (A ∪ B) - regionState ψ (A ∪ B)) := by
    rw [partialTraceRight_threeState, partialTraceRight_threeState]
    exact traceNorm_submatrix_sub_le _ _ _
  have h5 : traceNorm (partialTraceLeft (threeState hAB hAC hBC Ω) -
      partialTraceLeft (threeState hAB hAC hBC ψ)) ≤
        traceNorm (regionState Ω (B ∪ C) - regionState ψ (B ∪ C)) := by
    rw [partialTraceLeft_threeState, partialTraceLeft_threeState]
    exact traceNorm_submatrix_sub_le _ _ _
  exact traceNorm_tracedState_le_of_charge (ht.conjTranspose_mul_self z) h3 hω h1 h2 h4 h5

omit [DecidableEq Z] in
/-- **Without the topological term a charge can be seen.** Let `t_z Ω = u_z Ω` as in
`ManyBody.log_card_sub_le_conditionalMutualInformation`, and let `I(A : C | B) ≤ log |Z| - η` with
`η ≥ 0`. Then there is `z ≠ 0` such that for **every** vector `ψ` with `t_z ψ = ω u_z ψ`, `|ω| ≤ 1`,
the trace norms `δ₁` and `δ₂` of the differences of the states of `Ω` and `ψ` on `A ∪ B` and on
`B ∪ C` satisfy `η² |1 - ω| ≤ 8 (|Z| - 1) log(e |Z|)² (δ₁ + δ₂)`. -/
theorem exists_visible_charge [Nontrivial Z] (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) (hΩ : ‖Ω‖ = 1)
    (h : ∀ z, toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    {η : ℝ} (hη : 0 ≤ η)
    (hI : conditionalMutualInformation β Ω A C B ≤ Real.log (Fintype.card Z) - η) :
    ∃ z : Z, z ≠ 0 ∧ ∀ (ψ : EuclideanSpace ℂ (Config β)) (ω : ℂ), ‖ω‖ ≤ 1 →
      toEuclideanLin (place C (t z)) ψ = ω • toEuclideanLin (place (A ∪ B) (u z)) ψ →
      η ^ 2 * ‖1 - ω‖ ≤ 8 * (Fintype.card Z - 1) * Real.log (Real.exp 1 * Fintype.card Z) ^ 2 *
        annulusDistance A B C Ω ψ := by
  classical
  set s : Z → ℝ := fun z ↦ traceNorm (tracedState (t z) (threeState hAB hAC hBC Ω)) with hs
  have hs0 (z) : 0 ≤ s z := traceNorm_nonneg _
  obtain ⟨z₁, hz₁⟩ := exists_ne (0 : Z)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (Finset.univ.erase (0 : Z)) s
    ⟨z₁, Finset.mem_erase.2 ⟨hz₁, Finset.mem_univ _⟩⟩
  set L := Real.log (Real.exp 1 * Fintype.card Z) with hL
  have hN : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ w ∈ Finset.univ.erase 0, s w ≤ (Fintype.card Z - 1) * s z := by
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans (le_of_eq ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have h1 := log_card_sub_le_of_traceNorm hAB hAC hBC ht hu hΩ h
    (div_le_div_of_nonneg_right hsum zero_le_two)
  have h2 : η ≤ 4 * √((Fintype.card Z - 1) * s z / 2) * L := by linarith
  have h3 : 0 ≤ (Fintype.card Z - 1) * s z / 2 :=
    div_nonneg (mul_nonneg (by linarith) (hs0 z)) zero_le_two
  have h4 : η ^ 2 ≤ 8 * (Fintype.card Z - 1) * L ^ 2 * s z := by
    refine (pow_le_pow_left₀ hη h2 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt h3]
    ring
  refine ⟨z, Finset.ne_of_mem_erase hz, fun ψ ω hω hψ ↦ ?_⟩
  have h5 := mul_traceNorm_le_annulusDistance hAB hAC hBC ht hu (h z) hω hψ
  calc η ^ 2 * ‖1 - ω‖ ≤ 8 * (Fintype.card Z - 1) * L ^ 2 * s z * ‖1 - ω‖ :=
        mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = 8 * (Fintype.card Z - 1) * L ^ 2 * (‖1 - ω‖ * s z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))

omit [Fintype Z] [DecidableEq Z] in
/-- **A unitary with a mean value makes the charge visible**: every vector `ψ` with
`t_z ψ = ω u_z ψ`, `|ω| ≤ 1`, satisfies `|1 - ω| |⟨Ω, t_z Ω⟩| ≤ δ₁ + δ₂`. -/
theorem norm_one_sub_mul_norm_inner_le (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) {z : Z}
    (h : toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    {ψ : EuclideanSpace ℂ (Config β)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : toEuclideanLin (place C (t z)) ψ = ω • toEuclideanLin (place (A ∪ B) (u z)) ψ) :
    ‖1 - ω‖ * ‖⟪Ω, toEuclideanLin (place C (t z)) Ω⟫_ℂ‖ ≤ annulusDistance A B C Ω ψ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_traceNorm_le_annulusDistance hAB hAC hBC ht hu h hω hψ)
  have h1 := trace_tracedState_threeState hAB hAC hBC Ω (t z) 1
  rw [Matrix.mul_one, place_one, toLpLin_one, LinearMap.id_apply] at h1
  rw [← h1]
  exact norm_trace_le_traceNorm _

omit [Fintype Z] [DecidableEq Z] in
/-- **A unitary with a definite value makes the charge visible**: if even `t_z Ω = Ω`, then every
vector `ψ` with `t_z ψ = ω u_z ψ`, `|ω| ≤ 1`, satisfies `|1 - ω| ≤ δ₁ + δ₂`. -/
theorem norm_one_sub_le_of_charge (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) (hΩ : ‖Ω‖ = 1) {z : Z}
    (h : toEuclideanLin (place C (t z)) Ω = toEuclideanLin (place (A ∪ B) (u z)) Ω)
    (h1 : toEuclideanLin (place C (t z)) Ω = Ω)
    {ψ : EuclideanSpace ℂ (Config β)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : toEuclideanLin (place C (t z)) ψ = ω • toEuclideanLin (place (A ∪ B) (u z)) ψ) :
    ‖1 - ω‖ ≤ annulusDistance A B C Ω ψ := by
  have h2 := norm_one_sub_mul_norm_inner_le hAB hAC hBC ht hu h hω hψ
  have h3 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  rwa [h1, h3, norm_one, mul_one] at h2

end Group

end ManyBody

end
