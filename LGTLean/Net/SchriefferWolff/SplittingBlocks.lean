/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Perturbation
import LGTLean.Net.SchriefferWolff.SplittingOrders
import LGTLean.Net.SchriefferWolff.SplittingUniqueness
import Mathlib.RingTheory.Idempotents

/-!
# Splittings of a derivation by blocks

Let `p_i`, `i ∈ ι`, be a finite family of orthogonal idempotents of a normed algebra with sum `1`,
and `δ` a closed derivation with `δ(p_i) = 0`. The block-diagonal part of `X` is
`𝒟(X) = Σ_i p_i X p_i` (`ManyBody.pinching`); its range is the set of the elements that commute
with every `p_i`. If `δ` has for every `i` an inverse `L_i` between `p_i` and `1 - p_i`
(`ManyBody.IsDerivationInverse`), then `L = (1 / 2) Σ_i L_i` satisfies `δ(L X) = X - 𝒟(X)`, because
every off-diagonal block belongs to two of the pairs `p_i`, `1 - p_i`. This is a reduced splitting
(`ManyBody.BlockSplitting.ofFamily`, `ManyBody.BlockSplitting.isReduced_ofFamily`), with
`‖L‖ ≤ |ι| κ / 2` for `‖L_i‖ ≤ κ`. The algebra has no star, and `δ` may be the commutator with an
unbounded operator. For bounded self-adjoint
`H₀` a bound independent of the number of blocks is in
`LGTLean.Net.SchriefferWolff.SplittingSpectral`.

For two blocks `p₀`, `1 - p₀` the splitting is `𝒟`, `L` with the inverse `L` itself
(`ManyBody.BlockSplitting.ofInverse`). The series of `LGTLean.Net.SchriefferWolff.Splitting` is then
the one of `LGTLean.Net.SchriefferWolff.Series`, whose coefficients are those of `x coth x` and
`tanh (x / 2)` (`ManyBody.BlockSplitting.generatorCoeff_ofInverse`,
`ManyBody.BlockSplitting.effectiveCoeff_ofInverse`). The two recursions differ, and the one for two
blocks gives the better radius `5 κ ‖V‖ |ε| ≤ 1` in place of `10 κ ‖V‖ |ε| ≤ 1`.

The file states no gauge theory and belongs in QICLean.

Source for two blocks: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 853–1015. Families of more than two blocks are not in the source.

## Main definitions

* `ManyBody.pinching` — `X ↦ Σ_i p_i X p_i`.
* `ManyBody.BlockSplitting.ofInverse`, `ManyBody.BlockSplitting.ofFamily`.

## Main results

* `ManyBody.mem_range_pinching` — the range of `𝒟`.
* `ManyBody.norm_pinching_le` — `𝒟` is a contraction for projections in a C*-algebra.
* `ManyBody.BlockSplitting.isReduced_ofInverse`, `ManyBody.BlockSplitting.isReduced_ofFamily`.
* `ManyBody.BlockSplitting.generatorCoeff_ofInverse`,
  `ManyBody.BlockSplitting.effectiveCoeff_ofInverse` — the comparison with the series for two
  blocks.
-/

open Finset
open scoped Nat

namespace ManyBody

/-! ### The block-diagonal part for a finite family -/

section Pinching

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {ι : Type*} [Fintype ι] {p : ι → A}

/-- **The block-diagonal part** `𝒟(X) = Σ_i p_i X p_i`. -/
noncomputable def pinching (p : ι → A) : A →L[ℂ] A :=
  ∑ i, ContinuousLinearMap.mulLeftRight ℂ A (p i) (p i)

theorem pinching_apply (p : ι → A) (X : A) : pinching p X = ∑ i, p i * X * p i := by
  simp [pinching]

theorem norm_pinching_le_sum (p : ι → A) (X : A) :
    ‖pinching p X‖ ≤ (∑ i, ‖p i‖ ^ 2) * ‖X‖ := by
  rw [pinching_apply, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans_eq (by ring))

/-- `Σ_i 𝒪_i(X) = 2 (X - 𝒟(X))` for the block-off-diagonal parts `𝒪_i` of the pairs `p_i`,
`1 - p_i`. -/
theorem sum_offDiag (h1 : ∑ i, p i = 1) (X : A) :
    ∑ i, offDiag (p i) X = (2 : ℂ) • (X - pinching p X) := by
  have h2 : ∀ i, offDiag (p i) X = p i * X + X * p i - (2 : ℂ) • (p i * X * p i) := fun i ↦ by
    rw [offDiag, two_smul]
    noncomm_ring
  simp only [h2]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, h1, one_mul, mul_one, ← smul_sum,
    pinching_apply, smul_sub, two_smul ℂ X]

variable (hp : CompleteOrthogonalIdempotents p)
include hp

theorem mul_pinching (i : ι) (X : A) : p i * pinching p X = p i * X * p i := by
  classical
  rw [pinching_apply, mul_sum, sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (hp.idem i).eq]
  · intro j _ hj
    rw [← mul_assoc, ← mul_assoc, hp.ortho hj.symm, zero_mul, zero_mul]
  · exact fun h ↦ absurd (mem_univ i) h

theorem pinching_mul (i : ι) (X : A) : pinching p X * p i = p i * X * p i := by
  classical
  rw [pinching_apply, sum_mul, sum_eq_single i]
  · rw [mul_assoc, (hp.idem i).eq]
  · intro j _ hj
    rw [mul_assoc, hp.ortho hj, mul_zero]
  · exact fun h ↦ absurd (mem_univ i) h

theorem commute_pinching (i : ι) (X : A) : Commute (p i) (pinching p X) :=
  (mul_pinching hp i X).trans (pinching_mul hp i X).symm

omit hp in
/-- `𝒟(C X) = C 𝒟(X)` for `C` commuting with every `p_i`. -/
theorem pinching_mul_left {C : A} (hC : ∀ i, Commute (p i) C) (X : A) :
    pinching p (C * X) = C * pinching p X := by
  rw [pinching_apply, pinching_apply, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, (hC i).eq, ← mul_assoc, ← mul_assoc]

omit hp in
/-- `𝒟(X C) = 𝒟(X) C` for `C` commuting with every `p_i`. -/
theorem pinching_mul_right {C : A} (hC : ∀ i, Commute (p i) C) (X : A) :
    pinching p (X * C) = pinching p X * C := by
  rw [pinching_apply, pinching_apply, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_assoc]
  rw [(hC i).eq]

theorem pinching_one : pinching p 1 = 1 := by
  rw [pinching_apply, ← hp.complete]
  exact sum_congr rfl fun i _ ↦ by rw [hp.complete, mul_one, (hp.idem i).eq]

theorem pinching_eq_self {C : A} (hC : ∀ i, Commute (p i) C) : pinching p C = C := by
  have h := pinching_mul_left hC 1
  rwa [mul_one, pinching_one hp, mul_one] at h

/-- **The range of `𝒟`** consists of the elements that commute with every `p_i`. -/
theorem mem_range_pinching {X : A} :
    X ∈ Set.range (pinching p) ↔ ∀ i, Commute (p i) X :=
  ⟨by rintro ⟨Y, rfl⟩ i; exact commute_pinching hp i Y, fun h ↦ ⟨X, pinching_eq_self hp h⟩⟩

/-- `𝒟` vanishes on the elements that are block-off-diagonal for one of the pairs `p_i`,
`1 - p_i`. -/
theorem pinching_eq_zero {i : ι} {X : A} (hX : IsOffDiag (p i) X) : pinching p X = 0 := by
  classical
  rw [pinching_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h]
    exact ((isOffDiag_iff (hp.idem i)).mp hX).1
  · rw [← hX, mul_add, add_mul, ← mul_assoc, hp.ortho h, zero_mul, zero_mul, zero_add, mul_assoc,
      mul_assoc, hp.ortho (Ne.symm h), mul_zero, mul_zero]

end Pinching

section PinchingStar

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] {p : ι → A}

theorem star_pinching (hs : ∀ i, IsSelfAdjoint (p i)) (X : A) :
    star (pinching p X) = pinching p (star X) := by
  rw [pinching_apply, pinching_apply, star_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, star_mul, (hs i).star_eq, mul_assoc]

/-- **`𝒟` is a contraction** for a complete family of orthogonal projections. -/
theorem norm_pinching_le (hp : CompleteOrthogonalIdempotents p) (hs : ∀ i, IsSelfAdjoint (p i))
    (X : A) : ‖pinching p X‖ ≤ ‖X‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : star (pinching p X) * pinching p X = ∑ i, p i * (star X * (p i * X)) * p i := by
    rw [star_pinching hs]
    nth_rw 1 [pinching_apply]
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (p i * star X), mul_pinching hp]
    simp only [mul_assoc]
  have h2 : ∀ i, p i * (star X * (p i * X)) * p i ≤ (‖X‖ ^ 2) • p i := fun i ↦ by
    have hle : star X * (p i * X) ≤ algebraMap ℝ A (‖X‖ ^ 2) := by
      have h3 : p i ≤ 1 := by
        rw [← sub_nonneg]
        have h4 : (1 - p i) = star (1 - p i) * (1 - p i) := by
          rw [star_sub, star_one, (hs i).star_eq, (hp.idem i).one_sub.eq]
        rw [h4]
        exact star_mul_self_nonneg _
      have h4 := star_left_conjugate_le_conjugate h3 X
      rw [mul_one, mul_assoc] at h4
      refine h4.trans ?_
      have h5 := IsSelfAdjoint.le_algebraMap_norm_self (a := star X * X)
        (IsSelfAdjoint.star_mul_self X)
      rwa [CStarRing.norm_star_mul_self, ← sq] at h5
    have h6 := star_left_conjugate_le_conjugate hle (p i)
    rw [(hs i).star_eq] at h6
    refine h6.trans_eq ?_
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, (hp.idem i).eq]
  have h3 : star (pinching p X) * pinching p X ≤ algebraMap ℝ A (‖X‖ ^ 2) := by
    rw [h1, Algebra.algebraMap_eq_smul_one, ← hp.complete, smul_sum]
    exact sum_le_sum fun i _ ↦ h2 i
  have h4 := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (star_mul_self_nonneg _)).mpr h3
  rw [CStarRing.norm_star_mul_self, ← sq] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4

end PinchingStar

namespace BlockSplitting

/-! ### Two blocks -/

section Two

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {p₀ : A} {δ : A →ₗ.[ℂ] A} {κ : ℝ}
  {L : A →L[ℂ] A}

theorem _root_.ManyBody.pinching_two (p₀ X : A) :
    pinching ![p₀, 1 - p₀] X = ManyBody.diag p₀ X := by
  rw [pinching_apply, Fin.sum_univ_two]
  rfl

/-- **The splitting for two blocks** `p₀`, `1 - p₀`: `𝒟` is the block-diagonal part and `L` the
inverse of `δ` on the block-off-diagonal elements. -/
noncomputable def ofInverse (hL : IsDerivationInverse p₀ δ κ L) : BlockSplitting δ where
  diag := pinching ![p₀, 1 - p₀]
  prim := L
  mem_graph X := by
    rw [pinching_two, sub_eq_iff_eq_add'.mpr (diag_add_offDiag p₀ X).symm]
    exact hL.mem_graph X

variable (hL : IsDerivationInverse p₀ δ κ L)

theorem ofInverse_diag (X : A) : (ofInverse hL).diag X = ManyBody.diag p₀ X := pinching_two p₀ X

theorem ofInverse_prim (X : A) : (ofInverse hL).prim X = L X := rfl

/-- The block-off-diagonal part of a relation in the graph of a derivation with `δ(p) = 0`. -/
theorem _root_.ManyBody.IsClosedDerivation.offDiag_mem (hδ : IsClosedDerivation δ)
    (hp₀ : (p₀, 0) ∈ δ.graph) {X Y : A} (h : (X, Y) ∈ δ.graph) :
    (offDiag p₀ X, offDiag p₀ Y) ∈ δ.graph := by
  have hq := δ.graph.sub_mem hδ.one_mem hp₀
  rw [Prod.mk_sub_mk, sub_zero] at hq
  have h1 := δ.graph.add_mem (hδ.mul_mem (hδ.mul_mem hp₀ h) hq)
    (hδ.mul_mem (hδ.mul_mem hq h) hp₀)
  simpa only [offDiag, zero_mul, mul_zero, zero_add, add_zero, Prod.mk_add_mk] using h1

/-- `L (δ X) = 𝒪(X)`, for every `X` in the domain. -/
theorem _root_.ManyBody.IsDerivationInverse.apply_of_mem_graph
    (hL : IsDerivationInverse p₀ δ κ L) (hp : IsIdempotentElem p₀) (hδ : IsClosedDerivation δ)
    (hp₀ : (p₀, 0) ∈ δ.graph) {X Y : A} (h : (X, Y) ∈ δ.graph) : L Y = offDiag p₀ X := by
  rw [← hL.apply_offDiag]
  exact hL.apply_eq (isOffDiag_offDiag hp X) (hδ.offDiag_mem hp₀ h)

theorem isReduced_ofInverse (hp : IsIdempotentElem p₀) (hδ : IsClosedDerivation δ)
    (hp₀ : (p₀, 0) ∈ δ.graph) : (ofInverse hL).IsReduced where
  diag_prim X := pinching_eq_zero (.of_isIdempotentElem hp) (i := 0) (hL.isOffDiag X)
  prim_apply {X Y} h := by
    rw [ofInverse_prim, hL.apply_of_mem_graph hp hδ hp₀ h, ofInverse_diag, eq_sub_iff_add_eq']
    exact diag_add_offDiag p₀ X

/-- The constants for two blocks in a C*-algebra: `q = 1` and `ℓ = κ`, that is, the radius
`10 κ ‖V‖ |ε| ≤ 1`. -/
theorem hasBounds_ofInverse {A : Type*} [CStarAlgebra A] {p₀ : A} {δ : A →ₗ.[ℂ] A}
    {L : A →L[ℂ] A} (hL : IsDerivationInverse p₀ δ κ L) (hp : IsStarProjection p₀)
    (hκ : 0 ≤ κ) : (ofInverse hL).HasBounds 1 κ where
  one_le := le_rfl
  nonneg := hκ
  norm_sub_diag_le X := by
    rw [ofInverse_diag, one_mul, sub_eq_iff_eq_add'.mpr (diag_add_offDiag p₀ X).symm]
    exact norm_offDiag_le hp X
  norm_prim_le := hL.norm_le

/-! ### Comparison with the series for two blocks -/

variable [CompleteSpace A] (hp : IsIdempotentElem p₀) (hδ : IsClosedDerivation δ)
  (hp₀ : (p₀, 0) ∈ δ.graph)
include hp hδ hp₀

/-- For small `ε` the generator of the general construction is the sum of the series with the
coefficients of `x coth x`, and the block-diagonal perturbation the one with the coefficients of
`tanh (x / 2)`. -/
private theorem ofInverse_eq (V : A) : ∃ r : ℝ, 0 < r ∧ ∀ ε : ℂ, ‖ε‖ ≤ r →
    (5 * (1 + (1 + ‖(ofInverse hL).diag‖)) * ‖(ofInverse hL).prim‖ * ‖V‖ * ‖ε‖ ≤ 1) ∧
    (5 * ‖L‖ * max ‖ManyBody.diag p₀ V‖ ‖offDiag p₀ V‖ * ‖ε‖ ≤ 1) ∧
    (ofInverse hL).generator (Pi.single 1 V) ε =
      generatorSeries L (ManyBody.diag p₀ V) (offDiag p₀ V) ε ∧
    (ofInverse hL).effective (Pi.single 1 V) ε = ε • ManyBody.diag p₀ V +
      ε • evalSeries tanhSeries
        (adMap (generatorSeries L (ManyBody.diag p₀ V) (offDiag p₀ V) ε)) (offDiag p₀ V) := by
  set P := ofInverse hL with hP
  set v := max ‖ManyBody.diag p₀ V‖ ‖offDiag p₀ V‖ with hv
  set q := 1 + ‖P.diag‖ with hq
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (norm_nonneg _)
  have hv0 : 0 ≤ v := (norm_nonneg _).trans (le_max_left _ _)
  have hL' : IsDerivationInverse p₀ δ ‖L‖ L := { hL with norm_le := L.le_opNorm }
  set c := 5 * (1 + q) * ‖L‖ * (‖V‖ + v) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 / (c + 1), by positivity, fun ε hε ↦ ?_⟩
  have h0 : c * ‖ε‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hε hc0).trans ?_
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h1 : 5 * (1 + q) * ‖L‖ * ‖V‖ * ‖ε‖ ≤ 1 := by
    refine le_trans ?_ h0
    rw [hc]
    gcongr
    linarith
  have h2' : (1 + q) * (‖L‖ * v * ‖ε‖) ≤ 1 / 5 := by
    have : 5 * ((1 + q) * (‖L‖ * v * ‖ε‖)) ≤ c * ‖ε‖ := by
      rw [hc]
      have h3 : 5 * ((1 + q) * (‖L‖ * v * ‖ε‖)) = 5 * (1 + q) * ‖L‖ * v * ‖ε‖ := by ring
      rw [h3]
      gcongr
      linarith [norm_nonneg V]
    linarith
  have hx : 0 ≤ ‖L‖ * v * ‖ε‖ := by positivity
  have h2 : 5 * ‖L‖ * v * ‖ε‖ ≤ 1 := by nlinarith
  have hB : P.HasBounds q ‖L‖ := P.hasBounds_opNorm
  have hD := commute_diag hp V
  have hW := isOffDiag_offDiag hp V
  have hDn : ‖ManyBody.diag p₀ V‖ ≤ v := le_max_left _ _
  have hWn : ‖offDiag p₀ V‖ ≤ v := le_max_right _ _
  have h3 := exp_generatorSeries_mem_graph (norm_nonneg L) hL' hDn hWn h2 hδ hp hD hW
  have h4 := norm_generatorSeries_le (norm_nonneg L) hL' hDn hWn h2
  have h5 := P.exp_generator_smul_mem_graph hB h1 hδ
  have h6 := P.norm_generator_smul_le hB h1
  have hred := isReduced_ofInverse hL hp hδ hp₀
  have hK : Commute p₀ (ε • ManyBody.diag p₀ V + ε • evalSeries tanhSeries
      (adMap (generatorSeries L (ManyBody.diag p₀ V) (offDiag p₀ V) ε)) (offDiag p₀ V)) :=
    (hD.smul_right ε).add_right
      ((commute_transformed (norm_nonneg L) hL' hDn hWn h2 hW).smul_right ε)
  have hSoff := isOffDiag_generatorSeries (norm_nonneg L) hL' hDn hWn h2
  have hhalf : ∀ {x : ℝ}, (1 + q) * x ≤ 1 / 2 → x ≤ 1 / (2 * (1 + q)) := fun {x} hx ↦ by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [diag_add_offDiag] at h3
  have hSg := generatorSeries_mem_graph (norm_nonneg L) hL' hDn hWn h2 hδ.isClosed hp hD hW
  have hS : P.generator (Pi.single 1 V) ε =
      generatorSeries L (ManyBody.diag p₀ V) (offDiag p₀ V) ε :=
    eq_of_mem_graph hred.prim_diag hδ hB (V := ε • V) (by rw [norm_smul]; linarith)
    (P.mem_graph _) ((hred.prim_eq_self_iff (P.mem_graph _)).mpr (hred.diag_prim _))
    (h6.trans (hhalf (by linarith))) ⟨_, rfl⟩ h5 hSg
    ((hred.prim_eq_self_iff hSg).mpr
      (pinching_eq_zero (.of_isIdempotentElem hp) (i := 0) hSoff))
    (h4.trans (hhalf (by linarith)))
    ⟨_, (ofInverse_diag hL _).trans (diag_eq_self hp hK)⟩ h3
  refine ⟨h1, h2, hS, ?_⟩
  rw [hS] at h5
  have h7 := sub_right_injective (LinearPMap.mem_graph_snd_inj δ h5 h3 rfl)
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h8 : ∀ S : A, NormedSpace.exp S * NormedSpace.exp (-S) = 1 := fun S ↦ by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h9 := congrArg (· * NormedSpace.exp
    (-generatorSeries L (ManyBody.diag p₀ V) (offDiag p₀ V) ε)) h7
  simpa only [mul_assoc, h8, mul_one] using h9

/-- **The coefficients of the generator for two blocks**: the general recursion gives those of
arXiv:1105.0675, `Seq2`, line 966. -/
theorem generatorCoeff_ofInverse (V : A) (n : ℕ) : (ofInverse hL).generatorCoeff V n =
    ManyBody.generatorCoeff L (ManyBody.diag p₀ V) (offDiag p₀ V) n := by
  obtain ⟨r, hr, h⟩ := ofInverse_eq hL hp hδ hp₀ V
  have hL' : IsDerivationInverse p₀ δ ‖L‖ L := { hL with norm_le := L.le_opNorm }
  set P := ofInverse hL
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨h1, h2, -, -⟩ := h r hrn.le
  rw [hrn] at h1 h2
  have hB : P.HasBounds (1 + ‖P.diag‖) ‖P.prim‖ := P.hasBounds_opNorm
  have hs : ∀ ρ : ℝ, 0 ≤ ρ → ∀ M, ∑ n ∈ range M, ‖(Pi.single 1 V : ℕ → A) n‖ * ρ ^ n ≤ ‖V‖ * ρ :=
    fun ρ hρ M ↦ sum_norm_single_one_le V hρ M
  have hV0 : (Pi.single 1 V : ℕ → A) 0 = 0 := Pi.single_eq_of_ne zero_ne_one _
  refine congrFun (eq_of_tsum_smul_eq (x := P.generatorCoeff V)
    (C := ‖P.prim‖ * (2 * (‖V‖ * r))) (C' := 5 / 2 * ‖L‖ *
      max ‖ManyBody.diag p₀ V‖ ‖offDiag p₀ V‖ * r) (fun M ↦ ?_) hr
    (sum_norm_generatorCoeff_le (norm_nonneg L) L.le_opNorm (le_max_left _ _) (le_max_right _ _)
      hr.le h2) fun ε hε ↦ ?_) n
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sum_norm_coeff_le hV0 hB hr.le (hs r hr.le)
      (by linarith) M) (norm_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun n _ ↦ ?_
    rw [← mul_assoc]
    gcongr
    exact P.prim.le_opNorm _
  · obtain ⟨h3, h4, h5, -⟩ := h ε hε
    exact (P.hasSum_generator hV0 hB (hs _ (norm_nonneg ε)) (by linarith) le_rfl).tsum_eq.trans h5

/-- **The coefficients of the block-diagonal perturbation for two blocks**: the general recursion
gives those of arXiv:1105.0675, `Heff`, line 981; at first order there is in addition `𝒟(V)`. -/
theorem effectiveCoeff_ofInverse (V : A) (n : ℕ) : (ofInverse hL).effectiveCoeff V (n + 1) =
    (Pi.single 0 (ManyBody.diag p₀ V) : ℕ → A) n +
      transformedCoeff L (ManyBody.diag p₀ V) (offDiag p₀ V) n := by
  obtain ⟨r, hr, h⟩ := ofInverse_eq hL hp hδ hp₀ V
  have hL' : IsDerivationInverse p₀ δ ‖L‖ L := { hL with norm_le := L.le_opNorm }
  set P := ofInverse hL
  set D := ManyBody.diag p₀ V with hD
  set W := offDiag p₀ V with hW
  set v := max ‖D‖ ‖W‖ with hv
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨h1, h2, -, -⟩ := h r hrn.le
  rw [hrn] at h1 h2
  have hB : P.HasBounds (1 + ‖P.diag‖) ‖P.prim‖ := P.hasBounds_opNorm
  have hs : ∀ ρ : ℝ, 0 ≤ ρ → ∀ M, ∑ n ∈ range M, ‖(Pi.single 1 V : ℕ → A) n‖ * ρ ^ n ≤ ‖V‖ * ρ :=
    fun ρ hρ M ↦ sum_norm_single_one_le V hρ M
  have hV0 : (Pi.single 1 V : ℕ → A) 0 = 0 := Pi.single_eq_of_ne zero_ne_one _
  set x : ℕ → A := fun n ↦ (Pi.single 0 D : ℕ → A) n + transformedCoeff L D W n with hx
  have hx0 : ∀ M, ∑ n ∈ range M, ‖x n‖ * r ^ n ≤ ‖D‖ + 5 / 8 * v := fun M ↦ by
    refine le_trans ?_ (add_le_add (sum_norm_single_le hr.le D M)
      (sum_norm_transformedCoeff_le (norm_nonneg L) L.le_opNorm (le_max_left _ _)
        (le_max_right _ _) hr.le h2 M))
    rw [← sum_add_distrib]
    refine sum_le_sum fun n _ ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hC : 0 ≤ ‖D‖ + 5 / 8 * v := by simpa using hx0 0
  set y : ℕ → A := fun n ↦ n.casesOn 0 x with hy
  refine congrFun (eq_of_tsum_smul_eq (x := P.effectiveCoeff V) (y := y)
    (C := ‖P.diag‖ * (2 * (‖V‖ * r))) (C' := r * (‖D‖ + 5 / 8 * v)) (fun M ↦ ?_) hr
    (fun M ↦ ?_) fun ε hε ↦ ?_) (n + 1)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sum_norm_coeff_le hV0 hB hr.le (hs r hr.le)
      (by linarith) M) (norm_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun n _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.diag.le_opNorm _) (by positivity)
  · cases M with
    | zero =>
      rw [range_zero, sum_empty]
      positivity
    | succ M =>
      rw [sum_range_succ', show y 0 = 0 from rfl, norm_zero, zero_mul, add_zero]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hx0 M) hr.le)
      rw [mul_sum]
      exact sum_congr rfl fun n _ ↦ by rw [pow_succ]; ring
  · obtain ⟨h3, h4, -, h5⟩ := h ε hε
    have h6 := (P.hasSum_effective hV0 hB (hs _ (norm_nonneg ε)) (by linarith) le_rfl).tsum_eq
    refine h6.trans (h5.trans (HasSum.tsum_eq ?_).symm)
    have h7 := hasSum_transformedCoeff (norm_nonneg L) hL' (le_max_left _ _) (le_max_right _ _) h4
    have h8 : HasSum (fun n ↦ ε ^ n • (Pi.single 0 D : ℕ → A) n) D := by
      have h9 := hasSum_single (f := fun n ↦ ε ^ n • (Pi.single 0 D : ℕ → A) n) 0
        fun n hn ↦ by rw [Pi.single_eq_of_ne hn, smul_zero]
      rwa [pow_zero, one_smul, Pi.single_eq_same] at h9
    have h10 := (h8.add h7).const_smul ε
    rw [smul_add] at h10
    have h11 : HasSum (fun n ↦ ε ^ (n + 1) • y (n + 1)) (ε • D + ε •
        evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) :=
      h10.congr_fun fun n ↦ by rw [← smul_add, smul_smul, pow_succ']
    have h12 := (hasSum_nat_add_iff (f := fun n ↦ ε ^ n • y n) 1).mp h11
    have h13 : ε ^ 0 • y 0 = 0 := smul_zero _
    rwa [sum_range_one, h13, add_zero] at h12

end Two

/-! ### A finite family of blocks -/

section Family

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {ι : Type*} [Fintype ι] {p : ι → A}
  {δ : A →ₗ.[ℂ] A} {κ : ι → ℝ} {L : ι → A →L[ℂ] A}

/-- **The splitting for a finite family of blocks**: `𝒟(X) = Σ_i p_i X p_i` and
`L = (1 / 2) Σ_i L_i`, for inverses `L_i` of `δ` between `p_i` and `1 - p_i`. -/
noncomputable def ofFamily (h1 : ∑ i, p i = 1)
    (hL : ∀ i, IsDerivationInverse (p i) δ (κ i) (L i)) : BlockSplitting δ where
  diag := pinching p
  prim := (2⁻¹ : ℂ) • ∑ i, L i
  mem_graph X := by
    have h2 := δ.graph.smul_mem (2⁻¹ : ℂ) (δ.graph.sum_mem fun i (_ : i ∈ univ) ↦
      (hL i).mem_graph X)
    have h3 : (2⁻¹ : ℂ) • ∑ i, (L i X, offDiag (p i) X) =
        (((2⁻¹ : ℂ) • ∑ i, L i) X, X - pinching p X) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      rw [Prod.smul_snd, Prod.snd_sum, sum_offDiag h1, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rwa [h3] at h2

variable (h1 : ∑ i, p i = 1) (hp : CompleteOrthogonalIdempotents p)
  (hL : ∀ i, IsDerivationInverse (p i) δ (κ i) (L i))

theorem ofFamily_diag (X : A) : (ofFamily h1 hL).diag X = ∑ i, p i * X * p i :=
  pinching_apply p X

theorem ofFamily_prim (X : A) : (ofFamily h1 hL).prim X = (2⁻¹ : ℂ) • ∑ i, L i X := by
  simp [ofFamily]

theorem isReduced_ofFamily (hδ : IsClosedDerivation δ) (hp₀ : ∀ i, (p i, 0) ∈ δ.graph) :
    (ofFamily hp.complete hL).IsReduced where
  diag_prim X := by
    rw [ofFamily_prim, map_smul, map_sum]
    exact (congrArg _ (sum_eq_zero fun i _ ↦
      pinching_eq_zero hp ((hL i).isOffDiag X))).trans (smul_zero _)
  prim_apply {X Y} h := by
    rw [ofFamily_prim, sum_congr rfl fun i _ ↦ (hL i).apply_of_mem_graph (hp.idem i) hδ (hp₀ i) h,
      sum_offDiag hp.complete, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rfl

/-- The constants for a finite family of orthogonal projections in a C*-algebra: `q = 2` and
`ℓ = (1 / 2) Σ_i κ_i`. -/
theorem hasBounds_ofFamily {A : Type*} [CStarAlgebra A] {p : ι → A} {δ : A →ₗ.[ℂ] A}
    {L : ι → A →L[ℂ] A} (hp : CompleteOrthogonalIdempotents p) (hs : ∀ i, IsSelfAdjoint (p i))
    (hL : ∀ i, IsDerivationInverse (p i) δ (κ i) (L i)) (hκ : ∀ i, 0 ≤ κ i) :
    (ofFamily hp.complete hL).HasBounds 2 ((∑ i, κ i) / 2) := by
  refine hasBounds_two (div_nonneg (sum_nonneg fun i _ ↦ hκ i) zero_le_two)
    (norm_pinching_le hp hs) fun X ↦ ?_
  rw [ofFamily_prim, norm_smul, norm_inv, Complex.norm_ofNat]
  have h := (norm_sum_le univ fun i ↦ L i X).trans (sum_le_sum fun i _ ↦ (hL i).norm_le X)
  rw [← sum_mul] at h
  linarith

end Family

/-! ### Self-adjoint perturbations -/

section Star

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] {p : ι → A} {δ : A →ₗ.[ℂ] A}
  {κ : ι → ℝ} {L : ι → A →L[ℂ] A} (h1 : ∑ i, p i = 1)
  (hs : ∀ i, IsSelfAdjoint (p i)) (hL : ∀ i, IsDerivationInverse (p i) δ (κ i) (L i))
include hs

theorem ofFamily_diag_star (X : A) : (ofFamily h1 hL).diag (star X) =
    star ((ofFamily h1 hL).diag X) := (star_pinching hs X).symm

/-- `L` anticommutes with the star, so that the generator is skew-adjoint. -/
theorem ofFamily_prim_star (hδ : IsSkewSymmetric δ) (X : A) :
    (ofFamily h1 hL).prim (star X) = -star ((ofFamily h1 hL).prim X) := by
  rw [ofFamily_prim, ofFamily_prim, star_smul, star_sum, star_inv₀, star_ofNat, ← smul_neg,
    ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun i _ ↦ (hL i).apply_star (hs i) hδ X)

end Star

end BlockSplitting

end ManyBody
