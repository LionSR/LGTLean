/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquettePotential
import LGTLean.Net.SiteProducts

/-!
# A plaquette of a compact gauge group is a sum of few products

The trace of the product of the link variables along a path of `ℓ` different links is the sum over
the colours at the `ℓ` vertices of `N^ℓ` products of one matrix entry for each link, and the entries
of a link variable are contractions of `L²(G)`. So the magnetic energy `β tr W + β̄ tr W†` of a path
of `ℓ` links is a sum of at most `2 N^ℓ` products over the links, each of norm at most `|β|`
(`LGT.YangMills.IsLinkBasis.hasSiteProducts_magneticOperator`); for a plaquette this is `2 N⁴`.

**The number of the states of a link does not enter.** For every cutoff of the link spaces, with a
finite set of states for each link, the matrix of the magnetic energy is, across every cut of the
links, a sum of at most `2 N^ℓ` products `c ⊗ d` with `‖c‖ ‖d‖ ≤ |β|`
(`LGT.YangMills.IsLinkBasis.hasProductDecomposition_magneticOperator`). This is what the sub-volume
law of `LGTLean/Net/ProductTerms/` asks for. For an abelian group in the flux basis the terms are
products of partial permutations, see `LGTLean/Net/ProductTerms/ShiftTerms.lean`.
-/

open ManyBody MeasureTheory
open scoped Matrix lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-- An entry of a matrix of operators with orthonormal columns, at one site, is one product of
contractions. -/
theorem hasSiteProducts_siteOperator {I M 𝔼 κ : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup M] [Module ℂ M] [Fintype 𝔼] {b : Module.Basis κ ℂ M}
    {A : Matrix I I (Module.End ℂ M)} (hA : IsIsometricMatrix b A) (t : 𝔼) (i j : I) :
    HasSiteProducts {t} (siteOperator hA t i j) 1 1 := by
  classical
  let q : κ ↪ (Unit → κ) := ⟨fun k _ ↦ k, fun _ _ h ↦ congrFun h ()⟩
  let V : ℓ²(κ, ℂ) →L[ℂ] ConfigL2 Unit κ := (embedL2 q).toContinuousLinearMap
  let K : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
    ContinuousLinearMap.adjoint V ∘L siteOperator hA () i j ∘L V
  have hK (k l : κ) : K (ketL2 l) k = b.repr (A i j (b l)) k := by
    have h1 : K (ketL2 l) k = siteOperator hA () i j (V (ketL2 l)) (q k) :=
      inner_embedL2_ketL2 q k _
    have h2 : V (ketL2 l) = ketL2 (q l) := embedL2_ketL2 q l
    rw [h1, h2]
    exact siteOperator_apply hA () i j fun s hs ↦ (hs rfl).elim
  have hKn : ‖K‖ ≤ 1 := by
    have hV : ‖V‖ ≤ 1 := (embedL2 q).norm_toContinuousLinearMap_le
    have hV' : ‖ContinuousLinearMap.adjoint V‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hV' ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_siteOperator_le hA () i j) hV (norm_nonneg _) zero_le_one))
      (norm_nonneg _) zero_le_one).trans (by norm_num)
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ e ↦ if e = t then K else 1, by simp, by simp,
    fun _ e ↦ ?_, fun _ e he ↦ ite_eq_right fun h ↦ he (Finset.mem_singleton.2 h), fun x y ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [hKn, ContinuousLinearMap.norm_id_le]
  · rw [Fintype.sum_unique, one_mul]
    by_cases h : ∀ s ≠ t, x s = y s
    · rw [siteOperator_apply hA t i j h, Finset.prod_eq_single_of_mem t (Finset.mem_univ t)
        fun e _ he ↦ ?_]
      · dsimp only
        rw [ite_eq_left rfl, hK]
      · dsimp only
        rw [ite_eq_right he, one_apply_eq_self, ketL2_apply, ite_eq_left (h e he)]
    · push Not at h
      obtain ⟨s, hs, hne⟩ := h
      rw [siteOperator_apply_of_ne hA t i j ⟨s, hs, hne⟩]
      refine (Finset.prod_eq_zero (Finset.mem_univ s) ?_).symm
      dsimp only
      rw [ite_eq_right hs, one_apply_eq_self, ketL2_apply, ite_eq_right hne]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼]

/-- **An entry of the product of the link variables** along a path of `ℓ + 1` different links is a
sum of at most `N^ℓ` products of contractions. -/
theorem IsLinkBasis.hasSiteProducts_lineOperator (t : 𝔼 × Bool) (l : List (𝔼 × Bool))
    (hl : ((t :: l).map Prod.fst).Nodup) (i j : n) :
    HasSiteProducts ((t :: l).map Prod.fst).toFinset (hb.lineOperator (t :: l) i j) 1
      (Fintype.card n ^ l.length) := by
  induction l generalizing t i with
  | nil =>
    have h1 : hb.lineOperator [t] i j = siteOperator (hb.isIsometricMatrix t.2) t.1 i j := by
      rw [lineOperator, List.map_singleton, List.prod_singleton]
      rfl
    rw [h1]
    simpa using hasSiteProducts_siteOperator (hb.isIsometricMatrix t.2) t.1 i j
  | cons t' l ih =>
    have h1 : hb.lineOperator (t :: t' :: l) i j =
        ∑ m, siteOperator (hb.isIsometricMatrix t.2) t.1 i m * hb.lineOperator (t' :: l) m j := by
      rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply]
      rfl
    rw [List.map_cons, List.nodup_cons] at hl
    have hdisj : Disjoint {t.1} ((t' :: l).map Prod.fst).toFinset :=
      Finset.disjoint_singleton_left.2 fun h ↦ hl.1 (List.mem_toFinset.1 h)
    rw [h1, List.length_cons, pow_succ', ← Finset.card_univ]
    refine HasSiteProducts.sum _ fun m _ ↦ ?_
    have h2 := (hasSiteProducts_siteOperator (hb.isIsometricMatrix t.2) t.1 i m).mul
      (ih t' hl.2 m) hdisj (siteOperator_mem _ _ _ _)
      (hb.lineOperator_mem (fun s hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) m j)
    refine h2.mono ?_ (by norm_num) (by simp)
    rw [List.map_cons (l := t' :: l), List.toFinset_cons]
    rfl

/-- **A Wilson loop along `ℓ` different links is a sum of at most `N^ℓ` products of
contractions.** -/
theorem IsLinkBasis.hasSiteProducts_loopOperator {l : List (𝔼 × Bool)} (hne : l ≠ [])
    (hl : (l.map Prod.fst).Nodup) :
    HasSiteProducts (l.map Prod.fst).toFinset (hb.loopOperator l) 1
      (Fintype.card n ^ l.length) := by
  obtain ⟨t, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.length_cons, pow_succ', ← Finset.card_univ]
  exact HasSiteProducts.sum _ fun i _ ↦ hb.hasSiteProducts_lineOperator t l hl i i

/-- **The magnetic energy of a path of `ℓ` different links is a sum of at most `2 N^ℓ` products**
over the links, each of norm at most `|β|`. -/
theorem IsLinkBasis.hasSiteProducts_magneticOperator (β : ℂ) {l : List (𝔼 × Bool)} (hne : l ≠ [])
    (hl : (l.map Prod.fst).Nodup) :
    HasSiteProducts (l.map Prod.fst).toFinset (hb.magneticOperator β l) ‖β‖
      (2 * Fintype.card n ^ l.length) := by
  have h0 : (reverseSteps l).map Prod.fst = (l.map Prod.fst).reverse := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    rfl
  have hlen : (reverseSteps l).length = l.length := by simp [reverseSteps]
  have h1 := (hb.hasSiteProducts_loopOperator hne hl).smul β
  have h2 := (hb.hasSiteProducts_loopOperator (l := reverseSteps l)
    (fun h ↦ hne (List.length_eq_zero_iff.1 (by rw [← hlen, h, List.length_nil])))
    (by rw [h0]; exact List.nodup_reverse.2 hl)).smul (star β)
  rw [h0, List.toFinset_reverse, hlen, norm_star] at h2
  rw [mul_one] at h1 h2
  rw [two_mul]
  exact h1.add h2

/-- **The cutoffs of the magnetic energy across a cut of the links.** For every choice of a finite
set of states for each link and every cut of the links, the matrix of the magnetic energy of a path
of `ℓ` different links is a sum of at most `2 N^ℓ` products `c ⊗ d` with `‖c‖ ‖d‖ ≤ |β|`. -/
theorem IsLinkBasis.hasProductDecomposition_magneticOperator [DecidableEq κ] (β : ℂ)
    {l : List (𝔼 × Bool)} (hne : l ≠ []) (hl : (l.map Prod.fst).Nodup) (s : 𝔼 → Finset κ)
    (B : Finset 𝔼) :
    Matrix.HasProductDecomposition
      (cutOperator B (compressMatrix (boxConfig s) (hb.magneticOperator β l))) ‖β‖
      (2 * Fintype.card n ^ l.length) :=
  (hb.hasSiteProducts_magneticOperator β hne hl).hasProductDecomposition s B

end YangMills

end LGT

end
