/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AreaLawInterface
import LGTLean.States.ScanStatement
import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.SourceFinalInformation

/-!
# From the comparisons of the scan to the entropy and the mutual information of a state

The conclusion of the scan (`LGT.AreaLawInterface.ScanConclusion`) contains the entropy after the
projection to some eigenvectors, the number of these eigenvectors and means over a tree of
partitions. Here these are replaced by entropies of regions, for sites of different dimensions:

* the comparison (b) bounds the entropy of the target
  (`LGT.AreaLawInterface.regionEntropy_le_of_rough`);
* the comparison (c) bounds the mutual information of the target and of the complement of the
  collar (`LGT.AreaLawInterface.two_mutualInformation_le_of_sharp`).

These steps are arguments about a state. In TNLean they are proved for `q` states at every site. The
geometry of the partitions is that of TNLean. The logarithm of the dimension is replaced by a bound
of the entropies of the sites in the collar.

## Main results

* `LGT.AreaLawInterface.abs_selectedEntropy_sub_le` — the entropy after the projection.
* `LGT.AreaLawInterface.two_mutualInformation_le_treeMean` — the mutual information and the tree.
* `LGT.AreaLawInterface.preGap_bounds`, `LGT.AreaLawInterface.maxGap_le`,
  `LGT.AreaLawInterface.treeMean_preGap_bounds` — bounds of the entropies of the partitions.
* `LGT.AreaLawInterface.regionEntropy_le_of_rough` — **the entropy of the target**.
* `LGT.AreaLawInterface.two_mutualInformation_le_of_sharp` — **the mutual information**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open Matrix ManyBody TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped ComplexOrder MatrixOrder

noncomputable section

namespace LGT

namespace AreaLawInterface

/-! ### The selected eigenvectors -/

section Selected

variable {V : Type} [Fintype V] [DecidableEq V] {β : V → Type} [∀ v, Fintype (β v)]
  [∀ v, DecidableEq (β v)]

/-- **The entropy after the projection.** If the selected eigenvalues of the state on `X` are within
a factor `e^{±w}` of `e^{-S(X)}` and have the weight `z > 0`, then the logarithm of their number and
the entropy after the projection differ from `S(X)` by at most `w - log z`. -/
theorem abs_selectedEntropy_sub_le {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1) (X : Finset V)
    (E : Finset (RegionConfig β X)) (w : ℝ)
    (hz : 0 < (regionState_isHermitian X Ψ).spectralRestrictionMass E)
    (hE : ∀ i ∈ E, Real.exp (-regionEntropy Ψ X - w) ≤ (regionState_isHermitian X Ψ).eigenvalues i ∧
      (regionState_isHermitian X Ψ).eigenvalues i ≤ Real.exp (-regionEntropy Ψ X + w)) :
    |Real.log E.card - regionEntropy Ψ X| ≤
        w - Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E) ∧
      |selectedEntropy Ψ X E - regionEntropy Ψ X| ≤
        w - Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E) := by
  have hbounds := (regionState_posSemidef X Ψ).typicalSpectralRestriction_entropy_bounds E w hz hE
  set ΨX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ψ
  set z := (regionState_isHermitian X Ψ).spectralRestrictionMass E with hzdef
  have hρ : regionState Ψ X = partialTraceRight (vecMulVec ΨX (star ΨX)) :=
    regionState_eq_partialTraceRight_cutVector X Ψ
  have hselected := entropy_compressedTypicalPureState_equivFin_swap ΨX E
    (by simpa only [← hρ] using hz)
  have hz1 : z ≤ 1 := (regionState_posSemidef X Ψ).spectralRestrictionMass_le_one
    (by simpa only using (trace_regionState_eq_one hΨ (D := X))) E
  rw [(regionState_isHermitian X Ψ).rank_normalizedSpectralRestriction E hz.ne'
    (fun i hi => (Real.exp_pos _).trans_le (hE i hi).1)] at hbounds
  rw [abs_of_nonpos (Real.log_nonpos hz.le hz1)] at hbounds
  simp only at hselected
  have hσ := congrArg (fun A : {A : Matrix (RegionConfig β X) (RegionConfig β X) ℂ //
      A.IsHermitian} => A.property.normalizedSpectralRestriction E)
    (Subtype.ext (a1 := ⟨regionState Ψ X, regionState_isHermitian X Ψ⟩)
      (a2 := ⟨partialTraceRight (vecMulVec ΨX (star ΨX)),
        (posSemidef_vecMulVec_self_star ΨX).partialTraceRight.isHermitian⟩) hρ)
  have hEntropy := hselected.trans (vonNeumannEntropy_congr hσ
    ((regionState_posSemidef X Ψ).normalizedSpectralRestriction_posSemidef E hz).isHermitian
    (PosSemidef.normalizedSpectralRestriction_posSemidef
      (posSemidef_vecMulVec_self_star ΨX).partialTraceRight E
      (by simpa only [← hρ] using hz)).isHermitian).symm
  simpa only [selectedEntropy, regionEntropy, sub_eq_add_neg, ← hEntropy] using! hbounds

/-- **The entropy of the target from the comparison (b)** of the scan. The comparison is assumed for
one `τ` with `6 (τ + δ / τ) ≤ 1`. -/
theorem regionEntropy_le_of_rough {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1) {X : Finset V}
    {E : Finset (RegionConfig β X)} {w : ℝ}
    (hz : 0 < (regionState_isHermitian X Ψ).spectralRestrictionMass E)
    (hE : ∀ i ∈ E, Real.exp (-regionEntropy Ψ X - w) ≤ (regionState_isHermitian X Ψ).eigenvalues i ∧
      (regionState_isHermitian X Ψ).eigenvalues i ≤ Real.exp (-regionEntropy Ψ X + w))
    (hw : 0 ≤ w) {τ δ a budget η : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hsmall : 6 * (τ + δ / τ) ≤ 1)
    (h : 4 * selectedEntropy Ψ X E - 6 * (τ * Real.log E.card + Real.binEntropy τ / a) -
        6 * (δ / τ) * selectedEntropy Ψ X E ≤
      2 * Real.log E.card - Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E) +
        4 * budget + η) :
    regionEntropy Ψ X ≤
      7 * (w - Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E)) -
        Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E) + 4 * budget +
          6 * (Real.binEntropy τ / a) + η := by
  obtain ⟨h1, h2⟩ := abs_selectedEntropy_sub_le hΨ X E w hz hE
  have hz1 := (regionState_posSemidef X Ψ).spectralRestrictionMass_le_one
    (by simpa only using (trace_regionState_eq_one hΨ (D := X))) E
  have hlog := Real.log_nonpos hz.le hz1
  set logz := Real.log ((regionState_isHermitian X Ψ).spectralRestrictionMass E)
  set S := regionEntropy Ψ X
  have hS : 0 ≤ S := regionEntropy_nonneg hΨ X
  obtain ⟨-, h1⟩ := abs_le.1 h1
  obtain ⟨h2, h3⟩ := abs_le.1 h2
  have hρ : 0 ≤ δ / τ := div_nonneg hδ hτ.le
  have h4 : τ * Real.log E.card ≤ τ * (S + (w - logz)) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ.le
  have h5 : δ / τ * selectedEntropy Ψ X E ≤ δ / τ * (S + (w - logz)) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ
  have h6 : 6 * (τ + δ / τ) * (S + (w - logz)) ≤ 1 * (S + (w - logz)) :=
    mul_le_mul_of_nonneg_right hsmall (by linarith)
  nlinarith

end Selected

/-! ### The partitions -/

section Partitions

variable {Λ T : Finset (ℤ × ℤ)} {β : ↥Λ → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  {κ : Type} [Fintype κ] [LinearOrder κ]

open Classical in
/-- **The mutual information and the tree**: twice the mutual information of the target and of the
complement of the collar is at most `2 S(target)` plus the mean of `preGap - postGap`, for every
tree on the terminal partitions. -/
theorem two_mutualInformation_le_treeMean (hT : T.Nonempty) (S : CollarScan ↥Λ κ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) (hK : 0 < S.K) (H L : ℕ)
    (hL : 8 * S.K * S.m ≤ L) (Ψ : EuclideanSpace ℂ (∀ v, β v))
    (tree : MeanTree (terminalFamily S.K S.m S.M H)) :
    2 * regionMutualInformation Ψ (S.A.filter fun x ↦ x.val ∈ T) (S.truncationSet L)ᶜ ≤
      2 * regionEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) + treeMean S H tree (preGap Ψ S H) -
        treeMean S H tree (postGap Ψ S H) := by
  set X := S.A.filter fun x ↦ x.val ∈ T
  have hgeom := terminalPartition_collar_geometry hT S hdepth H L hL
  let U := fun j g ↦ positiveNear S.depth (terminalPartition S H j g)
  let Y := fun j g ↦ middle (terminalPartition S H j g)
  let W := fun j g ↦ receiving (terminalPartition S H j g) true
  have hpre (j) (g) : collarPreQuantity β Ψ X (U j g) (Y j g) (W j g) = preGap Ψ S H j g := by
    obtain ⟨h1, -, h3, -⟩ := hgeom j g
    change regionEntropy Ψ (X ∪ U j g) + regionEntropy Ψ (W j g) - regionEntropy Ψ (Y j g) = _
    simp only [preGap, U, Y, W]
    rw [← h3, h1]
  have hpost (j) (g) : collarPostQuantity β Ψ (U j g) (Y j g) = postGap Ψ S H j g := by
    obtain ⟨-, h2, -⟩ := hgeom j g
    unfold collarPostQuantity
    simp only [postGap, U, Y]
    rw [h2]
  have hband (g : Fin S.K) : 2 * regionMutualInformation Ψ X (S.truncationSet L)ᶜ ≤
      2 * regionEntropy Ψ X + ∑ j, tree.weight j * (preGap Ψ S H j g - postGap Ψ S H j g) := by
    have h := two_regionMutualInformation_le_collarLeaf_average β Ψ Finset.univ tree.weight
      (fun j _ ↦ tree.weight_nonneg j) (by simpa using tree.sum_weight) X (S.truncationSet L)ᶜ
      (fun j ↦ U j g) (fun j ↦ Y j g) (fun j ↦ W j g)
      (fun j _ ↦ (hgeom j g).2.2.2.1) (fun j _ ↦ (hgeom j g).2.2.2.2.1)
      (fun j _ ↦ (hgeom j g).2.2.2.2.2.1) (fun j _ ↦ (hgeom j g).2.2.2.2.2.2.1)
      (fun j _ ↦ (hgeom j g).2.2.2.2.2.2.2.1) (fun j _ ↦ (hgeom j g).2.2.2.2.2.2.2.2.1)
      (fun j _ ↦ (hgeom j g).2.2.2.2.2.2.2.2.2.1) (fun j _ ↦ (hgeom j g).2.2.2.2.2.2.2.2.2.2)
    simpa only [hpre, hpost] using h
  -- the mean over the bands
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.2 hK
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset (Fin S.K))) ↦ hband g
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  have h1 : 2 * regionEntropy Ψ X + treeMean S H tree (preGap Ψ S H) -
      treeMean S H tree (postGap Ψ S H) = ((S.K : ℝ) * (2 * regionEntropy Ψ X) +
        ((∑ g, ∑ j, tree.weight j * preGap Ψ S H j g) -
          ∑ g, ∑ j, tree.weight j * postGap Ψ S H j g)) / S.K := by
    rw [treeMean, treeMean]
    field_simp
    ring
  rw [h1, le_div_iff₀ hKr, mul_comm]
  exact hsum

omit [Fintype κ] [LinearOrder κ] in
private theorem abs_entropy_sub_le {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1)
    {R R' : Finset ↥Λ} (hR : R ⊆ R') {b : ℕ} (hcard : (R' \ R).card ≤ b) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ x ∈ R', regionEntropy Ψ {x} ≤ lam) :
    regionEntropy Ψ R' ≤ regionEntropy Ψ R + b * lam ∧
      regionEntropy Ψ R ≤ regionEntropy Ψ R' + b * lam := by
  classical
  have hd : regionEntropy Ψ (R' \ R) ≤ b * lam := by
    have h : ∀ B ⊆ R', regionEntropy Ψ B ≤ B.card * lam := fun B ↦ by
      induction B using Finset.induction_on with
      | empty => intro _; rw [regionEntropy_empty _ _ hΨ]; simp
      | insert x B hx ih =>
        intro hB
        rw [Finset.insert_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 hx),
          Finset.card_singleton]
        refine (regionEntropy_union_le _ Ψ hΨ _ _ (Finset.disjoint_singleton_left.2 hx)).trans ?_
        have h1 := ih ((Finset.subset_insert x B).trans hB)
        have h2 := hlam x (hB (Finset.mem_insert_self x B))
        push_cast
        linarith
    refine (h _ Finset.sdiff_subset).trans (mul_le_mul_of_nonneg_right ?_ hlam0)
    exact_mod_cast hcard
  have hu : R ∪ (R' \ R) = R' := Finset.union_sdiff_of_subset hR
  have h1 := regionEntropy_union_le _ Ψ hΨ R (R' \ R) Finset.disjoint_sdiff
  have h2 := regionEntropy_le_union_add β hΨ (Finset.disjoint_sdiff (s := R) (t := R'))
  rw [hu] at h1 h2
  exact ⟨by linarith, by linarith⟩

open Classical in
/-- **Bounds of the entropies of a partition**: `0 ≤ preGap ≤ 2 S(target) + 2 b_sh + 6 n D λ`, with
`b_sh` a bound for the shells in the collar and `λ` a bound for the sites in the collar. -/
theorem preGap_bounds (hT : T.Nonempty) (S : CollarScan ↥Λ κ)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) (hn : 0 < S.n) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1) {b_sh lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ x ∈ S.truncationSet L, regionEntropy Ψ {x} ≤ lam)
    (hsh : ∀ i : Fin (L + 1), regionEntropy Ψ (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ b_sh)
    (j : terminalFamily S.K S.m S.M (S.n * S.m)) (g : Fin S.K) :
    0 ≤ preGap Ψ S _ j g ∧ preGap Ψ S _ j g ≤
      2 * regionEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) + 2 * b_sh + 6 * S.n * S.D * lam := by
  set X := S.A.filter fun x ↦ x.val ∈ T
  set σ := terminalPartition S (S.n * S.m) j g with hσ
  set U := positiveNear S.depth σ
  set Y := middle σ
  set W := receiving σ true
  obtain ⟨hnear, hUYeq, hfar, hXU, hXY, hXV, -, hUV, -, -, -⟩ :=
    terminalPartition_collar_geometry hT S hdepth (S.n * S.m) L hL j g
  -- the prefixes
  have hgeo : S.PrefixGeometry hT L := ⟨hgraph, hdepth, hn, hr, hDpos, hD, hL, hrows⟩
  have hpref : ∃ iN iF : Fin (L + 1),
      positiveDepthPrefix S.A S.depth (iN.val : ℤ) ⊆ positiveNear S.depth σ ∧
      positiveNearMiddle S.depth σ ⊆ positiveDepthPrefix S.A S.depth (iF.val : ℤ) ∧
      (symmDiff (positiveNear S.depth σ) (positiveDepthPrefix S.A S.depth (iN.val : ℤ))).card ≤
        3 * S.n * S.D ∧
      (symmDiff (positiveNearMiddle S.depth σ)
        (positiveDepthPrefix S.A S.depth (iF.val : ℤ))).card ≤ 3 * S.n * S.D := by
    dsimp only [σ, terminalPartition]
    cases j with
    | inl j =>
      obtain ⟨h1, h2, _, _, h3, h4⟩ :=
        (S.isBandStatus_state j.2 g).prefix_approximation hgeo (Nat.le_of_lt_succ j.1.isLt)
      obtain ⟨⟨iN, hiN⟩, ⟨iF, hiF⟩⟩ :=
        S.front_positiveDepthPrefix_mem_fixed_family hn hL g (j.2.1 g) j.1.val
          (Nat.le_of_lt_succ j.1.isLt)
      exact ⟨iN, iF, by simpa only [hiN] using h1, by simpa only [hiF] using h2,
        by simpa only [hiN] using h3, by simpa only [hiF] using h4⟩
    | inr j =>
      obtain ⟨h1, h2, _, _, h3, h4⟩ :=
        (S.isBandStatus_oldChargeState j.2 g).prefix_approximation hgeo
          (Nat.succ_le_of_lt j.1.isLt)
      obtain ⟨⟨iN, hiN⟩, ⟨iF, hiF⟩⟩ :=
        S.front_positiveDepthPrefix_mem_fixed_family hn hL g (j.2.1 g) (j.1.val + 1)
          (Nat.succ_le_of_lt j.1.isLt)
      exact ⟨iN, iF, by simpa only [hiN] using h1, by simpa only [hiF] using h2,
        by simpa only [hiN] using h3, by simpa only [hiF] using h4⟩
  obtain ⟨iN, iF, hN, hF, hNc, hFc⟩ := hpref
  have hiF : (iF.val : ℤ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ iF.isLt
  have hFsub : positiveDepthPrefix S.A S.depth (iF.val : ℤ) ⊆ S.truncationSet L := by
    intro x hx
    obtain ⟨hxA, _, hxj⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA, hxj.trans hiF⟩
  have hNF : positiveNear S.depth σ ⊆ positiveNearMiddle S.depth σ :=
    Finset.filter_subset_filter _ Finset.subset_union_left
  have h1 := (abs_entropy_sub_le hΨ hN ((Finset.card_le_card fun x hx ↦
    Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))).trans hNc) hlam0
    fun x hx ↦ hlam x (hFsub (hF (hNF hx)))).1
  have h2 := (abs_entropy_sub_le hΨ hF ((Finset.card_le_card fun x hx ↦
    Finset.mem_symmDiff.2 (Or.inr (Finset.mem_sdiff.1 hx))).trans hFc) hlam0
    fun x hx ↦ hlam x (hFsub hx)).2
  push_cast at h1 h2
  have hU : regionEntropy Ψ U ≤ b_sh + 3 * S.n * S.D * lam := by linarith [hsh iN]
  have hUY : regionEntropy Ψ (U ∪ Y) ≤ b_sh + 3 * S.n * S.D * lam := by
    rw [hUYeq]
    linarith [hsh iF]
  -- purity and subadditivity
  have hQV : Disjoint (receiving σ false) W := by
    rw [hnear]
    exact Finset.disjoint_union_left.2 ⟨hXV, hUV⟩
  have hQVeq : receiving σ false ∪ W = Yᶜ := by
    ext x
    cases hx : σ x with
    | none => simp [W, Y, receiving, middle, hx]
    | some side => cases side <;> simp [W, Y, receiving, middle, hx]
  have h3 := regionEntropy_union_le _ Ψ hΨ _ W hQV
  rw [hQVeq, regionEntropy_compl] at h3
  have hXUY : Disjoint X (U ∪ Y) := Finset.disjoint_union_right.2 ⟨hXU, hXY⟩
  have h4 := regionEntropy_union_le _ Ψ hΨ X U hXU
  have h5 := regionEntropy_union_le _ Ψ hΨ X (U ∪ Y) hXUY
  have h6 := regionEntropy_nonneg hΨ Y
  have hpre : preGap Ψ S _ j g = regionEntropy Ψ (receiving σ false) + regionEntropy Ψ W -
      regionEntropy Ψ Y := by
    simp only [preGap, ← hσ]
    rw [← hfar]
  have hW : regionEntropy Ψ W = regionEntropy Ψ (X ∪ (U ∪ Y)) := by
    rw [show W = (receiving σ false ∪ Y)ᶜ from hfar, regionEntropy_compl,
      show receiving σ false = X ∪ U from hnear, Finset.union_assoc]
  rw [hpre]
  refine ⟨by linarith, ?_⟩
  rw [hW, hnear]
  linarith

open Classical in
/-- The largest of the numbers `preGap`, from a bound of each. -/
theorem maxGap_le {Ψ : EuclideanSpace ℂ (∀ v, β v)} {S : CollarScan ↥Λ κ} {H : ℕ} {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ j g, preGap Ψ S H j g ≤ b) : maxGap Ψ S H ≤ b := by
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hb0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact hb j.1 j.2

open Classical in
/-- The mean of the numbers `preGap`, from bounds of each. -/
theorem treeMean_preGap_bounds {Ψ : EuclideanSpace ℂ (∀ v, β v)} {S : CollarScan ↥Λ κ}
    (hK : 0 < S.K) {H : ℕ} {b : ℝ} (hb : ∀ j g, 0 ≤ preGap Ψ S H j g ∧ preGap Ψ S H j g ≤ b)
    (tree : MeanTree (terminalFamily S.K S.m S.M H)) :
    0 ≤ treeMean S H tree (preGap Ψ S H) ∧ treeMean S H tree (preGap Ψ S H) ≤ b := by
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.2 hK
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (tree.weight_nonneg j) (hb j g).1) hKr.le
  · refine (div_le_iff₀ hKr).2 ?_
    calc _ ≤ ∑ _g : Fin S.K, b := Finset.sum_le_sum fun g _ ↦ by
          calc _ ≤ ∑ j, tree.weight j * b := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hb j g).2 (tree.weight_nonneg j)
            _ = b := by rw [← Finset.sum_mul, tree.sum_weight, one_mul]
      _ = b * S.K := by simp [mul_comm]

open Classical in
/-- **The mutual information from the comparison (c)** of the scan, for one `τ`: with
`c = w - log z`, `S` the entropy of the target and `b` a bound of the numbers `preGap`,
`2 I ≤ (4 S + 4 c - 2 log z) / W + (τ + δ / τ) (2 (S + c) + b) + fixed + 2 c + η`. -/
theorem two_mutualInformation_le_of_sharp (hT : T.Nonempty) (S : CollarScan ↥Λ κ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) (hK : 0 < S.K) (L : ℕ)
    (hL : 8 * S.K * S.m ≤ L) {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1)
    {E : Finset (RegionConfig β (S.A.filter fun x ↦ x.val ∈ T))} {w : ℝ} (hw : 0 ≤ w)
    (hz : 0 < (regionState_isHermitian (S.A.filter fun x ↦ x.val ∈ T)
      Ψ).spectralRestrictionMass E)
    (hE : ∀ i ∈ E, Real.exp (-regionEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) - w) ≤
        (regionState_isHermitian (S.A.filter fun x ↦ x.val ∈ T) Ψ).eigenvalues i ∧
      (regionState_isHermitian (S.A.filter fun x ↦ x.val ∈ T) Ψ).eigenvalues i ≤
        Real.exp (-regionEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) + w))
    {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ j g, 0 ≤ preGap Ψ S (S.n * S.m) j g ∧ preGap Ψ S (S.n * S.m) j g ≤ b)
    (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) {W τ δ fixed η : ℝ} (hW : 0 < W)
    (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (h : 2 * selectedEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) E +
        treeMean S _ tree (preGap Ψ S _) - treeMean S _ tree (postGap Ψ S _) ≤
      2 * (2 * Real.log E.card - Real.log ((regionState_isHermitian
          (S.A.filter fun x ↦ x.val ∈ T) Ψ).spectralRestrictionMass E)) / W +
        τ * treeMean S _ tree (preGap Ψ S _) + 2 * τ * Real.log E.card + fixed +
          δ / τ * max 0 (2 * selectedEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) E +
            maxGap Ψ S (S.n * S.m)) + η) :
    2 * regionMutualInformation Ψ (S.A.filter fun x ↦ x.val ∈ T) (S.truncationSet L)ᶜ ≤
      sharpInformationBound (regionEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T))
        (w - Real.log ((regionState_isHermitian (S.A.filter fun x ↦ x.val ∈ T)
          Ψ).spectralRestrictionMass E)) b
        (Real.log ((regionState_isHermitian (S.A.filter fun x ↦ x.val ∈ T)
          Ψ).spectralRestrictionMass E)) W τ δ fixed 0 + η := by
  obtain ⟨h1, h2⟩ := abs_selectedEntropy_sub_le hΨ _ E w hz hE
  have hz1 := (regionState_posSemidef (S.A.filter fun x ↦ x.val ∈ T)
    Ψ).spectralRestrictionMass_le_one (by
      simpa only using (trace_regionState_eq_one hΨ (D := S.A.filter fun x ↦ x.val ∈ T))) E
  have hlog := Real.log_nonpos hz.le hz1
  have hI := two_mutualInformation_le_treeMean hT S hdepth hK (S.n * S.m) L hL Ψ tree
  obtain ⟨-, h1⟩ := abs_le.1 h1
  obtain ⟨h2, h3⟩ := abs_le.1 h2
  exact two_information_le_sharpInformationBound hW hτ hδ (regionEntropy_nonneg hΨ _)
    (by linarith) hb0 (by linarith) (by linarith) (treeMean_preGap_bounds hK hb tree).2
    (maxGap_le hb0 fun j g ↦ (hb j g).2) h (by linarith)

end Partitions

end AreaLawInterface

end LGT
