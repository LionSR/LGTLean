/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalPolymers

/-!
# The sum over polymers and the size of their weights

For the systems with local projections of `LGTLean.Net.ThermalPolymers`:

* `ManyBody.IsGaussSystem.sum_cellWeight`: the trace `Tr (P e^{-βH} O)` is the sum of the weights of
  all sets of polymers.
* `ManyBody.IsGaussSystem.cellWeight_univ`: the cells without a polymer contribute the factors
  `z w`.
* `ManyBody.IsGaussSystem.norm_activity_le`: divided by these factors, the weight of a set of
  polymers is at most a product of numbers `v γ`, one for each polymer.

The module contains no gauge theory and belongs in QICLean; it is stated here while its interface
is unsettled.
-/

open Finset Matrix NormedSpace ClusterExpansion
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {X : V → Type*}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {K : Type*} [DecidableEq K]

/-- The product of the vacuum factors is one if the sites are in the vacuum and zero otherwise. -/
theorem prod_vacuumFactor (r : ∀ s, X s) (G : Finset V) (x : ∀ s, X s) :
    ∏ s, vacuumFactor r G s (x s) = if ∀ s ∈ G, x s = r s then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun s _ ↦ ?_
    rw [vacuumFactor]
    split_ifs with h1 h2
    exacts [rfl, absurd (h s h1) h2, rfl]
  · push Not at h
    obtain ⟨s, h1, h2⟩ := h
    refine prod_eq_zero (mem_univ s) ?_
    rw [vacuumFactor, ite_eq_left h1, ite_eq_right h2]

/-- **The trace on a region is a trace with the vacuum outside the region.** -/
theorem trace_mul_vacuumFactor (r : ∀ s, X s) (Y : Finset V)
    (M : Matrix (∀ s, X s) (∀ s, X s) ℂ) :
    (M * siteDiagonal (vacuumFactor r Yᶜ)).trace = regionTrace r Y M := by
  rw [Matrix.trace, regionTrace, regionConfigs, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, siteDiagonal, mul_diagonal, prod_vacuumFactor]
  simp only [mem_compl]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

/-- The part without terms is the identity. -/
theorem localPart_empty (u : ∀ s, X s → ℝ) (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (T : K → Finset V) (β : ℝ) : localPart u h T β ∅ = 1 := by
  simp [localPart, gibbsPart, termSites, siteEnergyMatrix]

omit [Fintype V] in
theorem norm_sourceOp_le [Fintype V] (r : ∀ s, X s) (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (I : Finset (Fin 2)) : ‖sourceOp A I‖ ≤ ∏ i ∈ I, ‖A i‖ := by
  have : Nonempty (∀ s, X s) := ⟨r⟩
  have h1 : ∏ i ∈ I, ‖A i‖ = (if 0 ∈ I then ‖A 0‖ else 1) * if 1 ∈ I then ‖A 1‖ else 1 := by
    have h2 := prod_ite_mem univ I fun i ↦ ‖A i‖
    rw [univ_inter] at h2
    rw [← h2, Fin.prod_univ_two]
  rw [h1, sourceOp]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · split_ifs
    exacts [le_rfl, norm_one.le]
  · split_ifs
    exacts [le_rfl, norm_one.le]
  · split_ifs
    exacts [norm_nonneg _, zero_le_one]

/-- **The bound of one polymer**: `(e^{β ‖h_k‖} - 1) 2^{|T k|} m₀^n` for a term with `n` cells,
`ε m₀^n` for an excited link with `n` ends, and `α i 2^{|R i|} m₀^n` for a source of norm at most
`α i`. -/
def polymerBound (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ) (T : K → Finset V) (β : ℝ)
    (ends : V → Finset W) (m₀ ε : ℝ) (R : Fin 2 → Finset V) (α : Fin 2 → ℝ)
    (γ : K ⊕ (V ⊕ Fin 2)) : ℝ :=
  Sum.elim (fun k ↦ (Real.exp (β * ‖h k‖) - 1) * 2 ^ #(T k))
    (Sum.elim (fun _ ↦ ε) fun i ↦ α i * 2 ^ #(R i)) γ * m₀ ^ #(polymerCells ends T R γ)

/-- The weights of the states of the sites for a set of polymers on its cells, with the vacuum on
all sites outside the region of the cells. -/
def cellFactor (r : ∀ s, X s) (u : ∀ s, X s → ℝ) (β : ℝ) (ends : V → Finset W)
    (Lk : Finset V) (T : K → Finset V) (R : Fin 2 → Finset V) (C : Finset (K ⊕ (V ⊕ Fin 2)))
    (s : V) (x : X s) : ℝ :=
  if s ∈ cellRegion ends Lk T R (C.biUnion (polymerCells ends T R)) C then
    polymerFactor r u β Lk T R C s x else if x = r s then 1 else 0

theorem cellFactor_nonneg {r : ∀ s, X s} {u : ∀ s, X s → ℝ} {β : ℝ} {ends : V → Finset W}
    {Lk : Finset V} {T : K → Finset V} {R : Fin 2 → Finset V} (C : Finset (K ⊕ (V ⊕ Fin 2))) (s : V)
    (x : X s) : 0 ≤ cellFactor r u β ends Lk T R C s x := by
  rw [cellFactor, polymerFactor]
  split_ifs
  all_goals first | exact zero_le_one | exact le_rfl | exact (Real.exp_pos _).le

namespace IsGaussSystem

variable {𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)} {r : ∀ s, X s} {u : ∀ s, X s → ℝ}
  {h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ} {T : K → Finset V} {β : ℝ} {ends : V → Finset W}
  {Lk : Finset V} {gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ} {z : W → ℂ} {m₀ ε : ℝ}
  (hG : IsGaussSystem 𝔅 r u h T β ends Lk gp z m₀ ε)
  {A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ} {R : Fin 2 → Finset V}
  (hA : ∀ i, A i ∈ 𝔅.region (R i)) (hR : Disjoint (R 0) (R 1)) (hR0 : ∀ i, (R i).Nonempty)

include hG

/-! ### The cells without polymers -/

theorem cellWeight_singleton_empty (w : W) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R {w} ∅ = z w := by
  have h0 : activeSites T R (∅ : Finset (K ⊕ (V ⊕ Fin 2))) = ∅ := by
    ext s
    simp [activeSites, heavySites, termSites]
  have h1 : cellRegion ends Lk T R {w} (∅ : Finset (K ⊕ (V ⊕ Fin 2))) = cellSites ends Lk w := by
    ext s
    rw [cellRegion, cellSites, mem_filter, mem_filter, h0]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h2, h3⟩ ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
    · obtain ⟨w', hw'⟩ := hG.nonempty_ends s
      have h4 := mem_singleton.1 (h2 hw')
      exact ⟨h4 ▸ hw', fun h5 ↦ notMem_empty _ (h3 h5)⟩
    · obtain ⟨w', hw'⟩ := hG.ends_matter s h3
      rw [hw', mem_singleton] at h2
      exact ⟨by rw [hw', h2], fun h5 ↦ absurd h5 h3⟩
  rw [hG.weight_eq, cellWeight, h1, cellOp, h0, h1, cellProduct, noncommProd_singleton]
  congr 2
  have h2 : (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toLeft = ∅ := rfl
  have h3 : sourceOp A (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toRight.toRight = 1 := by
    rw [show (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toRight.toRight = ∅ from rfl]
    simp [sourceOp]
  rw [h2, h3, localPart_empty, one_mul, mul_one]
  refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
  rw [gibbsFactor]
  split_ifs with h4
  · have h5 : s ∉ Lk := (mem_filter.1 h4).2.2
    rw [polymerFactor, ite_eq_right (by simp [termSites]), ite_eq_right (by simp),
      ite_eq_right fun h6 ↦ h5 h6.1]
  · rfl

theorem cellWeight_empty_empty :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R ∅ ∅ = 1 := by
  have h1 : cellRegion ends Lk T R ∅ (∅ : Finset (K ⊕ (V ⊕ Fin 2))) = ∅ := by
    ext s
    rw [cellRegion, mem_filter, subset_empty]
    exact ⟨fun h2 ↦ absurd h2.2.1 (hG.nonempty_ends s).ne_empty,
      fun h2 ↦ absurd h2 (notMem_empty s)⟩
  have h3 : sourceOp A (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toRight.toRight = 1 := by
    rw [show (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toRight.toRight = ∅ from rfl]
    simp [sourceOp]
  rw [cellWeight, h1, regionTrace_empty, cellOp, h1, cellProduct, noncommProd_empty, h3,
    show (∅ : Finset (K ⊕ (V ⊕ Fin 2))).toLeft = ∅ from rfl, localPart_empty]
  simp only [notMem_empty, ite_eq_right, not_false_eq_true]
  rw [siteDiagonal_one, one_mul, one_mul, mul_one, one_apply_eq]

include hA hR hR0 in
theorem cellWeight_empty (Q : Finset W) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R Q ∅ = ∏ w ∈ Q, z w := by
  induction Q using Finset.induction_on with
  | empty => rw [hG.cellWeight_empty_empty, prod_empty]
  | insert w Q hw ih =>
    have h1 := hG.cellWeight_union hA hR hR0 (Q₁ := {w}) (Q₂ := Q) (disjoint_singleton_left.2 hw)
      (C₁ := ∅) (C₂ := ∅) (by simp) (by simp)
    rw [union_empty] at h1
    rw [insert_eq, h1, hG.cellWeight_singleton_empty, ih, ← insert_eq, prod_insert hw]

include hA hR hR0 in
/-- **The cells without a polymer contribute the factors `z w`.** -/
theorem cellWeight_univ (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R univ C =
      cellWeight r u h T β ends Lk gp hG.gauss_commute A R (C.biUnion (polymerCells ends T R)) C *
        ∏ w ∈ (C.biUnion (polymerCells ends T R))ᶜ, z w := by
  have h1 := hG.cellWeight_union hA hR hR0 (disjoint_compl_right (a := C.biUnion
    (polymerCells ends T R))) (C₁ := C) (C₂ := ∅) subset_rfl (by simp)
  rwa [union_empty, union_compl, hG.cellWeight_empty hA hR hR0] at h1

/-! ### The sum -/

include hA in
/-- The weight on all cells is a trace with the projections on all links. -/
theorem cellWeight_univ_eq_trace (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R univ C =
      (cellProduct gp hG.gauss_commute univ univ * (localPart u h T β C.toLeft *
        siteDiagonal (fun s x ↦ (polymerFactor r u β Lk T R C s x : ℂ)) *
          sourceOp A C.toRight.toRight)).trace := by
  set F := activeSites T R C with hF
  set Y := cellRegion ends Lk T R univ C with hY
  have hsub : C.biUnion (polymerCells ends T R) ⊆ univ := subset_univ _
  have hYc : Yᶜ = Lk \ F := by
    ext s
    rw [mem_compl, hY, cellRegion, mem_filter, mem_sdiff]
    simp only [mem_univ, subset_univ, true_and, Classical.not_imp, hF]
  set vac := siteDiagonal (vacuumFactor r (Lk \ F)) with hvac
  have hvm : vac ∈ 𝔅.region Yᶜ := siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ by
    rw [vacuumFactor, ite_eq_right (by rwa [← hYc])]
  have hFY := hG.heavySites_subset hsub
  have hSm : sourceOp A C.toRight.toRight ∈ 𝔅.region Y := 𝔅.mem_region_of_subset
    ((subset_union_right.trans subset_union_left).trans hFY) (sourceOp_mem hA _)
  have hOm := hG.cellOp_mem hA hsub
  set D := siteDiagonal (fun s x ↦ if s ∈ Y then (polymerFactor r u β Lk T R C s x : ℂ) else 1)
  have hD : D * vac = siteDiagonal (fun s x ↦ (polymerFactor r u β Lk T R C s x : ℂ)) := by
    rw [siteDiagonal_mul]
    refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
    by_cases hs : s ∈ Y
    · have h1 : s ∉ Lk \ F := by rwa [← hYc, mem_compl, not_not]
      rw [ite_eq_left hs, vacuumFactor, ite_eq_right h1, mul_one]
    · have h1 : s ∈ Lk \ F := by rwa [← hYc, mem_compl]
      obtain ⟨h2, h3⟩ := mem_sdiff.1 h1
      have h4 : s ∉ termSites T C.toLeft := fun h ↦
        h3 ((subset_union_left.trans subset_union_left) h)
      have h5 : s ∉ C.toRight.toRight.biUnion R := fun h ↦
        h3 ((subset_union_right.trans subset_union_left) h)
      have h6 : s ∉ C.toRight.toLeft := fun h ↦ h3 (subset_union_right h)
      rw [ite_eq_right hs, vacuumFactor, ite_eq_left h1, one_mul, polymerFactor, ite_eq_right h4,
        ite_eq_right h6, ite_eq_left (⟨h2, h5⟩ : s ∈ Lk ∧ s ∉ C.toRight.toRight.biUnion R)]
      split_ifs <;> simp
  have hP : ∀ Q : Finset W, cellProduct gp hG.gauss_commute Q univ * vac =
      cellProduct gp hG.gauss_commute Q F * vac := fun Q ↦ by
    have hc : ∀ w, Commute (gp w F) vac := fun w ↦ by
      have h1 : gp w F ∈ 𝔅.region Y := 𝔅.mem_region_of_subset (fun s hs ↦
        mem_filter.2 ⟨mem_univ _, subset_univ _, (mem_filter.1 hs).2.2⟩) (hG.gauss_mem w F)
      exact 𝔅.commute_of_disjoint disjoint_compl_right h1 hvm
    induction Q using Finset.induction_on with
    | empty => rw [cellProduct, cellProduct, noncommProd_empty, noncommProd_empty]
    | insert w Q hw ih =>
      rw [cellProduct, noncommProd_insert_of_notMem _ _ _ _ hw, mul_assoc]
      rw [cellProduct] at ih
      rw [ih, cellProduct, cellProduct, noncommProd_insert_of_notMem _ _ _ _ hw]
      have h2 : Commute (Q.noncommProd (fun w ↦ gp w F)
          (Set.pairwise_of_forall _ _ fun w w' ↦ hG.gauss_commute w w' F)) vac :=
        (noncommProd_commute _ _ _ _ fun w _ ↦ (hc w).symm).symm
      rw [h2.eq, ← mul_assoc, hG.gauss_vacuum, mul_assoc, ← h2.eq, ← mul_assoc]
  have hcv : Commute (sourceOp A C.toRight.toRight) vac :=
    𝔅.commute_of_disjoint disjoint_compl_right hSm hvm
  have hOv : Commute (localPart u h T β C.toLeft * D * sourceOp A C.toRight.toRight) vac := by
    refine 𝔅.commute_of_disjoint (disjoint_compl_right (a := Y)) (mul_mem (mul_mem ?_ ?_) hSm) hvm
    · exact 𝔅.mem_region_of_subset ((subset_union_left.trans subset_union_left).trans hFY)
        (localPart_mem hG.diagonal_mem hG.term_mem _)
    · exact siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ ite_eq_right hs
  rw [cellWeight, ← trace_mul_vacuumFactor, hYc, ← hvac]
  congr 1
  calc cellOp r u h T β ends Lk gp hG.gauss_commute A R univ C * vac
      = cellProduct gp hG.gauss_commute univ F *
          (localPart u h T β C.toLeft * D * sourceOp A C.toRight.toRight * vac) := by
        rw [cellOp, mul_assoc]
    _ = cellProduct gp hG.gauss_commute univ univ *
          (localPart u h T β C.toLeft * D * sourceOp A C.toRight.toRight * vac) := by
        rw [hOv.eq, ← mul_assoc, ← hP, mul_assoc]
    _ = _ := by
          rw [mul_assoc (localPart u h T β C.toLeft * D), hcv.eq, ← hD]
          simp only [mul_assoc]

/-- **The sum over the excited links.** -/
theorem sum_siteDiagonal_polymerFactor (S : Finset K) (I : Finset (Fin 2)) :
    ∑ D : Finset V, (if IsAdmissibleSet Lk T R (S.disjSum (D.disjSum I)) then
      siteDiagonal (fun s x ↦ (polymerFactor r u β Lk T R (S.disjSum (D.disjSum I)) s x : ℂ))
        else 0) = siteDiagonal (gibbsFactor u β (termSites T S)ᶜ) := by
  set H := termSites T S ∪ I.biUnion R with hH
  have hadm : ∀ D : Finset V, IsAdmissibleSet Lk T R (S.disjSum (D.disjSum I)) ↔
      D ⊆ Lk ∧ Disjoint D H := fun D ↦ by
    rw [IsAdmissibleSet, heavySites, toRight_disjSum, toLeft_disjSum, toLeft_disjSum,
      toRight_disjSum]
  have hpf : ∀ (D : Finset V) s x, polymerFactor r u β Lk T R (S.disjSum (D.disjSum I)) s x =
      if s ∈ termSites T S then 1
      else if s ∈ D then (if x = r s then 0 else Real.exp (-(β * u s x)))
      else if s ∈ Lk ∧ s ∉ I.biUnion R then (if x = r s then 1 else 0)
      else Real.exp (-(β * u s x)) := fun D s x ↦ by
    rw [polymerFactor, toRight_disjSum, toLeft_disjSum, toLeft_disjSum, toRight_disjSum]
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  swap
  · rw [siteDiagonal, diagonal_apply_ne _ hxy]
    refine sum_eq_zero fun D _ ↦ ?_
    split_ifs
    · rw [siteDiagonal, diagonal_apply_ne _ hxy]
    · rfl
  subst hxy
  set D₀ := univ.filter fun s ↦ s ∈ Lk ∧ s ∉ H ∧ x s ≠ r s with hD₀
  have hmem : ∀ s, s ∈ D₀ ↔ s ∈ Lk ∧ s ∉ H ∧ x s ≠ r s := fun s ↦ by
    rw [hD₀, mem_filter]
    exact and_iff_right (mem_univ s)
  rw [sum_eq_single D₀ (fun D _ hD ↦ ?_) fun h1 ↦ absurd (mem_univ _) h1]
  · rw [ite_eq_left ((hadm D₀).2 ⟨fun s hs ↦ ((hmem s).1 hs).1,
      disjoint_left.2 fun s hs ↦ ((hmem s).1 hs).2.1⟩), siteDiagonal, diagonal_apply_eq,
      siteDiagonal, diagonal_apply_eq]
    refine prod_congr rfl fun s _ ↦ ?_
    rw [hpf, gibbsFactor]
    by_cases h1 : s ∈ termSites T S
    · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ mem_compl.1 h2 h1, Complex.ofReal_one]
    rw [ite_eq_right h1, ite_eq_left (mem_compl.2 h1)]
    by_cases h2 : s ∈ D₀
    · rw [ite_eq_left h2, ite_eq_right ((hmem s).1 h2).2.2]
    rw [ite_eq_right h2]
    split_ifs with h3 h4
    · rw [h4, hG.vacuum_energy s h3.1, mul_zero, neg_zero, Real.exp_zero]
    · exact absurd ((hmem s).2 ⟨h3.1, fun h5 ↦ (mem_union.1 h5).elim h1 h3.2, h4⟩) h2
    · rfl
  · split_ifs with h1
    · obtain ⟨h2, h3⟩ := (hadm D).1 h1
      rw [siteDiagonal, diagonal_apply_eq]
      by_cases h4 : D ⊆ D₀
      · obtain ⟨s, hs, hsD⟩ := not_subset.1 fun h5 ↦ hD (h4.antisymm h5)
        obtain ⟨h5, h6, h7⟩ := (hmem s).1 hs
        rw [hH, mem_union, not_or] at h6
        refine prod_eq_zero (mem_univ s) ?_
        rw [hpf, ite_eq_right h6.1, ite_eq_right hsD,
          ite_eq_left (⟨h5, h6.2⟩ : s ∈ Lk ∧ s ∉ I.biUnion R), ite_eq_right h7,
          Complex.ofReal_zero]
      · obtain ⟨s, hs, hsD⟩ := not_subset.1 h4
        have h6 := disjoint_left.1 h3 hs
        have h7 : x s = r s := by
          by_contra h7
          exact hsD ((hmem s).2 ⟨h2 hs, h6, h7⟩)
        rw [hH, mem_union, not_or] at h6
        refine prod_eq_zero (mem_univ s) ?_
        rw [hpf, ite_eq_right h6.1, ite_eq_left hs, ite_eq_left h7, Complex.ofReal_zero]
    · rfl

include hA in
/-- **The trace as a sum over sets of polymers.** -/
theorem sum_cellWeight [Fintype K] (I : Finset (Fin 2)) :
    ∑ S : Finset K, ∑ D : Finset V, (if IsAdmissibleSet Lk T R (S.disjSum (D.disjSum I)) then
      cellWeight r u h T β ends Lk gp hG.gauss_commute A R univ (S.disjSum (D.disjSum I))
        else 0) =
      (cellProduct gp hG.gauss_commute univ univ *
        (exp (-(β • (siteEnergyMatrix u univ + ∑ k, h k))) * sourceOp A I)).trace := by
  rw [exp_eq_sum_localPart_mul hG.diagonal_mem hG.term_mem, sum_mul, mul_sum, trace_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← hG.sum_siteDiagonal_polymerFactor (R := R) S I, mul_sum, sum_mul, mul_sum, trace_sum]
  refine sum_congr rfl fun D _ ↦ ?_
  split_ifs
  · rw [hG.cellWeight_univ_eq_trace hA, toRight_disjSum, toRight_disjSum, toLeft_disjSum]
  · rw [mul_zero, zero_mul, mul_zero, trace_zero]

/-! ### The size of the weights -/

theorem z_ne_zero (w : W) : z w ≠ 0 := fun h0 ↦ by
  have h1 := hG.weight_le w
  rw [h0, norm_zero, mul_zero] at h1
  refine absurd h1 (not_le.2 (prod_pos fun s _ ↦ ?_))
  exact sum_pos (fun x _ ↦ Real.exp_pos _) ⟨r s, mem_univ _⟩

/-- The weight of a set of polymers on its cells, divided by the factors of the cells. -/
def activity (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ) (R : Fin 2 → Finset V)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) : ℂ :=
  if IsAdmissibleSet Lk T R C then
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R (C.biUnion (polymerCells ends T R)) C /
      ∏ w ∈ C.biUnion (polymerCells ends T R), z w
  else 0

/-- The norm of a product of the operators of the cells. -/
theorem norm_cellProduct_le (Q : Finset W) (F : Finset V) :
    ‖cellProduct gp hG.gauss_commute Q F‖ ≤ 1 := by
  have : Nonempty (∀ s, X s) := ⟨r⟩
  induction Q using Finset.induction_on with
  | empty => rw [cellProduct, noncommProd_empty, norm_one]
  | insert w Q hw ih =>
    rw [cellProduct, noncommProd_insert_of_notMem _ _ _ _ hw]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hG.norm_gauss_le _ _) ih (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))

theorem cellFactor_eq_one {C : Finset (K ⊕ (V ⊕ Fin 2))} {s : V} (hs : s ∈ termSites T C.toLeft)
    (x : X s) : cellFactor r u β ends Lk T R C s x = 1 := by
  rw [cellFactor, ite_eq_left (hG.heavySites_subset subset_rfl
    ((subset_union_left.trans subset_union_left) hs)), polymerFactor, ite_eq_left hs]

/-- The sum over the states of one site. -/
theorem sum_cellFactor_le {C : Finset (K ⊕ (V ⊕ Fin 2))} (hC : IsAdmissibleSet Lk T R C) (s : V) :
    (∑ x, if s ∈ termSites T C.toLeft then Real.exp (-(β * u s x)) else
        cellFactor r u β ends Lk T R C s x) ≤
      (if s ∈ heavySites T R C then 2 else 1) * (if s ∈ C.toRight.toLeft then ε else 1) *
        if s ∈ univ.filter (fun s ↦ ends s ⊆ C.biUnion (polymerCells ends T R) ∧ s ∉ Lk) then
          ∑ x, Real.exp (-(β * u s x)) else 1 := by
  set Q := C.biUnion (polymerCells ends T R) with hQ
  set Y := cellRegion ends Lk T R Q C with hY
  have hFY : activeSites T R C ⊆ Y := hG.heavySites_subset subset_rfl
  have hterm : termSites T C.toLeft ⊆ activeSites T R C :=
    subset_union_left.trans subset_union_left
  set g := cellFactor r u β ends Lk T R C with hg
  set q : V → ℝ := fun s ↦ ∑ x, Real.exp (-(β * u s x)) with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s ↦ sum_nonneg fun x _ ↦ (Real.exp_pos _).le
  have hq2 : ∀ s ∈ Lk, q s ≤ 2 := fun s hs ↦ by
    rw [hq]
    dsimp only
    rw [← add_sum_erase _ _ (mem_univ (r s)), hG.vacuum_energy s hs, mul_zero, neg_zero,
      Real.exp_zero]
    linarith [hG.excited_le s hs, hG.excited_le_one]
  by_cases hsY : s ∈ Y
  swap
  · have h3 : s ∉ activeSites T R C := fun h ↦ hsY (hFY h)
    have h4 : s ∉ heavySites T R C := fun h ↦ h3 (subset_union_left h)
    have h5 : s ∉ C.toRight.toLeft := fun h ↦ h3 (subset_union_right h)
    have h6 : s ∉ univ.filter (fun s ↦ ends s ⊆ Q ∧ s ∉ Lk) := fun h ↦ hsY
      (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1, fun h' ↦ absurd h' (mem_filter.1 h).2.2⟩)
    rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, mul_one, mul_one]
    refine le_of_eq ?_
    have h7 : ∀ x, (if s ∈ termSites T C.toLeft then Real.exp (-(β * u s x)) else g s x) =
        if x = r s then 1 else 0 := fun x ↦
      (ite_eq_right fun h ↦ h3 (hterm h)).trans (ite_eq_right hsY)
    rw [sum_congr rfl fun x _ ↦ h7 x, sum_ite_eq' univ (r s), ite_eq_left (mem_univ _)]
  have hgq : s ∉ C.toRight.toLeft → (s ∉ Lk ∨ s ∈ heavySites T R C) →
      (∑ x, if s ∈ termSites T C.toLeft then Real.exp (-(β * u s x)) else g s x) = q s :=
    fun h3 h4 ↦ sum_congr rfl fun x _ ↦ by
      by_cases h5 : s ∈ termSites T C.toLeft
      · rw [ite_eq_left h5]
      · rw [ite_eq_right h5, hg, cellFactor]
        rw [ite_eq_left hsY, polymerFactor, ite_eq_right h5, ite_eq_right h3, ite_eq_right]
        rintro ⟨h6, h7⟩
        exact h4.elim (fun h ↦ h h6) fun h ↦ (mem_union.1 h).elim h5 h7
  by_cases hsL : s ∈ Lk
  · have h6 : s ∉ univ.filter (fun s ↦ ends s ⊆ Q ∧ s ∉ Lk) := fun h ↦
      (mem_filter.1 h).2.2 hsL
    rw [ite_eq_right h6, mul_one]
    by_cases hsD : s ∈ C.toRight.toLeft
    · have h4 := disjoint_left.1 hC.2 hsD
      rw [ite_eq_right h4, ite_eq_left hsD, one_mul]
      refine le_trans (le_of_eq ?_) (hG.excited_le s hsL)
      rw [← add_sum_erase _ _ (mem_univ (r s))]
      have h5 : s ∉ termSites T C.toLeft := fun h ↦ h4 (subset_union_left h)
      have h7 : ∀ x, (if s ∈ termSites T C.toLeft then Real.exp (-(β * u s x)) else g s x) =
          if x = r s then 0 else Real.exp (-(β * u s x)) := fun x ↦ by
        rw [ite_eq_right h5, hg, cellFactor]
        rw [ite_eq_left hsY, polymerFactor, ite_eq_right h5, ite_eq_left hsD]
      rw [h7, ite_eq_left rfl, zero_add]
      exact sum_congr rfl fun x hx ↦ by rw [h7, ite_eq_right (mem_erase.1 hx).1]
    · have h4 : s ∈ heavySites T R C := (mem_union.1 ((mem_filter.1 hsY).2.2 hsL)).resolve_right
        hsD
      rw [hgq hsD (Or.inr h4), ite_eq_left h4, ite_eq_right hsD, mul_one]
      exact hq2 s hsL
  · have hsD : s ∉ C.toRight.toLeft := fun h ↦ hsL (hC.1 h)
    have h6 : s ∈ univ.filter (fun s ↦ ends s ⊆ Q ∧ s ∉ Lk) :=
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hsY).2.1, hsL⟩
    rw [hgq hsD (Or.inl hsL), ite_eq_right hsD, ite_eq_left h6, mul_one]
    split_ifs
    · linarith [hq0 s]
    · rw [one_mul]

/-- The product of the sums over the states of the sites. -/
theorem prod_sum_cellFactor_le {C : Finset (K ⊕ (V ⊕ Fin 2))} (hC : IsAdmissibleSet Lk T R C) :
    ∏ s, ∑ x, (if s ∈ termSites T C.toLeft then Real.exp (-(β * u s x)) else
        cellFactor r u β ends Lk T R C s x) ≤
      2 ^ #(heavySites T R C) * ε ^ #C.toRight.toLeft *
        ∏ w ∈ C.biUnion (polymerCells ends T R), (m₀ * ‖z w‖) := by
  set Q := C.biUnion (polymerCells ends T R) with hQ
  have hε : 0 ≤ ε ∨ Lk = ∅ := by
    rcases Lk.eq_empty_or_nonempty with h2 | ⟨s, hs⟩
    · exact Or.inr h2
    · exact Or.inl ((sum_nonneg fun x _ ↦ (Real.exp_pos _).le).trans (hG.excited_le s hs))
  set q : V → ℝ := fun s ↦ ∑ x, Real.exp (-(β * u s x)) with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s ↦ sum_nonneg fun x _ ↦ (Real.exp_pos _).le
  refine (prod_le_prod₀ (fun s _ ↦ sum_nonneg fun x _ ↦ ?_)
    fun s _ ↦ hG.sum_cellFactor_le hC s).trans ?_
  · split_ifs
    exacts [(Real.exp_pos _).le, cellFactor_nonneg C s x]
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_mem, prod_ite_mem, prod_ite_mem, univ_inter,
    univ_inter, univ_inter, prod_const, prod_const]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · have h3 : univ.filter (fun s ↦ ends s ⊆ Q ∧ s ∉ Lk) = Q.biUnion (cellSites ends Lk) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, cellSites]
      constructor
      · rintro ⟨h4, h5⟩
        obtain ⟨w, hw⟩ := hG.nonempty_ends s
        exact ⟨w, h4 hw, hw, h5⟩
      · rintro ⟨w, hw, h4, h5⟩
        obtain ⟨w', hw'⟩ := hG.ends_matter s h5
        rw [hw', mem_singleton] at h4
        rw [hw', singleton_subset_iff, ← h4]
        exact ⟨hw, h5⟩
    rw [h3, prod_biUnion]
    · exact prod_le_prod₀ (fun w _ ↦ prod_nonneg fun s _ ↦ hq0 s) fun w _ ↦ hG.weight_le w
    · refine fun w _ w' _ hne ↦ disjoint_left.2 fun s hs hs' ↦ hne ?_
      obtain ⟨-, h4, h5⟩ := mem_filter.1 hs
      obtain ⟨w₀, hw₀⟩ := hG.ends_matter s h5
      have h6 := (mem_filter.1 hs').2.1
      rw [hw₀, mem_singleton] at h4 h6
      rw [h4, h6]
  · refine mul_nonneg (by positivity) ?_
    rcases hε with h3 | h3
    · exact pow_nonneg h3 _
    · rw [show C.toRight.toLeft = ∅ from subset_empty.1 (h3 ▸ hC.1), card_empty, pow_zero]
      exact zero_le_one

include hA in
/-- The weight on the cells of the polymers as a trace with the part of the Gibbs operator. -/
theorem cellWeight_eq_trace (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R
        (C.biUnion (polymerCells ends T R)) C =
      (sourceOp A C.toRight.toRight * cellProduct gp hG.gauss_commute
        (C.biUnion (polymerCells ends T R)) (activeSites T R C) * (localPart u h T β C.toLeft *
          siteDiagonal fun s x ↦ (cellFactor r u β ends Lk T R C s x : ℂ))).trace := by
  set Q := C.biUnion (polymerCells ends T R) with hQ
  set Y := cellRegion ends Lk T R Q C with hY
  set S₀ := sourceOp A C.toRight.toRight
  set P := cellProduct gp hG.gauss_commute Q (activeSites T R C)
  have hFY : activeSites T R C ⊆ Y := hG.heavySites_subset subset_rfl
  have hSm : S₀ ∈ 𝔅.region Y := 𝔅.mem_region_of_subset
    ((subset_union_right.trans subset_union_left).trans hFY) (sourceOp_mem hA _)
  have hvm : siteDiagonal (vacuumFactor r Yᶜ) ∈ 𝔅.region Yᶜ :=
    siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ by rw [vacuumFactor, ite_eq_right hs]
  have hterm : termSites T C.toLeft ⊆ activeSites T R C :=
    subset_union_left.trans subset_union_left
  set g := cellFactor r u β ends Lk T R C with hg
  have hD : siteDiagonal (fun s x ↦ if s ∈ Y then (polymerFactor r u β Lk T R C s x : ℂ) else 1) *
      siteDiagonal (vacuumFactor r Yᶜ) = siteDiagonal fun s x ↦ (g s x : ℂ) := by
    rw [siteDiagonal_mul]
    refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
    rw [hg, cellFactor]
    by_cases hs : s ∈ Y
    · rw [ite_eq_left hs, ite_eq_left hs, vacuumFactor, ite_eq_right fun h ↦ mem_compl.1 h hs,
        mul_one]
    · rw [ite_eq_right hs, ite_eq_right hs, vacuumFactor, ite_eq_left (mem_compl.2 hs), one_mul]
      split_ifs <;> simp
  have h2 : S₀ * siteDiagonal (vacuumFactor r Yᶜ) = siteDiagonal (vacuumFactor r Yᶜ) * S₀ :=
    (𝔅.commute_of_disjoint disjoint_compl_right hSm hvm).eq
  have h3 : cellOp r u h T β ends Lk gp hG.gauss_commute A R Q C *
      siteDiagonal (vacuumFactor r Yᶜ) =
        P * (localPart u h T β C.toLeft * siteDiagonal fun s x ↦ (g s x : ℂ)) * S₀ := by
    rw [cellOp, ← hD]
    simp only [mul_assoc]
    rw [h2]
  have h1 : cellWeight r u h T β ends Lk gp hG.gauss_commute A R Q C =
      (cellOp r u h T β ends Lk gp hG.gauss_commute A R Q C *
        siteDiagonal (vacuumFactor r Yᶜ)).trace := (trace_mul_vacuumFactor r Y _).symm
  rw [h1, h3, trace_mul_comm, mul_assoc]

include hA in
/-- **The weight of a set of polymers is small.** -/
theorem norm_cellWeight_le {C : Finset (K ⊕ (V ⊕ Fin 2))} (hC : IsAdmissibleSet Lk T R C) :
    ‖cellWeight r u h T β ends Lk gp hG.gauss_commute A R
        (C.biUnion (polymerCells ends T R)) C‖ ≤
      (∏ i ∈ C.toRight.toRight, ‖A i‖) * (∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1)) *
        (2 ^ #(heavySites T R C) * ε ^ #C.toRight.toLeft *
          ∏ w ∈ C.biUnion (polymerCells ends T R), (m₀ * ‖z w‖)) := by
  set S₀ := sourceOp A C.toRight.toRight
  set P := cellProduct gp hG.gauss_commute (C.biUnion (polymerCells ends T R)) (activeSites T R C)
  have : Nonempty (∀ s, X s) := ⟨r⟩
  have hn : 0 ≤ ∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1) := prod_nonneg fun k _ ↦
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hG.beta_nonneg (norm_nonneg _)))
  rw [hG.cellWeight_eq_trace hA]
  refine (norm_trace_mul_localPart_mul_le hG.diagonal_mem hG.term_mem hG.beta_nonneg
    hG.isHermitian_term C.toLeft (cellFactor_nonneg C)
      (fun s hs x ↦ hG.cellFactor_eq_one hs x) (S₀ * P)).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hn) (hG.prod_sum_cellFactor_le hC)
    (prod_nonneg fun s _ ↦ sum_nonneg fun x _ ↦ ?_)
    (mul_nonneg (prod_nonneg fun i _ ↦ norm_nonneg _) hn)
  · refine (norm_mul_le _ _).trans ?_
    calc ‖S₀‖ * ‖P‖ ≤ ‖S₀‖ * 1 :=
          mul_le_mul_of_nonneg_left (hG.norm_cellProduct_le _ _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact norm_sourceOp_le r A _
  · split_ifs
    exacts [(Real.exp_pos _).le, cellFactor_nonneg C s x]

include hA in
/-- **The activity of a set of polymers is at most the product of the bounds of the polymers.** -/
theorem norm_activity_le (hε : 0 ≤ ε) {α : Fin 2 → ℝ} (hα : ∀ i, ‖A i‖ ≤ α i)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    ‖hG.activity A R C‖ ≤ ∏ γ ∈ C, polymerBound h T β ends m₀ ε R α γ := by
  have hm := hG.one_le
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (norm_nonneg _).trans (hα i)
  have hk : ∀ k, 0 ≤ Real.exp (β * ‖h k‖) - 1 := fun k ↦
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hG.beta_nonneg (norm_nonneg _)))
  have hprod : ∏ γ ∈ C, polymerBound h T β ends m₀ ε R α γ =
      (∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1) * 2 ^ #(T k)) *
        (ε ^ #C.toRight.toLeft * ∏ i ∈ C.toRight.toRight, α i * 2 ^ #(R i)) *
          ∏ γ ∈ C, m₀ ^ #(polymerCells ends T R γ) := by
    simp only [polymerBound]
    rw [prod_mul_distrib]
    congr 1
    conv_lhs => rw [← toLeft_disjSum_toRight (u := C), prod_disjSum,
      ← toLeft_disjSum_toRight (u := C.toRight), prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const]
  rw [activity]
  split_ifs with hC
  swap
  · rw [norm_zero, hprod]
    refine mul_nonneg (mul_nonneg (prod_nonneg fun k _ ↦ mul_nonneg (hk k) (by positivity))
      (mul_nonneg (pow_nonneg hε _) (prod_nonneg fun i _ ↦ mul_nonneg (hα0 i) (by positivity))))
        (prod_nonneg fun γ _ ↦ by positivity)
  set Q := C.biUnion (polymerCells ends T R) with hQ
  have hz : 0 < ∏ w ∈ Q, ‖z w‖ := prod_pos fun w _ ↦ norm_pos_iff.2 (hG.z_ne_zero w)
  rw [norm_div, norm_prod, div_le_iff₀ hz]
  refine (hG.norm_cellWeight_le hA hC).trans ?_
  rw [prod_mul_distrib, prod_const, hprod, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  have h1 : (2 : ℝ) ^ #(heavySites T R C) ≤
      2 ^ (∑ k ∈ C.toLeft, #(T k)) * 2 ^ ∑ i ∈ C.toRight.toRight, #(R i) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two ((card_union_le _ _).trans
      (add_le_add card_biUnion_le card_biUnion_le))
  have h2 : m₀ ^ #Q ≤ m₀ ^ ∑ γ ∈ C, #(polymerCells ends T R γ) :=
    pow_le_pow_right₀ hm card_biUnion_le
  have h3 : ∏ i ∈ C.toRight.toRight, ‖A i‖ ≤ ∏ i ∈ C.toRight.toRight, α i :=
    prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hα i
  have h4 : 0 ≤ ∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1) := prod_nonneg fun k _ ↦ hk k
  have h5 : 0 ≤ ∏ i ∈ C.toRight.toRight, ‖A i‖ := prod_nonneg fun i _ ↦ norm_nonneg _
  have h6 : 0 ≤ ε ^ #C.toRight.toLeft := pow_nonneg hε _
  have h7 : 0 ≤ m₀ := zero_le_one.trans hm
  calc _ = ((∏ i ∈ C.toRight.toRight, ‖A i‖) * 2 ^ #(heavySites T R C) * m₀ ^ #Q) *
        ((∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1)) * ε ^ #C.toRight.toLeft *
          ∏ w ∈ Q, ‖z w‖) := by ring
    _ ≤ ((∏ i ∈ C.toRight.toRight, α i) *
          (2 ^ (∑ k ∈ C.toLeft, #(T k)) * 2 ^ ∑ i ∈ C.toRight.toRight, #(R i)) *
            m₀ ^ ∑ γ ∈ C, #(polymerCells ends T R γ)) *
        ((∏ k ∈ C.toLeft, (Real.exp (β * ‖h k‖) - 1)) * ε ^ #C.toRight.toLeft *
          ∏ w ∈ Q, ‖z w‖) := by
        have h8 : 0 ≤ ∏ i ∈ C.toRight.toRight, α i := prod_nonneg fun i _ ↦ hα0 i
        gcongr
    _ = _ := by ring

end IsGaussSystem

end ManyBody

end
