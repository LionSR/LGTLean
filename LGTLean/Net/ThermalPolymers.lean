/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GibbsParts

/-!
# The Gibbs trace with local projections as a sum over polymers

Let `H = ∑_s u_s + ∑_k h_k` on a finite set of sites and `P = ∏_w P_w` a product of commuting
operators of cells `w`, in gauge theory the projections of the Gauss laws. The traces
`Tr (P e^{-βH} O)` are written as sums over sets of polymers. A polymer is a term `h_k`, a link
whose state is not the vacuum, or a local factor of `O`. The weight of a set of polymers is a trace
over the sites of its cells only, and it is multiplicative for sets without a common cell.

The projections `P_w` have large regions, but if all other links are in the vacuum they reduce to
operators of the matter in the cell.

* `ManyBody.IsGaussSystem`: the assumptions.
* `ManyBody.IsGaussSystem.cellWeight_union`: the weights of sets of polymers on disjoint cells
  multiply.

The module contains no gauge theory and belongs in QICLean; it is stated here while its interface
is unsettled.
-/

open Finset Matrix NormedSpace ClusterExpansion
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {X : V → Type*}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {K : Type*} [DecidableEq K]

/-- The projection onto the reference state for the sites in `G`. -/
def vacuumFactor (r : ∀ s, X s) (G : Finset V) (s : V) (x : X s) : ℂ :=
  if s ∈ G then (if x = r s then 1 else 0) else 1

/-- The sites without a vacuum that belong to the cell `w`. -/
def cellSites (ends : V → Finset W) (Lk : Finset V) (w : W) : Finset V :=
  univ.filter fun s ↦ w ∈ ends s ∧ s ∉ Lk

/-- **A finite system with local projections.** The sites are links, `s ∈ Lk`, and other sites, the
matter; every link ends at one or several *cells* `w`, `ends s`, and every other site belongs to one
cell. A link has a reference state `r s`, the vacuum, with energy zero.

* `H = ∑_s u_s + ∑_k h_k` with energies `u_s` of the sites and terms `h_k` in the regions `T k` of a
  trace net.
* For every cell there is an operator `gp w`, for a gauge theory the projection onto the vectors
  that satisfy the Gauss law. It acts on the sites and the links of the cell. If the links outside
  `F` are in the vacuum, it reduces to an operator `gp w F` on the links in `F`.
* `z w` is the trace of `gp w` with the Gibbs weights on the sites of the cell, if all links are in
  the vacuum, and `m₀` compares it with the trace without `gp w`.
* `ε` bounds the sum of the Gibbs weights of the states of a link except the vacuum. -/
structure IsGaussSystem (𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)) (r : ∀ s, X s)
    (u : ∀ s, X s → ℝ) (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ) (T : K → Finset V) (β : ℝ)
    (ends : V → Finset W) (Lk : Finset V)
    (gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ) (z : W → ℂ) (m₀ ε : ℝ) : Prop where
  isTraceNet : IsTraceNet 𝔅
  diagonal_mem : ∀ s (g : X s → ℂ), diagonal (fun x : ∀ s, X s ↦ g (x s)) ∈ 𝔅.region {s}
  term_mem : ∀ k, h k ∈ 𝔅.region (T k)
  isHermitian_term : ∀ k, (h k).IsHermitian
  nonempty_term : ∀ k, (T k).Nonempty
  beta_nonneg : 0 ≤ β
  nonempty_ends : ∀ s, (ends s).Nonempty
  ends_matter : ∀ s ∉ Lk, ∃ w, ends s = {w}
  gauss_mem : ∀ w F, gp w F ∈ 𝔅.region (univ.filter fun s ↦ w ∈ ends s ∧ (s ∈ Lk → s ∈ F))
  gauss_congr : ∀ w F F', (∀ s ∈ Lk, w ∈ ends s → (s ∈ F ↔ s ∈ F')) → gp w F = gp w F'
  gauss_vacuum : ∀ w F, gp w univ * siteDiagonal (vacuumFactor r (Lk \ F)) =
    gp w F * siteDiagonal (vacuumFactor r (Lk \ F))
  gauss_commute : ∀ w w' F, Commute (gp w F) (gp w' F)
  norm_gauss_le : ∀ w F, ‖gp w F‖ ≤ 1
  weight_eq : ∀ w, z w = regionTrace r (cellSites ends Lk w)
    (gp w ∅ * siteDiagonal (gibbsFactor u β (cellSites ends Lk w)))
  weight_le : ∀ w, ∏ s ∈ cellSites ends Lk w, ∑ x, Real.exp (-(β * u s x)) ≤ m₀ * ‖z w‖
  one_le : 1 ≤ m₀
  vacuum_energy : ∀ s ∈ Lk, u s (r s) = 0
  excited_le : ∀ s ∈ Lk, ∑ x ∈ univ.erase (r s), Real.exp (-(β * u s x)) ≤ ε
  excited_le_one : ε ≤ 1

/-! ### Sets of polymers -/

/-- The sites on which the terms and the sources of a set of polymers act. A polymer is a term, an
excited link, or a source. -/
def heavySites (T : K → Finset V) (R : Fin 2 → Finset V) (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    Finset V :=
  C.toLeft.biUnion T ∪ C.toRight.toRight.biUnion R

/-- The sites of a set of polymers. -/
def activeSites (T : K → Finset V) (R : Fin 2 → Finset V) (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    Finset V :=
  heavySites T R C ∪ C.toRight.toLeft

/-- The cells of a polymer. -/
def polymerCells (ends : V → Finset W) (T : K → Finset V) (R : Fin 2 → Finset V) :
    K ⊕ (V ⊕ Fin 2) → Finset W :=
  Sum.elim (fun k ↦ (T k).biUnion ends) (Sum.elim ends fun i ↦ (R i).biUnion ends)

/-- The sets of polymers that occur: the excited sites are links, and not sites of a term or of a
source of the set. -/
def IsAdmissibleSet (Lk : Finset V) (T : K → Finset V) (R : Fin 2 → Finset V)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) : Prop :=
  C.toRight.toLeft ⊆ Lk ∧ Disjoint C.toRight.toLeft (heavySites T R C)

instance (Lk : Finset V) (T : K → Finset V) (R : Fin 2 → Finset V)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) : Decidable (IsAdmissibleSet Lk T R C) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The weights of the states of the sites for a set of polymers: one on the sites of the terms,
which are contained in the part of the Gibbs operator, the Gibbs weight without the vacuum on an
excited link, the vacuum on the other links, and the Gibbs weight elsewhere. -/
def polymerFactor (r : ∀ s, X s) (u : ∀ s, X s → ℝ) (β : ℝ) (Lk : Finset V) (T : K → Finset V)
    (R : Fin 2 → Finset V) (C : Finset (K ⊕ (V ⊕ Fin 2))) (s : V) (x : X s) : ℝ :=
  if s ∈ C.toLeft.biUnion T then 1
  else if s ∈ C.toRight.toLeft then (if x = r s then 0 else Real.exp (-(β * u s x)))
  else if s ∈ Lk ∧ s ∉ C.toRight.toRight.biUnion R then (if x = r s then 1 else 0)
  else Real.exp (-(β * u s x))

/-- The product of the sources in a set. -/
def sourceOp (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ) (I : Finset (Fin 2)) :
    Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  (if 0 ∈ I then A 0 else 1) * if 1 ∈ I then A 1 else 1

/-- The sites of the cells `Q`: the matter, and the links with all ends in `Q` that are active. -/
def cellRegion (ends : V → Finset W) (Lk : Finset V) (T : K → Finset V) (R : Fin 2 → Finset V)
    (Q : Finset W) (C : Finset (K ⊕ (V ⊕ Fin 2))) : Finset V :=
  univ.filter fun s ↦ ends s ⊆ Q ∧ (s ∈ Lk → s ∈ activeSites T R C)

section Sets

variable {T : K → Finset V} {R : Fin 2 → Finset V} {ends : V → Finset W} {Lk : Finset V}
  {C C₁ C₂ : Finset (K ⊕ (V ⊕ Fin 2))}

omit [Fintype V] in
theorem heavySites_union : heavySites T R (C₁ ∪ C₂) = heavySites T R C₁ ∪ heavySites T R C₂ := by
  ext s
  simp only [heavySites, mem_union, mem_biUnion, mem_toLeft, mem_toRight]
  constructor
  · rintro (⟨k, h | h, hs⟩ | ⟨i, h | h, hs⟩)
    exacts [Or.inl (Or.inl ⟨k, h, hs⟩), Or.inr (Or.inl ⟨k, h, hs⟩), Or.inl (Or.inr ⟨i, h, hs⟩),
      Or.inr (Or.inr ⟨i, h, hs⟩)]
  · rintro ((⟨k, h, hs⟩ | ⟨i, h, hs⟩) | (⟨k, h, hs⟩ | ⟨i, h, hs⟩))
    exacts [Or.inl ⟨k, Or.inl h, hs⟩, Or.inr ⟨i, Or.inl h, hs⟩, Or.inl ⟨k, Or.inr h, hs⟩,
      Or.inr ⟨i, Or.inr h, hs⟩]

omit [Fintype V] in
theorem activeSites_union :
    activeSites T R (C₁ ∪ C₂) = activeSites T R C₁ ∪ activeSites T R C₂ := by
  rw [activeSites, activeSites, activeSites, heavySites_union, toRight_union, toLeft_union]
  ext s
  simp only [mem_union]
  tauto

omit [Fintype V] [Fintype W] in
/-- The ends of an active site are cells of the polymers. -/
theorem ends_subset_of_mem_activeSites {s : V} (hs : s ∈ activeSites T R C) :
    ends s ⊆ C.biUnion (polymerCells ends T R) := by
  simp only [activeSites, heavySites, mem_union, mem_biUnion, mem_toLeft,
    mem_toRight] at hs
  intro w hw
  rcases hs with (⟨k, hk, hs⟩ | ⟨i, hi, hs⟩) | hs
  · exact mem_biUnion.2 ⟨_, hk, mem_biUnion.2 ⟨s, hs, hw⟩⟩
  · exact mem_biUnion.2 ⟨_, hi, mem_biUnion.2 ⟨s, hs, hw⟩⟩
  · exact mem_biUnion.2 ⟨_, hs, hw⟩

end Sets

namespace IsGaussSystem

variable {𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)} {r : ∀ s, X s} {u : ∀ s, X s → ℝ}
  {h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ} {T : K → Finset V} {β : ℝ} {ends : V → Finset W}
  {Lk : Finset V} {gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ} {z : W → ℂ} {m₀ ε : ℝ}
  (hG : IsGaussSystem 𝔅 r u h T β ends Lk gp z m₀ ε)
  {A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ} {R : Fin 2 → Finset V}
  (hA : ∀ i, A i ∈ 𝔅.region (R i)) (hR : Disjoint (R 0) (R 1)) (hR0 : ∀ i, (R i).Nonempty)

/-- The product of the operators of the cells in `Q`, with the links in `F`. -/
def cellProduct (gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (hc : ∀ w w' F, Commute (gp w F) (gp w' F)) (Q : Finset W) (F : Finset V) :
    Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  Q.noncommProd (fun w ↦ gp w F) (Set.pairwise_of_forall _ _ fun w w' ↦ hc w w' F)

/-- The operator of a set of polymers on the cells `Q`. -/
def cellOp (r : ∀ s, X s) (u : ∀ s, X s → ℝ) (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (T : K → Finset V) (β : ℝ) (ends : V → Finset W) (Lk : Finset V)
    (gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (hc : ∀ w w' F, Commute (gp w F) (gp w' F))
    (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ) (R : Fin 2 → Finset V) (Q : Finset W)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) : Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  cellProduct gp hc Q (activeSites T R C) *
    (localPart u h T β C.toLeft * siteDiagonal (fun s x ↦
      if s ∈ cellRegion ends Lk T R Q C then (polymerFactor r u β Lk T R C s x : ℂ) else 1) *
        sourceOp A C.toRight.toRight)

/-- **The weight of a set of polymers on the cells `Q`.** -/
def cellWeight (r : ∀ s, X s) (u : ∀ s, X s → ℝ) (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (T : K → Finset V) (β : ℝ) (ends : V → Finset W) (Lk : Finset V)
    (gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (hc : ∀ w w' F, Commute (gp w F) (gp w' F))
    (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ) (R : Fin 2 → Finset V) (Q : Finset W)
    (C : Finset (K ⊕ (V ⊕ Fin 2))) : ℂ :=
  regionTrace r (cellRegion ends Lk T R Q C) (cellOp r u h T β ends Lk gp hc A R Q C)

omit [DecidableEq K] in
include hA in
theorem sourceOp_mem (I : Finset (Fin 2)) : sourceOp A I ∈ 𝔅.region (I.biUnion R) := by
  refine mul_mem ?_ ?_
  · split_ifs with h0
    · exact 𝔅.mem_region_of_subset (subset_biUnion_of_mem R h0) (hA 0)
    · exact one_mem _
  · split_ifs with h0
    · exact 𝔅.mem_region_of_subset (subset_biUnion_of_mem R h0) (hA 1)
    · exact one_mem _

omit [Fintype W] [DecidableEq W] [DecidableEq K] in
include hA hR in
theorem sourceOp_union {I I' : Finset (Fin 2)} (hI : Disjoint I I') :
    sourceOp A (I ∪ I') = sourceOp A I * sourceOp A I' := by
  have hc : A 0 * A 1 = A 1 * A 0 := (𝔅.commute_of_disjoint hR (hA 0) (hA 1)).eq
  have h1 : ∀ i, i ∈ I → i ∉ I' := fun i hi hi' ↦ disjoint_left.1 hI hi hi'
  simp only [sourceOp, mem_union]
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h0' : (0 : Fin 2) ∈ I' <;>
    by_cases h2 : (1 : Fin 2) ∈ I <;> by_cases h2' : (1 : Fin 2) ∈ I' <;>
      first
      | exact absurd h0' (h1 0 h0)
      | exact absurd h2' (h1 1 h2)
      | (rw [ite_eq_left (Or.inl h0), ite_eq_left (Or.inr h2'), ite_eq_left h0, ite_eq_right h2,
          ite_eq_right h0', ite_eq_left h2', mul_one, one_mul])
      | (rw [ite_eq_left (Or.inr h0'), ite_eq_left (Or.inl h2), ite_eq_left h0', ite_eq_right h2',
          ite_eq_right h0, ite_eq_left h2, mul_one, one_mul, hc])
      | simp only [h0, h0', h2, h2', or_self, or_true, true_or, ite_true, ite_false, mul_one,
          one_mul]

include hG

theorem heavySites_subset {Q : Finset W} {C : Finset (K ⊕ (V ⊕ Fin 2))}
    (hQ : C.biUnion (polymerCells ends T R) ⊆ Q) : activeSites T R C ⊆ cellRegion ends Lk T R Q C :=
  fun _ hs ↦ mem_filter.2 ⟨mem_univ _, (ends_subset_of_mem_activeSites hs).trans hQ, fun _ ↦ hs⟩

theorem cellProduct_mem {Q : Finset W} {C : Finset (K ⊕ (V ⊕ Fin 2))}
    (hQ : C.biUnion (polymerCells ends T R) ⊆ Q) :
    cellProduct gp hG.gauss_commute Q (activeSites T R C) ∈
      𝔅.region (cellRegion ends Lk T R Q C) := by
  refine Submonoid.noncommProd_mem (𝔅.region (cellRegion ends Lk T R Q C)).toSubmonoid _ _ _
    fun w hw ↦ 𝔅.mem_region_of_subset (fun s hs ↦ ?_) (hG.gauss_mem w _)
  obtain ⟨-, h2, h3⟩ := mem_filter.1 hs
  refine mem_filter.2 ⟨mem_univ _, ?_, h3⟩
  by_cases hsL : s ∈ Lk
  · exact (ends_subset_of_mem_activeSites (h3 hsL)).trans hQ
  · obtain ⟨w', hw'⟩ := hG.ends_matter s hsL
    rw [hw', mem_singleton] at h2
    rw [hw', ← h2]
    exact singleton_subset_iff.2 hw

include hA in
/-- The operator of a set of polymers acts on the region of its cells. -/
theorem cellOp_mem {Q : Finset W} {C : Finset (K ⊕ (V ⊕ Fin 2))}
    (hQ : C.biUnion (polymerCells ends T R) ⊆ Q) :
    cellOp r u h T β ends Lk gp hG.gauss_commute A R Q C ∈
      𝔅.region (cellRegion ends Lk T R Q C) := by
  have h1 := hG.heavySites_subset hQ
  refine mul_mem (hG.cellProduct_mem hQ) (mul_mem (mul_mem ?_ ?_) ?_)
  · exact 𝔅.mem_region_of_subset ((subset_union_left.trans subset_union_left).trans h1)
      (localPart_mem hG.diagonal_mem hG.term_mem _)
  · exact siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ ite_eq_right hs
  · exact 𝔅.mem_region_of_subset ((subset_union_right.trans subset_union_left).trans h1)
      (sourceOp_mem hA _)

include hA hR hR0 in
/-- **The operators of two sets of polymers on disjoint cells multiply.** -/
theorem cellWeight_union {Q₁ Q₂ : Finset W} (hQ : Disjoint Q₁ Q₂)
    {C₁ C₂ : Finset (K ⊕ (V ⊕ Fin 2))} (h₁ : C₁.biUnion (polymerCells ends T R) ⊆ Q₁)
    (h₂ : C₂.biUnion (polymerCells ends T R) ⊆ Q₂) :
    cellWeight r u h T β ends Lk gp hG.gauss_commute A R (Q₁ ∪ Q₂) (C₁ ∪ C₂) =
      cellWeight r u h T β ends Lk gp hG.gauss_commute A R Q₁ C₁ *
        cellWeight r u h T β ends Lk gp hG.gauss_commute A R Q₂ C₂ := by
  -- the ends of a site are not in both
  have hboth : ∀ {s}, ends s ⊆ Q₁ → ends s ⊆ Q₂ → False := fun {s} h3 h4 ↦ by
    obtain ⟨w, hw⟩ := hG.nonempty_ends s
    exact disjoint_left.1 hQ (h3 hw) (h4 hw)
  have ha₁ : ∀ {s}, s ∈ activeSites T R C₁ → ends s ⊆ Q₁ := fun hs ↦
    (ends_subset_of_mem_activeSites hs).trans h₁
  have ha₂ : ∀ {s}, s ∈ activeSites T R C₂ → ends s ⊆ Q₂ := fun hs ↦
    (ends_subset_of_mem_activeSites hs).trans h₂
  -- the regions
  have hY : cellRegion ends Lk T R (Q₁ ∪ Q₂) (C₁ ∪ C₂) =
      cellRegion ends Lk T R Q₁ C₁ ∪ cellRegion ends Lk T R Q₂ C₂ := by
    ext s
    rw [mem_union, cellRegion, cellRegion, cellRegion, mem_filter, mem_filter, mem_filter,
      activeSites_union, mem_union]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hsL : s ∈ Lk
      · rcases h4 hsL with h5 | h5
        · exact Or.inl ⟨ha₁ h5, fun _ ↦ h5⟩
        · exact Or.inr ⟨ha₂ h5, fun _ ↦ h5⟩
      · obtain ⟨w, hw⟩ := hG.ends_matter s hsL
        rw [hw, singleton_subset_iff, mem_union] at h3
        simp only [hw, singleton_subset_iff]
        exact h3.imp (fun h ↦ ⟨h, fun h' ↦ absurd h' hsL⟩) fun h ↦ ⟨h, fun h' ↦ absurd h' hsL⟩
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact ⟨h3.trans subset_union_left, fun h ↦ Or.inl (h4 h)⟩
      · exact ⟨h3.trans subset_union_right, fun h ↦ Or.inr (h4 h)⟩
  have hYd : Disjoint (cellRegion ends Lk T R Q₁ C₁) (cellRegion ends Lk T R Q₂ C₂) :=
    disjoint_left.2 fun s hs hs' ↦ hboth (mem_filter.1 hs).2.1 (mem_filter.1 hs').2.1
  have hO₁ := hG.cellOp_mem hA h₁
  have hO₂ := hG.cellOp_mem hA h₂
  rw [cellWeight, cellWeight, cellWeight, ← hG.isTraceNet.regionTrace_mul r hYd hO₁ hO₂, hY]
  refine congrArg (regionTrace r _) ?_
  -- the factors
  have t₁ : C₁.toLeft.biUnion T ⊆ activeSites T R C₁ :=
    subset_union_left.trans subset_union_left
  have t₂ : C₂.toLeft.biUnion T ⊆ activeSites T R C₂ :=
    subset_union_left.trans subset_union_left
  have s₁ : C₁.toRight.toRight.biUnion R ⊆ activeSites T R C₁ :=
    subset_union_right.trans subset_union_left
  have s₂ : C₂.toRight.toRight.biUnion R ⊆ activeSites T R C₂ :=
    subset_union_right.trans subset_union_left
  have hact : Disjoint (activeSites T R C₁) (activeSites T R C₂) :=
    disjoint_left.2 fun s hs hs' ↦ hboth (ha₁ hs) (ha₂ hs')
  have hterm : Disjoint C₁.toLeft C₂.toLeft := disjoint_left.2 fun k hk hk' ↦ by
    obtain ⟨s, hs⟩ := hG.nonempty_term k
    exact disjoint_left.1 hact (t₁ (mem_biUnion.2 ⟨k, hk, hs⟩)) (t₂ (mem_biUnion.2 ⟨k, hk', hs⟩))
  have hsrc : Disjoint C₁.toRight.toRight C₂.toRight.toRight := disjoint_left.2 fun i hi hi' ↦ by
    obtain ⟨s, hs⟩ := hR0 i
    exact disjoint_left.1 hact (s₁ (mem_biUnion.2 ⟨i, hi, hs⟩)) (s₂ (mem_biUnion.2 ⟨i, hi', hs⟩))
  have f₁ : cellProduct gp hG.gauss_commute (Q₁ ∪ Q₂) (activeSites T R (C₁ ∪ C₂)) =
      cellProduct gp hG.gauss_commute Q₁ (activeSites T R C₁) *
        cellProduct gp hG.gauss_commute Q₂ (activeSites T R C₂) := by
    rw [cellProduct, noncommProd_union_of_disjoint hQ]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine noncommProd_congr rfl (fun w hw ↦ hG.gauss_congr w _ _ fun s _ hws ↦ ?_) _
      rw [activeSites_union, mem_union]
      exact ⟨fun h3 ↦ h3.resolve_right fun h4 ↦ disjoint_left.1 hQ hw (ha₂ h4 hws), Or.inl⟩
    · refine noncommProd_congr rfl (fun w hw ↦ hG.gauss_congr w _ _ fun s _ hws ↦ ?_) _
      rw [activeSites_union, mem_union]
      exact ⟨fun h3 ↦ h3.resolve_left fun h4 ↦ disjoint_left.1 hQ (ha₁ h4 hws) hw, Or.inr⟩
  have f₂ : localPart u h T β (C₁ ∪ C₂).toLeft =
      localPart u h T β C₁.toLeft * localPart u h T β C₂.toLeft := by
    rw [toLeft_union]
    exact localPart_union hG.diagonal_mem hG.term_mem hterm
      (disjoint_of_subset_left t₁ (disjoint_of_subset_right t₂ hact))
  have f₃ : sourceOp A (C₁ ∪ C₂).toRight.toRight =
      sourceOp A C₁.toRight.toRight * sourceOp A C₂.toRight.toRight := by
    rw [toRight_union, toRight_union]
    exact sourceOp_union hA hR hsrc
  have hcong : ∀ {C C' : Finset (K ⊕ (V ⊕ Fin 2))} {s : V}, s ∉ activeSites T R C' →
      ∀ x, polymerFactor r u β Lk T R (C ∪ C') s x = polymerFactor r u β Lk T R C s x :=
    fun {C C' s} hs x ↦ by
      have h3 : s ∉ C'.toLeft.biUnion T := fun h ↦
        hs ((subset_union_left.trans subset_union_left) h)
      have h4 : s ∉ C'.toRight.toRight.biUnion R := fun h ↦
        hs ((subset_union_right.trans subset_union_left) h)
      have h5 : s ∉ C'.toRight.toLeft := fun h ↦ hs (subset_union_right h)
      have e1 : s ∈ (C ∪ C').toLeft.biUnion T ↔ s ∈ C.toLeft.biUnion T := by
        rw [toLeft_union, union_biUnion, mem_union]
        exact or_iff_left h3
      have e2 : s ∈ (C ∪ C').toRight.toRight.biUnion R ↔ s ∈ C.toRight.toRight.biUnion R := by
        rw [toRight_union, toRight_union, union_biUnion, mem_union]
        exact or_iff_left h4
      have e3 : s ∈ (C ∪ C').toRight.toLeft ↔ s ∈ C.toRight.toLeft := by
        rw [toRight_union, toLeft_union, mem_union]
        exact or_iff_left h5
      simp only [polymerFactor, e1, e2, e3]
  set Y₁ := cellRegion ends Lk T R Q₁ C₁ with hY₁
  set Y₂ := cellRegion ends Lk T R Q₂ C₂ with hY₂
  have f₄ : siteDiagonal (fun s x ↦ if s ∈ Y₁ ∪ Y₂ then
        (polymerFactor r u β Lk T R (C₁ ∪ C₂) s x : ℂ) else 1) =
      siteDiagonal (fun s x ↦ if s ∈ Y₁ then (polymerFactor r u β Lk T R C₁ s x : ℂ) else 1) *
        siteDiagonal fun s x ↦ if s ∈ Y₂ then (polymerFactor r u β Lk T R C₂ s x : ℂ) else 1 := by
    rw [siteDiagonal_mul]
    refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
    by_cases h3 : s ∈ Y₁
    · have h4 : s ∉ Y₂ := disjoint_left.1 hYd h3
      rw [ite_eq_left (mem_union_left _ h3), ite_eq_left h3, ite_eq_right h4, mul_one,
        hcong fun h5 ↦ hboth (mem_filter.1 h3).2.1 (ha₂ h5)]
    · by_cases h4 : s ∈ Y₂
      · rw [ite_eq_left (mem_union_right _ h4), ite_eq_right h3, ite_eq_left h4, one_mul,
          union_comm C₁, hcong fun h5 ↦ hboth (ha₁ h5) (mem_filter.1 h4).2.1]
      · rw [ite_eq_right (by rw [mem_union, not_or]; exact ⟨h3, h4⟩), ite_eq_right h3,
          ite_eq_right h4, mul_one]
  rw [cellOp, hY, f₁, f₂, f₃, f₄, cellOp, cellOp]
  -- the second factors commute with the first ones
  have hP₂ := hG.cellProduct_mem h₂
  have hE₁ : localPart u h T β C₁.toLeft ∈ 𝔅.region Y₁ := 𝔅.mem_region_of_subset
    (t₁.trans (hG.heavySites_subset h₁)) (localPart_mem hG.diagonal_mem hG.term_mem _)
  have hE₂ : localPart u h T β C₂.toLeft ∈ 𝔅.region Y₂ := 𝔅.mem_region_of_subset
    (t₂.trans (hG.heavySites_subset h₂)) (localPart_mem hG.diagonal_mem hG.term_mem _)
  have hD₁ : siteDiagonal (fun s x ↦ if s ∈ Y₁ then
      (polymerFactor r u β Lk T R C₁ s x : ℂ) else 1) ∈ 𝔅.region Y₁ :=
    siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ ite_eq_right hs
  have hD₂ : siteDiagonal (fun s x ↦ if s ∈ Y₂ then
      (polymerFactor r u β Lk T R C₂ s x : ℂ) else 1) ∈ 𝔅.region Y₂ :=
    siteDiagonal_mem hG.diagonal_mem fun s hs x ↦ ite_eq_right hs
  have hS₁ : sourceOp A C₁.toRight.toRight ∈ 𝔅.region Y₁ := 𝔅.mem_region_of_subset
    (s₁.trans (hG.heavySites_subset h₁)) (sourceOp_mem hA _)
  set P₁ := cellProduct gp hG.gauss_commute Q₁ (activeSites T R C₁)
  set P₂ := cellProduct gp hG.gauss_commute Q₂ (activeSites T R C₂)
  set E₁ := localPart u h T β C₁.toLeft
  set E₂ := localPart u h T β C₂.toLeft
  set D₁ := siteDiagonal fun s x ↦ if s ∈ Y₁ then (polymerFactor r u β Lk T R C₁ s x : ℂ) else 1
  set D₂ := siteDiagonal fun s x ↦ if s ∈ Y₂ then (polymerFactor r u β Lk T R C₂ s x : ℂ) else 1
  set S₁ := sourceOp A C₁.toRight.toRight
  set S₂ := sourceOp A C₂.toRight.toRight
  have c := fun {a b : Matrix (∀ s, X s) (∀ s, X s) ℂ} (ha : a ∈ 𝔅.region Y₁)
    (hb : b ∈ 𝔅.region Y₂) ↦ (𝔅.commute_of_disjoint hYd ha hb).eq
  have c1 : E₁ * D₁ * S₁ * P₂ = P₂ * (E₁ * D₁ * S₁) :=
    c (mul_mem (mul_mem hE₁ hD₁) hS₁) hP₂
  have c2 : D₁ * S₁ * E₂ = E₂ * (D₁ * S₁) := c (mul_mem hD₁ hS₁) hE₂
  have c3 : S₁ * D₂ = D₂ * S₁ := c hS₁ hD₂
  calc P₁ * P₂ * (E₁ * E₂ * (D₁ * D₂) * (S₁ * S₂))
      = P₁ * P₂ * (E₁ * (E₂ * (D₁ * (D₂ * S₁) * S₂))) := by simp only [mul_assoc]
    _ = P₁ * P₂ * (E₁ * (E₂ * (D₁ * S₁) * (D₂ * S₂))) := by rw [← c3]; simp only [mul_assoc]
    _ = P₁ * (P₂ * (E₁ * D₁ * S₁)) * (E₂ * D₂ * S₂) := by rw [← c2]; simp only [mul_assoc]
    _ = _ := by rw [← c1]; simp only [mul_assoc]

end IsGaussSystem

end ManyBody

end
