/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolygonCell
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Linear independence of nearest neighbour valence bond states

A dimer covering of a finite graph defines the product of the singlets of its dimers. These states
are linearly independent if every edge of the graph belongs to a polygonal cell
(`ManyBody.ValenceBond.linearIndependent_ket`): a cycle of `n ≥ 3` sites whose only further
neighbours are different sites, at most one for each site of the cycle; some coincidences are
allowed. An edge that is contained in all coverings or in none needs no cell. The cells may have
different numbers of sites.

This is the consequence stated in arXiv:1101.1621v4 (`lin_independence_Sep15.tex`, lines 686–693)
for the lattices that can be covered by such cells, under the conjecture that is proved in
`LGTLean/Net/PolygonCell.lean`. The argument is the one of the source: a relation between the states
holds separately for the coverings that agree on a cell.

The file mentions no gauge theory and is to be moved to QICLean.

## Main definitions

* `ManyBody.ValenceBond.Covering`: a dimer covering, as the map to the partner of a site.
* `ManyBody.ValenceBond.ket`: the product of its singlets.
* `ManyBody.ValenceBond.Cell`: a polygonal cell of a graph.

## Main results

* `ManyBody.ValenceBond.linearIndependent_ket`.
-/

open Finset

noncomputable section

namespace ManyBody.ValenceBond

open PolygonCell

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- **A dimer covering of a graph**: every site has a partner, which is a neighbour. -/
structure Covering where
  /-- The partner of a site. -/
  partner : V → V
  /-- The partner of the partner is the site. -/
  partner_partner : ∀ v, partner (partner v) = v
  /-- The partner is a neighbour. -/
  adj : ∀ v, G.Adj v (partner v)

namespace Covering

theorem ext' {D D' : Covering G} (h : ∀ v, D.partner v = D'.partner v) : D = D' := by
  cases D
  cases D'
  simp only [mk.injEq]
  exact funext h

instance [Finite V] : Finite (Covering G) :=
  Finite.of_injective Covering.partner fun _ _ h ↦ ext' (congrFun h)

instance [Finite V] : Fintype (Covering G) :=
  Fintype.ofFinite _

end Covering

variable [LinearOrder V]

/-- **The valence bond state of a dimer covering**, as a function of the spins, not normalized: the
product of the singlets of its dimers, each oriented from the smaller site to the larger one. -/
def ket [Fintype V] (D : Covering G) (σ : V → Bool) : ℂ :=
  ∏ v with v < D.partner v, singlet (σ v) (σ (D.partner v))

theorem ket_ne_zero [Fintype V] (D : Covering G) : ket D ≠ 0 := by
  intro h
  have h1 := congrFun h fun v ↦ decide (v < D.partner v)
  refine prod_ne_zero_iff.mpr (fun v hv ↦ ?_) h1
  have hv := (mem_filter.mp hv).2
  simp [D.partner_partner, hv, hv.le, singlet]

/-- **A polygonal cell of a graph** `H`: a cycle of `n ≥ 3` sites without chords, each of which has
at most one more neighbour, its outer site. For every edge of the cycle one of the ends has an outer
site that no site off the edge shares. In the source every site of the cycle has an outer one, and
these are all different. A site of the cycle without a further neighbour is given an arbitrary outer
site, for instance itself. -/
structure Cell (H : SimpleGraph V) where
  /-- The number of inner sites. -/
  n : ℕ
  three_le : 3 ≤ n
  /-- The inner sites. -/
  inner : ZMod n → V
  /-- The outer sites. -/
  outer : ZMod n → V
  inner_injective : Function.Injective inner
  /-- The inner sites form a cycle. -/
  adj_succ : ∀ i, H.Adj (inner i) (inner (i + 1))
  separated : ∀ p, (∀ i, i ≠ p → i ≠ p + 1 → outer i ≠ outer p) ∨
    ∀ i, i ≠ p → i ≠ p + 1 → outer i ≠ outer (p + 1)
  /-- The neighbours of an inner site. -/
  eq_of_adj : ∀ i v, H.Adj (inner i) v →
    v = inner (i + 1) ∨ v = inner (i - 1) ∨ v = outer i ∧ ∀ j, v ≠ inner j

/-- The product over the dimers changes by a sign if some of them are oriented in another way. -/
theorem ket_eq_prod [Fintype V] (D : Covering G) (S : Finset V)
    (hS : ∀ v, v ∈ S ↔ D.partner v ∉ S) (σ : V → Bool) :
    ket D σ = (∏ v ∈ S, if v < D.partner v then 1 else -1) *
      ∏ v ∈ S, singlet (σ v) (σ (D.partner v)) := by
  rw [ket, ← prod_mul_distrib]
  have h0 (v : V) : v < D.partner v ↔ ¬ D.partner v < v :=
    ⟨fun h ↦ h.asymm, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (D.adj v).ne⟩
  refine prod_nbij' (fun v ↦ if v ∈ S then v else D.partner v)
    (fun v ↦ if v < D.partner v then v else D.partner v) ?_ ?_ ?_ ?_ ?_
  · intro v _
    by_cases h : v ∈ S
    · simp [h]
    · simpa [h] using not_not.mp fun h' ↦ h ((hS v).mpr h')
  · intro v _
    by_cases h : v < D.partner v
    · simp [h]
    · simpa [h, D.partner_partner] using not_not.mp fun h' ↦ h ((h0 v).mpr h')
  · intro v hv
    have hv := (mem_filter.mp hv).2
    by_cases h : v ∈ S
    · simp [h, hv]
    · simp [h, D.partner_partner, hv.not_gt]
  · intro v hv
    by_cases h : v < D.partner v
    · simp [h, hv]
    · simp [h, (hS v).mp hv, D.partner_partner]
  · intro v hv
    have hv := (mem_filter.mp hv).2
    by_cases h : v ∈ S
    · simp [h, hv]
    · simp [h, D.partner_partner, hv.not_gt, singlet_swap (σ v)]

namespace Cell

variable {H : SimpleGraph V} (C : Cell H)

instance : NeZero C.n :=
  ⟨by have := C.three_le; omega⟩

/-- The matching of the cycle that a covering defines. -/
def matching (D : Covering G) : Finset (ZMod C.n) :=
  univ.filter fun i ↦ D.partner (C.inner i) = C.inner (i + 1)

variable {C} {D : Covering G}

theorem mem_matching {i : ZMod C.n} :
    i ∈ C.matching D ↔ D.partner (C.inner i) = C.inner (i + 1) := by
  simp [matching]

theorem partner_of_sub_one_mem {i : ZMod C.n} (h : i - 1 ∈ C.matching D) :
    D.partner (C.inner i) = C.inner (i - 1) := by
  rw [mem_matching, sub_add_cancel] at h
  rw [← h, D.partner_partner]

theorem isMatching_matching : IsMatching (C.matching D) := by
  intro i hi h
  have h1 := partner_of_sub_one_mem (C := C) (D := D) (i := i + 1) (by simpa using hi)
  rw [mem_matching.mp h, add_sub_cancel_right] at h1
  exact add_one_add_one_ne C.three_le i (C.inner_injective h1)

variable (C D) in
/-- The covering uses edges of the graph `H` at the inner sites. -/
def IsCompatible : Prop :=
  ∀ i, H.Adj (C.inner i) (D.partner (C.inner i))

theorem partner_of_notMem (hD : C.IsCompatible D) {i : ZMod C.n} (h : i ∉ C.matching D)
    (h' : i - 1 ∉ C.matching D) :
    D.partner (C.inner i) = C.outer i ∧ ∀ j, D.partner (C.inner i) ≠ C.inner j := by
  rcases C.eq_of_adj i _ (hD i) with h1 | h1 | h1
  · exact absurd (mem_matching.mpr h1) h
  · refine absurd (mem_matching.mpr ?_) h'
    rw [← h1, D.partner_partner, sub_add_cancel]
  · exact h1

/-- Coverings with the same matching agree on the inner sites. -/
theorem partner_eq_of_matching_eq {D' : Covering G} (hD : C.IsCompatible D)
    (hD' : C.IsCompatible D') (h : C.matching D = C.matching D') (i : ZMod C.n) :
    D.partner (C.inner i) = D'.partner (C.inner i) := by
  by_cases h1 : i ∈ C.matching D
  · rw [mem_matching.mp h1, mem_matching.mp (h ▸ h1)]
  · by_cases h2 : i - 1 ∈ C.matching D
    · rw [partner_of_sub_one_mem h2, partner_of_sub_one_mem (h ▸ h2)]
    · rw [(partner_of_notMem hD h1 h2).1, (partner_of_notMem hD' (h ▸ h1) (h ▸ h2)).1]

variable (C) in
/-- The spins with given values on the inner sites. -/
def glue (ρ : V → Bool) (s : ZMod C.n → Bool) (v : V) : Bool :=
  open Classical in if h : ∃ i, v = C.inner i then s h.choose else ρ v

theorem glue_inner (ρ : V → Bool) (s : ZMod C.n → Bool) (i : ZMod C.n) :
    C.glue ρ s (C.inner i) = s i := by
  have h : ∃ j, C.inner i = C.inner j := ⟨i, rfl⟩
  rw [glue, dite_eq_left h, ← C.inner_injective h.choose_spec]

theorem glue_of_ne (ρ : V → Bool) (s : ZMod C.n → Bool) {v : V} (h : ∀ i, v ≠ C.inner i) :
    C.glue ρ s v = ρ v := by
  rw [glue, dite_eq_right (by simpa using h)]

variable (C D)

/-- The inner sites at which the dimers of the cell begin. -/
def starts : Finset (ZMod C.n) :=
  univ.filter fun i ↦ i ∈ C.matching D ∨ i - 1 ∉ C.matching D

variable {C D} in
theorem mem_starts {i : ZMod C.n} :
    i ∈ C.starts D ↔ i ∈ C.matching D ∨ i - 1 ∉ C.matching D := by
  simp [starts]

variable [Fintype V]

/-- One end of every dimer without inner sites. -/
def others : Finset V :=
  univ.filter fun v ↦ (∀ i, v ≠ C.inner i) ∧ (∀ i, D.partner v ≠ C.inner i) ∧ v < D.partner v

/-- The product of the singlets without inner sites. -/
def rest (σ : V → Bool) : ℂ :=
  ∏ v ∈ C.others D, singlet (σ v) (σ (D.partner v))

/-- The sign from the orientation of the dimers. -/
def sign : ℂ :=
  ∏ v ∈ (C.starts D).image C.inner ∪ C.others D, if v < D.partner v then 1 else -1

variable {C D}

theorem inner_mem_iff {i : ZMod C.n} :
    C.inner i ∈ (C.starts D).image C.inner ∪ C.others D ↔ i ∈ C.starts D := by
  simp only [mem_union, mem_image, C.inner_injective.eq_iff, exists_eq_right, others, mem_filter]
  refine ⟨fun h ↦ h.resolve_right fun h' ↦ h'.2.1 i rfl, Or.inl⟩

theorem inner_transversal (hD : C.IsCompatible D) (i : ZMod C.n) :
    C.inner i ∈ (C.starts D).image C.inner ∪ C.others D ↔
      D.partner (C.inner i) ∉ (C.starts D).image C.inner ∪ C.others D := by
  rw [inner_mem_iff, mem_starts]
  by_cases h1 : i ∈ C.matching D
  · have h2 := isMatching_matching i h1
    rw [mem_matching.mp h1, inner_mem_iff, mem_starts]
    simp [h1, h2]
  · by_cases h2 : i - 1 ∈ C.matching D
    · rw [partner_of_sub_one_mem h2, inner_mem_iff, mem_starts]
      simp [h1, h2]
    · have h4 := (partner_of_notMem hD h1 h2).2
      have h3 := D.partner_partner (C.inner i)
      simp only [h1, h2, not_false_eq_true, or_true, true_iff, mem_union, mem_image, others,
        mem_filter, not_or, not_exists, not_and]
      exact ⟨fun j _ h ↦ h4 j h.symm, fun _ _ h ↦ absurd h3 (h i)⟩

theorem ket_eq (hD : C.IsCompatible D) (σ : V → Bool) :
    ket D σ = C.sign D *
      (amplitude (C.matching D) (σ ∘ C.inner) (σ ∘ C.outer) * C.rest D σ) := by
  rw [ket_eq_prod D ((C.starts D).image C.inner ∪ C.others D), sign]
  · congr 1
    rw [prod_union, rest, prod_image C.inner_injective.injOn]
    · congr 1
      rw [starts, prod_filter, amplitude]
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases h1 : i ∈ C.matching D
      · simp [h1, mem_matching.mp h1]
      · by_cases h2 : i - 1 ∈ C.matching D
        · simp [h1, h2]
        · simp [h1, h2, (partner_of_notMem hD h1 h2).1]
    · rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hv').2.1 i rfl
  · intro v
    by_cases h1 : ∃ i, v = C.inner i
    · obtain ⟨i, rfl⟩ := h1
      exact inner_transversal hD i
    · by_cases h2 : ∃ i, D.partner v = C.inner i
      · obtain ⟨i, hi⟩ := h2
        have h3 := inner_transversal hD i
        rw [← hi, D.partner_partner] at h3
        tauto
      · push Not at h1 h2
        have h3 (w : V) (hw : ∀ i, w ≠ C.inner i) (hw' : ∀ i, D.partner w ≠ C.inner i) :
            w ∈ (C.starts D).image C.inner ∪ C.others D ↔ w < D.partner w := by
          simp only [mem_union, mem_image, others, mem_filter, mem_univ, true_and]
          refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hw, hw', h⟩⟩
          rcases h with ⟨i, _, h⟩ | h
          · exact absurd h.symm (hw i)
          · exact h.2.2
        rw [h3 v h1 h2, h3 _ h2 (by simpa [D.partner_partner] using h1), D.partner_partner]
        exact ⟨fun h ↦ h.asymm, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (D.adj v).ne⟩

/-- The other singlets depend neither on the inner spins nor on the outer ones covered by the
cell. -/
theorem rest_congr (hD : C.IsCompatible D) {σ σ' : V → Bool} (h : ∀ v, (∀ i, v ≠ C.inner i) →
    (∀ i, i ∉ C.matching D → i - 1 ∉ C.matching D → C.outer i ≠ v) → σ v = σ' v) :
    C.rest D σ = C.rest D σ' := by
  refine prod_congr rfl fun v hv ↦ ?_
  obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hv
  have key (w : V) (hw : ∀ i, w ≠ C.inner i) (hw' : ∀ i, D.partner w ≠ C.inner i) :
      σ w = σ' w := by
    refine h w hw fun i h3 h4 hi ↦ hw' i ?_
    rw [← hi, ← (partner_of_notMem hD h3 h4).1, D.partner_partner]
  rw [key v h1 h2, key _ h2 (by simpa [D.partner_partner] using h1)]

theorem ket_glue (hD : C.IsCompatible D) (ρ : V → Bool) (s : ZMod C.n → Bool) :
    ket D (C.glue ρ s) = amplitude (C.matching D) s (ρ ∘ C.outer) * (C.sign D * C.rest D ρ) := by
  have h4 : amplitude (C.matching D) s (C.glue ρ s ∘ C.outer) =
      amplitude (C.matching D) s (ρ ∘ C.outer) := by
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases h1 : i ∈ C.matching D
    · simp [h1]
    · by_cases h2 : i - 1 ∈ C.matching D
      · simp [h1, h2]
      · obtain ⟨h3, h3'⟩ := partner_of_notMem hD h1 h2
        rw [h3] at h3'
        simp [h1, h2, glue_of_ne ρ s h3']
  rw [ket_eq hD, show C.glue ρ s ∘ C.inner = s from funext (glue_inner ρ s), h4,
    rest_congr hD (σ := C.glue ρ s) (σ' := ρ) fun v hv _ ↦ glue_of_ne ρ s hv]
  ring

open Classical in
/-- **A relation between valence bond states holds separately for the coverings that agree on a
cell.** -/
theorem sum_filter_eq_zero (C : Cell H) (c : Covering G → ℂ)
    (hc : ∀ D, c D ≠ 0 → C.IsCompatible D) (h : ∑ D, c D • ket D = 0)
    (M : Finset (ZMod C.n)) (hM : IsMatching M) :
    ∑ D with C.matching D = M, c D • ket D = 0 := by
  set ω : {M : Finset (ZMod C.n) // IsMatching M} → (V → Bool) → ℂ := fun M ρ ↦
    ∑ D with C.matching D = M.val, c D * (C.sign D * C.rest D ρ) with hω
  have h1 : ω = 0 := by
    refine eq_zero_of_sum_eq_zero C.three_le C.outer C.separated ω (fun M τ τ' hτ ↦ ?_)
      fun s τ ↦ ?_
    · refine sum_congr rfl fun D hD ↦ ?_
      obtain hD := (mem_filter.mp hD).2
      by_cases h2 : c D = 0
      · simp [h2]
      · rw [rest_congr (hc D h2) fun v _ hv' ↦ hτ v (hD ▸ hv')]
    · have h2 := congrFun h (C.glue τ s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      rw [← h2, ← sum_fiberwise_of_maps_to (s := univ)
        (t := (univ : Finset {M : Finset (ZMod C.n) // IsMatching M}))
        (g := fun D ↦ ⟨C.matching D, isMatching_matching⟩) fun _ _ ↦ mem_univ _]
      refine sum_congr rfl fun M _ ↦ ?_
      rw [hω, mul_sum]
      simp only [Subtype.ext_iff]
      refine sum_congr rfl fun D hD ↦ ?_
      obtain hD := (mem_filter.mp hD).2
      by_cases h3 : c D = 0
      · simp [h3]
      · rw [ket_glue (hc D h3), hD]
        ring
  funext ρ
  have h2 := congrFun (congrFun h1 ⟨M, hM⟩) ρ
  have h3 : C.glue ρ (ρ ∘ C.inner) = ρ := by
    funext v
    by_cases h3 : ∃ i, v = C.inner i
    · obtain ⟨i, rfl⟩ := h3
      rw [glue_inner, Function.comp_apply]
    · exact glue_of_ne ρ _ (by simpa using h3)
  simp only [hω, Pi.zero_apply] at h2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  calc _ = amplitude M (ρ ∘ C.inner) (ρ ∘ C.outer) *
        ∑ D with C.matching D = M, c D * (C.sign D * C.rest D ρ) := by
        rw [mul_sum]
        refine sum_congr rfl fun D hD ↦ ?_
        by_cases h4 : c D = 0
        · simp [h4]
        · have h5 := ket_glue (hc D h4) ρ (ρ ∘ C.inner)
          rw [h3, (mem_filter.mp hD).2] at h5
          rw [h5]
          ring
    _ = 0 := by rw [h2, mul_zero]

end Cell

open Classical in
/-- **Linear independence of the nearest neighbour valence bond states** of a finite graph every
edge of which has an end among the inner sites of a polygonal cell, that is, belongs to such a cell,
or belongs to all coverings if it belongs to one of them.
See arXiv:1101.1621v4, lines 691–693 of the source. -/
theorem linearIndependent_ket [Fintype V]
    (hG : ∀ v w, G.Adj v w → (∃ (C : Cell G) (i : ZMod C.n), v = C.inner i ∨ w = C.inner i) ∨
      ∀ D D' : Covering G, D.partner v = w → D'.partner v = w) :
    LinearIndependent ℂ (ket (G := G)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc D₀
  -- keep only the coverings that agree with `D₀` at the inner sites in `A`
  have key (A : Finset V) : ∃ c' : Covering G → ℂ, ∑ D, c' D • ket D = 0 ∧ c' D₀ = c D₀ ∧
      ∀ D, c' D ≠ 0 → ∀ v ∈ A, (∃ (C : Cell G) (i : ZMod C.n), v = C.inner i) →
        D.partner v = D₀.partner v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨c, hc, rfl, by simp⟩
    | insert v A _ ih =>
      obtain ⟨c', h1, h2, h3⟩ := ih
      by_cases hv : ∃ (C : Cell G) (i : ZMod C.n), v = C.inner i
      · obtain ⟨C, i, rfl⟩ := hv
        refine ⟨fun D ↦ if C.matching D = C.matching D₀ then c' D else 0, ?_, by simp [h2],
          fun D hD w hw hw' ↦ ?_⟩
        · rw [← C.sum_filter_eq_zero c' (fun D _ i ↦ D.adj _) h1 _
            (Cell.isMatching_matching (D := D₀)), sum_filter]
          refine sum_congr rfl fun D _ ↦ ?_
          by_cases h4 : C.matching D = C.matching D₀ <;> simp [h4]
        · have h4 : C.matching D = C.matching D₀ := by
            by_contra h4
            simp [h4] at hD
          simp only [h4, ite_true] at hD
          rcases mem_insert.mp hw with rfl | hw
          · exact Cell.partner_eq_of_matching_eq (fun _ ↦ D.adj _) (fun _ ↦ D₀.adj _) h4 i
          · exact h3 D hD w hw hw'
      · refine ⟨c', h1, h2, fun D hD w hw hw' ↦ ?_⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact absurd hw' hv
        · exact h3 D hD w hw hw'
  obtain ⟨c', h1, h2, h3⟩ := key univ
  have h4 (D : Covering G) (hD : c' D ≠ 0) : D = D₀ := by
    refine Covering.ext' fun v ↦ ?_
    obtain ⟨C, i, h | h⟩ | h := hG v _ (D.adj v)
    · exact h3 D hD v (mem_univ _) ⟨C, i, h⟩
    · have h5 := h3 D hD _ (mem_univ (D.partner v)) ⟨C, i, h⟩
      rw [D.partner_partner] at h5
      nth_rewrite 2 [h5]
      rw [D₀.partner_partner]
    · exact (h D D₀ rfl).symm
  rw [sum_eq_single D₀ (fun D _ hD ↦ by
    rw [not_not.mp fun h ↦ hD (h4 D h), zero_smul]) (by simp), h2] at h1
  exact (smul_eq_zero.mp h1).resolve_right (ket_ne_zero D₀)

end ManyBody.ValenceBond
