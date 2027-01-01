/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ShortLoops
import LGTLean.Models.YangMills.LocalPair

/-!
# Local polynomials for every pair of charges

Take one short loop through each site. Disjoint loops carry two separate
charges. An overlap gives a short string between the sites. Thus when every
vertex has a short loop, a bound on the number of supporting links and on
the degree in each link is uniform in the separation of the charges.

This removes the disjointness assumption for the question in
arXiv:1701.06941, §4.2, lines 1757–1768.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}

/-- A Wilson line itself is an admissible polynomial. -/
theorem hasPairPolynomial_wilsonLine [Nonempty n] (p : Λ.Path x y) :
    HasPairPolynomial D Λ x y (fun e ↦ p.linkList.count e) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨fun a b ↦ (system Λ (noMatter V D)).wilsonLine p a b,
    fun _ _ ↦ .line _ _ _, ⟨i, i, ?_⟩, fun φ hφ g a b ↦ gauge_wilsonLine_apply Λ _ g p a b hφ⟩
  apply apply_pureVacuum_ne_zero_of_mul (F := fun u ↦ D (p.holonomy u) i i)
    (fun φ u ↦ evalConfig_wilsonLine Λ (noMatter V D) _ u p i i φ) (u := 1)
  simp [p.holonomy_one]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem count_zero_outside {p : Λ.Path x y} {e : E} (he : e ∉ p.links) :
    p.linkList.count e = 0 := by
  rw [p.links_eq_toFinset_linkList, List.mem_toFinset] at he
  exact List.count_eq_zero.mpr he

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- Each of the two loops has length at most `k`. A polynomial of degree at most
`r` on at most `2 k` links suffices, even if the loops meet. -/
theorem exists_hasPairPolynomial_of_shortLoops {r k : ℕ} (hr : 0 < r)
    (hf : HasLoopVector D r) (hk : Λ.HasShortLoops k) (x y : V) :
    ∃ (S : Finset E) (d : E → ℕ), HasPairPolynomial D Λ x y d ∧ S.card ≤ 2 * k ∧
      (∀ e ∉ S, d e = 0) ∧ (∀ e, d e ≤ r) := by
  obtain ⟨p, hp, hp₁, hp'⟩ := hk x
  obtain ⟨q, hq, hq₁, hq'⟩ := hk y
  by_cases hd : Disjoint p.links q.links
  · refine ⟨p.links ∪ q.links, _, hasPairPolynomial_of_hasLoopVector p q hD hU hf hp hq hp' hq'
      hd, ?_, ?_, loop_pair_degree_le p q hp' hq' hd r⟩
    · rw [Finset.card_union_of_disjoint hd, hp', hq']
      omega
    · intro e he
      simp only [Finset.mem_union, not_or] at he
      simp [count_zero_outside he.1, count_zero_outside he.2]
  · obtain ⟨t, ht, h⟩ := p.exists_short_path_of_shared_link q hd
    exact ⟨t.links, _, hasPairPolynomial_wilsonLine t, by omega,
      fun _ he ↦ count_zero_outside he, fun e ↦
        (List.nodup_iff_count_le_one.mp (Lattice.Path.nodup_linkList_of_card ht) e).trans hr⟩

end LGT.YangMills
