/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.IndependentHolonomies
import LGTLean.Models.YangMills.PairPolynomial
import LGTLean.Rep.LoopDual

/-!
# A static pair made from two separate loops

A polynomial carrying a vector charge on a based loop can be used at
two sites. Conjugate the second vector and multiply. The result transforms
as the two indices of an open Wilson line. On disjoint nonempty paths
without repeated links, the two holonomies can be prescribed independently,
so at least one component survives.

This is the local mechanism for the question of arXiv:1701.06941, §4.2,
lines 1757–1768. The argument works with any unitary matrix representation
admitting such a polynomial, with the charge in this representation.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}
variable {r : ℕ} (p : Λ.Path x x) (q : Λ.Path y y)

private theorem exists_wilsonDegree_pair (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {f g : G → ℂ}
    (hf : f ∈ loopPolynomials D r) (hg : g ∈ loopPolynomials D r) :
    ∃ A, (system Λ (noMatter V D)).WilsonDegree
        (fun e ↦ r * p.linkList.count e + r * q.linkList.count e) A ∧
      ∀ φ u, wave (A φ) u = f (p.holonomy u) * star (g (q.holonomy u)) * wave φ u := by
  obtain ⟨B, hB, h⟩ := exists_wilsonDegree_of_mem_loopPolynomials p hf
  obtain ⟨B', hB', h'⟩ :=
    exists_wilsonDegree_of_mem_loopPolynomials q.reverse (star_inv_mem_loopPolynomials hU hg)
  rw [q.linkList_reverse] at hB'
  simp only [List.count_reverse] at hB'
  refine ⟨_, hB.mul hB', fun φ u ↦ ?_⟩
  rw [mul_apply_eq_comp, h, h', Lattice.Path.holonomy_reverse, inv_inv, mul_assoc]

/-- Two local polynomials replace the connecting line, with the same degree
on each of their links as for a single loop. -/
theorem hasPairPolynomial_of_hasLoopVector [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hf : HasLoopVector D r) (hp : 0 < p.length) (hq : 0 < q.length)
    (hp' : p.links.card = p.length) (hq' : q.links.card = q.length)
    (hd : Disjoint p.links q.links) :
    HasPairPolynomial D Λ x y (fun e ↦ r * p.linkList.count e + r * q.linkList.count e) := by
  obtain ⟨f, hf, ⟨g, i, hi⟩, h⟩ := hf
  refine hasPairPolynomial_of_wave hD hU
    (F := fun a b u ↦ f a (p.holonomy u) * star (f b (q.holonomy u)))
    (fun a b ↦ exists_wilsonDegree_pair p q hU (hf a) (hf b)) ?_ ?_
  · obtain ⟨u, h1, h2⟩ := p.exists_holonomy_eq_pair q hp hq hp' hq' hd g g
    refine ⟨i, i, u, ?_⟩
    rw [h1, h2]
    exact mul_ne_zero hi (star_ne_zero.mpr hi)
  · intro k a b u
    rw [GroupElement.holonomy_gaugeAct, GroupElement.holonomy_gaugeAct]
    exact loopVector_pair_transform hU h _ _ _ _ _ _

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem loop_pair_degree_le (hp : p.links.card = p.length) (hq : q.links.card = q.length)
    (hd : Disjoint p.links q.links) (r : ℕ) (e : E) :
    r * p.linkList.count e + r * q.linkList.count e ≤ r := by
  have h1 := List.nodup_iff_count_le_one.mp (Lattice.Path.nodup_linkList_of_card hp) e
  have h2 := List.nodup_iff_count_le_one.mp (Lattice.Path.nodup_linkList_of_card hq) e
  rw [← Nat.mul_add]
  refine (Nat.mul_le_mul_left r ?_).trans (Nat.mul_one r).le
  by_cases he : e ∈ p.linkList
  · rw [p.links_eq_toFinset_linkList, q.links_eq_toFinset_linkList] at hd
    have hc := List.count_eq_zero_of_not_mem
      (show e ∉ q.linkList from fun h ↦ Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr h))
    rwa [hc, add_zero]
  · rwa [List.count_eq_zero.mpr he, zero_add]

end LGT.YangMills
