/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ThermalState.Constraint
import QICLean.ManyBody.Dynamics.GraphGrowth

/-!
# Restricted thermal states on graphs of bounded degree

The theorem of `LGTLean/States/ThermalState/Constraint.lean` for an interaction of finite range on a
graph of bounded degree. Every term of the Hamiltonian has an anchor, a vertex of the graph, and
acts on sites at a distance of at most `r` from it. If at most `z` links meet, at most `u` sites sit
and at most `t` terms are anchored at a vertex, the terms have norm at most `J` and the sites
dimension at most `q`, and if the projection `P` is conserved by every term and a network of bond
dimension `b`, then for every `β ≥ 0` and `0 < ε ≤ 1` the thermal state
`P e^{-βH} / Tr (P e^{-βH})` is within `ε` in trace norm of a density matrix on the range of `P`
with a tensor network of bond dimension at most

`(C (1 + β) |V| / ε) ^ (C (1 + β))`,

where `C = C(z, u, t, r, q, J, b)` does not depend on the graph, on `β` or on `ε`
(`TNLean.Network.exists_isNetworkOperator_projected_gibbs_of_edist_le`). The regions of the terms
are the balls of radius `r` around the anchors, which are connected
(`TNLean.Network.connected_induce_graphBall`) and have at most `(z + 1) ^ r` vertices.

The sources are those of `LGTLean/States/ThermalState/Constraint.lean`: the cluster expansion of
M. B. Hastings, arXiv:cond-mat/0508554, and, for the scaling without a constraint, A. Molnar,
N. Schuch, F. Verstraete and J. I. Cirac, arXiv:1406.2973. The statements mention no gauge theory;
the file moves to TNLean.
-/

open Finset Matrix SimpleGraph ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace TNLean.Network

/-! ### Balls of a graph -/

section Ball

variable {V E I κ : Type*} [Fintype V]

/-- **The balls of a graph are connected.** -/
theorem connected_induce_graphBall (G : SimpleGraph V) (a : V) (r : ℕ) :
    (G.induce (graphBall G a r : Set V)).Connected := by
  classical
  refine induce_connected_of_patches a (mem_coe.2 (mem_graphBall.2 (by simp))) fun {v} hv ↦ ?_
  have h1 := mem_graphBall.1 (mem_coe.1 hv)
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) h1)
  refine ⟨{w | w ∈ p.support}, fun w hw ↦ mem_coe.2 (mem_graphBall.2 ?_), p.start_mem_support,
    p.end_mem_support, p.connected_induce_support.preconnected _ _⟩
  refine ((edist_le (p.takeUntil w hw)).trans ?_).trans (hp.trans_le h1)
  exact_mod_cast p.length_takeUntil_le_length hw

/-- The centres of two balls of radius `r` that meet have distance at most `2 r`. -/
theorem mem_graphBall_two_mul {G : SimpleGraph V} {a b v : V} {r : ℕ} (ha : v ∈ graphBall G a r)
    (hb : v ∈ graphBall G b r) : b ∈ graphBall G a (2 * r) := by
  rw [mem_graphBall] at ha hb ⊢
  rw [edist_comm] at hb
  refine G.edist_triangle.trans ((add_le_add ha hb).trans_eq ?_)
  norm_cast
  rw [two_mul]

variable [DecidableEq V] [Fintype E] {tail head : E → V} {z : ℕ}

/-- The number of vertices of a ball on a graph with at most `z` links at every vertex. -/
theorem card_graphBall_linkGraph_le (hz : ∀ v, #{e | tail e = v ∨ head e = v} ≤ z) (a : V)
    (r : ℕ) : #(graphBall (linkGraph tail head) a r) ≤ (z + 1) ^ r := by
  classical
  refine card_graphBall_le _ z (fun v ↦ ?_) a r
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card (t := (univ.filter fun e ↦ tail e = v ∨ head e = v).image fun e ↦
    if tail e = v then head e else tail e) fun w hw ↦ ?_).trans (card_image_le.trans (hz v))
  obtain ⟨hne, e, he | he⟩ := linkGraph_adj.1 ((mem_neighborFinset _ _ _).1 hw)
  · exact mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ e, Or.inl he.1⟩, by rw [ite_eq_left he.1, he.2]⟩
  · refine mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ e, Or.inr he.2⟩, ?_⟩
    rw [ite_eq_right fun h ↦ hne (h.symm.trans he.1), he.1]

omit [Fintype V] in
/-- A set of vertices with at most `c` elements has at most `c m` indices over it, if every vertex
has at most `m`. -/
theorem card_filter_mem_le_mul {ι : Type*} [Fintype ι] (f : ι → V) {m c : ℕ}
    (hm : ∀ v, #{i | f i = v} ≤ m) {U : Finset V} (hU : #U ≤ c) : #{i | f i ∈ U} ≤ c * m := by
  classical
  refine (card_le_card (t := U.biUnion fun v ↦ {i | f i = v}) fun i hi ↦ ?_).trans
    ((card_biUnion_le_card_mul _ _ m fun v _ ↦ hm v).trans (Nat.mul_le_mul_right m hU))
  exact mem_biUnion.2 ⟨f i, (mem_filter.1 hi).2, mem_filter.2 ⟨mem_univ i, rfl⟩⟩

end Ball

/-! ### The theorem -/

/-- The constant of `TNLean.Network.exists_isNetworkOperator_projected_gibbs_of_edist_le`: it
depends on the numbers `z`, `u` and `t` of the links, the sites and the terms at a vertex, on the
range `r`, on the dimension `q` of a site, on the bound `J` of the terms and on the bond dimension
`b` of the projection. -/
def boundedDegreeConst (z u t r q : ℕ) (J b : ℝ) : ℝ :=
  thermalConst ((z + 1) ^ (2 * r) * t) q ((z + 1) ^ r * u) J b * (t + 1)

theorem one_le_thermalConst (Δ q s : ℕ) {J : ℝ} (hJ : 0 ≤ J) (b : ℝ) :
    1 ≤ thermalConst Δ q s J b := by
  have := le_max_right b 1
  unfold thermalConst
  exact this.trans (le_add_of_nonneg_left (by positivity))

theorem boundedDegreeConst_pos (z u t r q : ℕ) {J : ℝ} (hJ : 0 ≤ J) (b : ℝ) :
    0 < boundedDegreeConst z u t r q J b :=
  mul_pos (thermalConst_pos _ _ _ hJ b) (by positivity)

universe w

variable {V E I κ : Type*} {X : I → Type w} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
  [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype κ] [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {tail head : E → V} {pos : I → V} {T : κ → Finset I}
  {z u t r q : ℕ}

/-- **Restricted thermal states on graphs of bounded degree are tensor networks of polynomial bond
dimension.** On a graph with at most `z` links at every vertex let at most `u` sites sit at every
vertex, each of dimension at most `q`. Let the terms of the Hamiltonian be Hermitian with norm at
most `J ≥ 0`, let the term `k` act on sites at a distance of at most `r` from the vertex `a k`, and
let at most `t` terms have the same `a k`. Let the projection `P ≠ 0` commute with every term and be
a network of bond dimension `b`. For every inverse temperature `β ≥ 0` and `0 < ε ≤ 1` there is a
density matrix `σ` on the range of `P` within `ε` of `P e^{-βH} / Tr (P e^{-βH})` in trace norm,
which is a tensor network of bond dimension at most `(C (1 + β) |V| / ε) ^ (C (1 + β))`, where
`C = TNLean.Network.boundedDegreeConst z u t r q J b` does not depend on the size of the graph, on
`β` or on `ε`. The state `σ` commutes with every operator that commutes with `P` and with the
terms. -/
theorem exists_isNetworkOperator_projected_gibbs_of_edist_le (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    (hz : ∀ v, #{e | tail e = v ∨ head e = v} ≤ z) (hu : ∀ v, #{i | pos i = v} ≤ u) (a : κ → V)
    (ht : ∀ v, #{k | a k = v} ≤ t)
    (hT : ∀ k, ∀ i ∈ T k, (linkGraph tail head).edist (a k) (pos i) ≤ r)
    (hq0 : 1 ≤ q) (hq : ∀ i, Fintype.card (X i) ≤ q)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsOrthogonalProjection P) (hP0 : P ≠ 0)
    (hcomm : ∀ k, Commute P (Φ.term k)) {b : ℝ} (hb : IsNetworkOperator tail head pos b P)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ σ : Matrix (Config X) (Config X) ℂ,
      IsNetworkOperator tail head pos
        ((boundedDegreeConst z u t r q J b * (1 + β) * Fintype.card V / ε) ^
          (boundedDegreeConst z u t r q J b * (1 + β))) σ ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ P * σ = σ ∧ σ * P = σ ∧
      (∀ O, Commute O P → (∀ k, Commute O (Φ.term k)) → Commute O σ) ∧
      rectangularTraceNorm (σ - projectedGibbsState P Φ.hamiltonian β) ≤ ε := by
  classical
  have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hN1 : (1 : ℝ) ≤ Fintype.card V * (t + 1) := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hN : (Fintype.card κ : ℝ) ≤ Fintype.card V * (t + 1) := by
    have h1 := card_filter_mem_le_mul a ht (U := univ) le_rfl
    simp only [mem_univ, filter_true] at h1
    have h2 : (Fintype.card κ : ℝ) ≤ Fintype.card V * t := by exact_mod_cast h1
    linarith
  have hΔ (k : κ) : (overlapGraph fun k ↦ graphBall (linkGraph tail head) (a k) r).degree k ≤
      (z + 1) ^ (2 * r) * t := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun k' hk' ↦ ?_).trans (card_filter_mem_le_mul a ht
      (card_graphBall_linkGraph_le hz (a k) (2 * r)))
    obtain ⟨-, v, hv⟩ := overlapGraph_adj.1 ((mem_neighborFinset _ _ _).1 hk')
    exact mem_filter.2 ⟨mem_univ k', mem_graphBall_two_mul (mem_inter.1 hv).1 (mem_inter.1 hv).2⟩
  obtain ⟨σ, h1, h2⟩ := exists_isNetworkOperator_projected_gibbs_rpow
    (reg := fun k ↦ graphBall (linkGraph tail head) (a k) r) Φ hΦ hJ0 hJ
    (fun k i hi ↦ mem_graphBall.2 (hT k i hi)) (fun k ↦ connected_induce_graphBall _ (a k) r) hΔ hq0
    hq (fun k ↦ card_filter_mem_le_mul pos hu (card_graphBall_linkGraph_le hz (a k) r)) hN1 hN hP
    hP0 hcomm hb hβ hε hε1
  refine ⟨σ, h1.mono ?_, h2⟩
  -- the constant
  rw [boundedDegreeConst]
  set c := thermalConst ((z + 1) ^ (2 * r) * t) q ((z + 1) ^ r * u) J b
  have hc : 1 ≤ c := one_le_thermalConst _ _ _ hJ0 b
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : c * (1 + β) * (Fintype.card V * (t + 1)) / ε =
      c * (t + 1) * (1 + β) * Fintype.card V / ε := by ring
  rw [h3]
  refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
  · rw [le_div_iff₀ hε, one_mul]
    have h4 : 1 ≤ c * (t + 1) := by nlinarith
    have h5 : 1 ≤ c * (t + 1) * (1 + β) := by nlinarith
    have h6 : 1 ≤ c * (t + 1) * (1 + β) * Fintype.card V := by nlinarith
    exact hε1.trans h6
  · have : 0 ≤ c * (1 + β) := by positivity
    nlinarith

end TNLean.Network
