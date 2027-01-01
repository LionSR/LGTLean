/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ThermalState.NetworkOperator
import QICLean.Algebra.Combinatorics.ConnectedSetCount
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.ProductForm
import QICLean.ManyBody.Sites.CutMatrix

/-!
# The truncated cluster expansion is a tensor network on the graph of the lattice

Let `H = Σ_k h_k` be a Hamiltonian whose terms act on connected regions of a finite graph. The
truncated cluster expansion `ρ_l(β)` of M. B. Hastings, arXiv:cond-mat/0508554, retains from the
power series of `e^{-βH}` the words whose clusters, that is the connected components of the set of
their letters, are not large. Here a cluster is large if it has more than `l` terms.

**Theorem** (`TNLean.Network.isNetworkOperator_truncatedExp`). `ρ_l(β)` is a tensor network on the
links of the graph itself, and its bond dimension is at most `K ^ l`, where `K` depends on the
numbers of neighbours of the terms and on the dimensions of the regions only.

**The network.** `ρ_l(β) = Σ_A Π_C E_C` is a sum over the sets `A` of terms without large clusters
of the product over the clusters `C` of `A`, and distinct clusters act on disjoint regions
(`ManyBody.ClusterExpansion.truncatedExp_eq_sum_noncommProd_clusters_overlapGraph`). The state of a
vertex is the cluster on whose region it lies, together with the rows and columns of all the sites
of this region, or "no cluster". The two ends of a link in the region of a cluster have to agree on
the cluster and on its rows and columns. As the region of a cluster is connected, this condition
propagates through the region, one vertex of which carries the matrix element of `E_C`. The labels
of a link are the connected sets of at most `l` terms whose region contains the first end of the
link, with their rows and columns.

**Sources.** Hastings groups the sites of a neighbourhood of radius `l` and obtains a bond dimension
which is the exponential of a power of `l`. That a truncation by the number of the terms gives a
network on the lattice itself with bond dimension `exp(O(l))`, hence polynomial in the volume and in
the inverse of the error at a fixed temperature, is the observation of A. Molnar, N. Schuch,
F. Verstraete and J. I. Cirac, arXiv:1406.2973. The network constructed here, for an arbitrary graph
and arbitrary regions, and the bound of its bond dimension are the library's own. The statements
mention no gauge theory; the file moves to TNLean.
-/

open Finset Matrix SimpleGraph ManyBody ClusterExpansion TNLean.Network.DependentBondNetwork

noncomputable section

namespace TNLean.Network

universe u

variable {V E I κ : Type*} {X : I → Type u}

/-! ### Connected regions -/

/-- The graph on the vertices whose edges are the links, without their directions. -/
def linkGraph (tail head : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ ∃ e, tail e = u ∧ head e = v

theorem linkGraph_adj {tail head : E → V} {u v : V} : (linkGraph tail head).Adj u v ↔
    u ≠ v ∧ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := by
  rw [linkGraph, SimpleGraph.fromRel_adj, ← exists_or]

/-- A property that passes along the edges inside a connected set holds on the whole set if it holds
at one vertex. -/
theorem forall_mem_of_connected {G : SimpleGraph V} {S : Set V} (hS : (G.induce S).Connected)
    {P : V → Prop} {u : V} (hu : u ∈ S) (hP : P u)
    (h : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → P v → P w) : ∀ v ∈ S, P v := by
  have key (a b : S) (p : (G.induce S).Walk a b) : P a → P b := by
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (h _ (Subtype.prop _) _ (Subtype.prop _) hadj ha)
  exact fun v hv ↦ key ⟨u, hu⟩ ⟨v, hv⟩ (hS.preconnected _ _).some hP

variable [DecidableEq V]

/-- A property that passes along the links inside the regions holds on the whole region of a
connected set of terms if it holds at one vertex of it. -/
theorem forall_mem_biUnion_of_connected {G : SimpleGraph V} {reg : κ → Finset V} {C : Finset κ}
    (hC : ((overlapGraph reg).induce (C : Set κ)).Connected)
    (hreg : ∀ k ∈ C, (G.induce (reg k : Set V)).Connected) {P : V → Prop} {u : V}
    (hu : u ∈ C.biUnion reg) (hP : P u)
    (h : ∀ v ∈ C.biUnion reg, ∀ w ∈ C.biUnion reg, G.Adj v w → P v → P w) :
    ∀ v ∈ C.biUnion reg, P v := by
  have h1 (k : κ) (hk : k ∈ C) (v : V) (hv : v ∈ reg k) (hP : P v) : ∀ w ∈ reg k, P w :=
    forall_mem_of_connected (hreg k hk) hv hP fun a ha b hb ↦
      h a (mem_biUnion.2 ⟨k, hk, ha⟩) b (mem_biUnion.2 ⟨k, hk, hb⟩)
  obtain ⟨k₀, hk₀, hu₀⟩ := mem_biUnion.1 hu
  have h2 : ∀ k ∈ (C : Set κ), ∀ v ∈ reg k, P v :=
    forall_mem_of_connected (P := fun k ↦ ∀ v ∈ reg k, P v) hC hk₀ (h1 k₀ hk₀ u hu₀ hP)
      fun k _ k' hk' hadj hk ↦ by
        obtain ⟨v, hv⟩ := hadj.2
        exact h1 k' hk' v (mem_inter.1 hv).2 (hk v (mem_inter.1 hv).1)
  intro v hv
  obtain ⟨k, hk, hv⟩ := mem_biUnion.1 hv
  exact h2 k hk v hv

/-! ### The states of the vertices -/

variable [Fintype I]

/-- The sites over a set of vertices. -/
def sitesOver (pos : I → V) (U : Finset V) : Finset I :=
  univ.filter fun i ↦ pos i ∈ U

theorem mem_sitesOver {pos : I → V} {U : Finset V} {i : I} : i ∈ sitesOver pos U ↔ pos i ∈ U := by
  simp [sitesOver]

variable (pos : I → V) (reg : κ → Finset V) (X)

/-- The states of the vertices in the network of the cluster expansion: no cluster, or a cluster
together with the rows and the columns of the sites over its region. -/
abbrev ClusterState := Option (Σ C : Finset κ, RegionConfig X (sitesOver pos (C.biUnion reg)) ×
  RegionConfig X (sitesOver pos (C.biUnion reg)))

variable {X}

/-- The state of the vertices of the region of the cluster `C`, for the matrix element between `x`
and `y`. -/
def clusterLabel (x y : Config X) (C : Finset κ) : ClusterState X pos reg :=
  some ⟨C, fun i ↦ x i, fun i ↦ y i⟩

variable {pos reg}

/-- The label which a vertex in the state `σ` sends along a link between `u` and `v`: its state, if
both ends of the link lie in the region of its cluster. -/
def cutLabel (u v : V) (σ : ClusterState X pos reg) : ClusterState X pos reg :=
  σ.bind fun p ↦ if u ∈ p.1.biUnion reg ∧ v ∈ p.1.biUnion reg then some p else none

theorem cutLabel_eq_some {u v : V} {σ : ClusterState X pos reg} {p} :
    cutLabel u v σ = some p ↔ σ = some p ∧ u ∈ p.1.biUnion reg ∧ v ∈ p.1.biUnion reg := by
  cases σ with
  | none => simp [cutLabel]
  | some q =>
    simp only [cutLabel, Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl⟩

variable (pos) in
open Classical in
/-- The states of the vertices for a family `𝒮` of clusters with disjoint regions. -/
def familyState (𝒮 : Finset (Finset κ)) (x y : Config X) (v : V) : ClusterState X pos reg :=
  if h : ∃ C ∈ 𝒮, v ∈ C.biUnion reg then clusterLabel pos reg x y h.choose else none

theorem familyState_of_mem {𝒮 : Finset (Finset κ)} {x y : Config X}
    (h𝒮 : (𝒮 : Set (Finset κ)).PairwiseDisjoint (·.biUnion reg)) {C : Finset κ} (hC : C ∈ 𝒮) {v : V}
    (hv : v ∈ C.biUnion reg) :
    familyState (reg := reg) pos 𝒮 x y v = clusterLabel pos reg x y C := by
  have h : ∃ C ∈ 𝒮, v ∈ C.biUnion reg := ⟨C, hC, hv⟩
  rw [familyState, dite_eq_left h, h𝒮.elim_finset h.choose_spec.1 hC v h.choose_spec.2 hv]

theorem familyState_of_forall_notMem {𝒮 : Finset (Finset κ)} {x y : Config X} {v : V}
    (hv : ∀ C ∈ 𝒮, v ∉ C.biUnion reg) : familyState (reg := reg) pos 𝒮 x y v = none :=
  dite_eq_right fun ⟨C, hC, h⟩ ↦ hv C hC h

theorem exists_of_familyState_eq_some {𝒮 : Finset (Finset κ)} {x y : Config X} {v : V} {p}
    (h : familyState (reg := reg) pos 𝒮 x y v = some p) :
    p.1 ∈ 𝒮 ∧ v ∈ p.1.biUnion reg ∧ clusterLabel pos reg x y p.1 = some p := by
  rw [familyState] at h
  split_ifs at h with h1
  have h2 := Option.some.inj h
  subst h2
  exact ⟨h1.choose_spec.1, h1.choose_spec.2, rfl⟩

/-- The two ends of every link agree in the states of a family of clusters with disjoint
regions. -/
theorem cutLabel_familyState {𝒮 : Finset (Finset κ)} {x y : Config X}
    (h𝒮 : (𝒮 : Set (Finset κ)).PairwiseDisjoint (·.biUnion reg)) (u v : V) :
    cutLabel u v (familyState (reg := reg) pos 𝒮 x y u) =
      cutLabel u v (familyState (reg := reg) pos 𝒮 x y v) := by
  ext p
  simp only [cutLabel_eq_some]
  constructor
  · rintro ⟨h, hu, hv⟩
    obtain ⟨h1, -, h3⟩ := exists_of_familyState_eq_some h
    exact ⟨(familyState_of_mem h𝒮 h1 hv).trans h3, hu, hv⟩
  · rintro ⟨h, hu, hv⟩
    obtain ⟨h1, -, h3⟩ := exists_of_familyState_eq_some h
    exact ⟨(familyState_of_mem h𝒮 h1 hu).trans h3, hu, hv⟩

/-! ### The weights of the vertices -/

variable [∀ i, DecidableEq (X i)]

open Classical in
/-- The weight of the vertex `v` in the state `σ`. Without a cluster the rows and columns of the
sites at `v` agree. In the region of a cluster they are those of the state, and one vertex of the
region, `anchor C`, carries the matrix element `K C` of the operator of the cluster. -/
def clusterWeight (l : ℕ) (anchor : Finset κ → V)
    (K : (C : Finset κ) → Matrix (RegionConfig X (sitesOver pos (C.biUnion reg)))
      (RegionConfig X (sitesOver pos (C.biUnion reg))) ℂ) (v : V) (σ : ClusterState X pos reg)
    (p : SitesAt pos X v × SitesAt pos X v) : ℂ :=
  match σ with
  | none => if p.1 = p.2 then 1 else 0
  | some ⟨C, a, b⟩ =>
    if (#C ≤ l ∧ ((overlapGraph reg).induce (C : Set κ)).Connected ∧ v ∈ C.biUnion reg) ∧
        ∀ (i : {i // pos i = v}) (h : i.val ∈ sitesOver pos (C.biUnion reg)),
          a ⟨i, h⟩ = p.1 i ∧ b ⟨i, h⟩ = p.2 i then
      if v = anchor C then K C a b else 1
    else 0

section Weight

variable {l : ℕ} {anchor : Finset κ → V}
  {K : (C : Finset κ) → Matrix (RegionConfig X (sitesOver pos (C.biUnion reg)))
    (RegionConfig X (sitesOver pos (C.biUnion reg))) ℂ}

theorem clusterWeight_clusterLabel {C : Finset κ} (h1 : #C ≤ l)
    (h2 : ((overlapGraph reg).induce (C : Set κ)).Connected) {v : V} (h3 : v ∈ C.biUnion reg)
    (x y : Config X) : clusterWeight l anchor K v (clusterLabel pos reg x y C)
      (fun i ↦ x i, fun i ↦ y i) =
        if v = anchor C then K C (fun i ↦ x i) (fun i ↦ y i) else 1 :=
  ite_eq_left ⟨⟨h1, h2, h3⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem of_clusterWeight_ne_zero {C : Finset κ} {a b} {v : V}
    {p : SitesAt pos X v × SitesAt pos X v}
    (h : clusterWeight l anchor K v (some ⟨C, a, b⟩) p ≠ 0) :
    (#C ≤ l ∧ ((overlapGraph reg).induce (C : Set κ)).Connected ∧ v ∈ C.biUnion reg) ∧
        ∀ (i : {i // pos i = v}) (h : i.val ∈ sitesOver pos (C.biUnion reg)),
          a ⟨i, h⟩ = p.1 i ∧ b ⟨i, h⟩ = p.2 i :=
  by_contra fun h1 ↦ h (ite_eq_right h1)

end Weight

/-! ### The expansion as a sum over the states of the vertices -/

section Expansion

variable [DecidableEq I] [Fintype κ] [DecidableEq κ] [∀ i, Fintype (X i)]
  {T : κ → Finset I}

omit [Fintype κ] [DecidableEq κ] in
/-- Terms with disjoint regions commute. -/
theorem commute_of_not_adj_overlapGraph_region (Φ : Interaction X T)
    (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k) (j k : κ) (hjk : ¬ (overlapGraph reg).Adj j k) :
    Commute (Φ.term j) (Φ.term k) := by
  refine commute_of_not_adj_overlapGraph Φ j k fun h ↦ hjk ⟨h.1, ?_⟩
  obtain ⟨i, hi⟩ := h.2
  exact ⟨pos i, mem_inter.2 ⟨hT j i (mem_inter.1 hi).1, hT k i (mem_inter.1 hi).2⟩⟩

/-- **The matrix elements of `E_A`** for a set `A` of terms without large clusters, as a product of
weights of the vertices in the states of the family of the clusters of `A`. -/
theorem clusterOp_apply_eq_prod_clusterWeight [Fintype V] (Φ : Interaction X T)
    (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k) {β : ℝ} {l : ℕ} {anchor : Finset κ → V}
    (hanchor : ∀ C : Finset κ, (C.biUnion reg).Nonempty → anchor C ∈ C.biUnion reg)
    (hreg : ∀ k, (reg k).Nonempty)
    {K : (C : Finset κ) → Matrix (RegionConfig X (sitesOver pos (C.biUnion reg)))
      (RegionConfig X (sitesOver pos (C.biUnion reg))) ℂ}
    (hK : ∀ C, clusterOp Φ.term C β = place (sitesOver pos (C.biUnion reg)) (K C)) {A : Finset κ}
    (hA : NoLargeCluster (overlapGraph reg) (fun C ↦ l < #C) A) (x y : Config X) :
    clusterOp Φ.term A β x y = ∏ v, clusterWeight l anchor K v
      (familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y v)
      (fun i ↦ x i, fun i ↦ y i) := by
  have hd := pairwiseDisjoint_clusters (T := reg) A
  have hsub {C : Finset κ} : C ∈ clusters (overlapGraph reg) A ↔
    IsCluster (overlapGraph reg) A C := mem_clusters _
  have hcl (C : Finset κ) (hC : C ∈ clusters (overlapGraph reg) A) : #C ≤ l ∧
      ((overlapGraph reg).induce (C : Set κ)).Connected :=
    ⟨not_lt.1 (hA C (hsub.1 hC)), (hsub.1 hC).2.1⟩
  have hne (C : Finset κ) (hC : C ∈ clusters (overlapGraph reg) A) : (C.biUnion reg).Nonempty := by
    obtain ⟨⟨k, hk⟩⟩ := (hcl C hC).2.nonempty
    obtain ⟨v, hv⟩ := hreg k
    exact ⟨v, mem_biUnion.2 ⟨k, hk, hv⟩⟩
  -- the matrix element as a product over the clusters
  have h0 : clusterOp Φ.term A β x y =
      (∏ j ∈ ((clusters (overlapGraph reg) A).biUnion fun C ↦ sitesOver pos (C.biUnion reg))ᶜ,
        if x j = y j then 1 else 0) * ∏ C ∈ clusters (overlapGraph reg) A,
          clusterOp Φ.term C β x fun j ↦
            if j ∈ sitesOver pos (C.biUnion reg) then y j else x j := by
    rw [clusterOp_eq_noncommProd_clusters (overlapGraph reg)
      (commute_of_not_adj_overlapGraph_region Φ hT)]
    have h1 : ∀ C ∈ clusters (overlapGraph reg) A,
        clusterOp Φ.term C β ∈ supportedOperators X (sitesOver pos (C.biUnion reg)) := fun C _ ↦ by
      rw [hK]
      exact place_mem_supportedOperators _
    have h2 : (clusters (overlapGraph reg) A : Set (Finset κ)).PairwiseDisjoint
        fun C ↦ sitesOver pos (C.biUnion reg) := fun C hC C' hC' h ↦
      disjoint_left.2 fun i hi hi' ↦ disjoint_left.1 (hd hC hC' h) (mem_sitesOver.1 hi)
        (mem_sitesOver.1 hi')
    have h3 := ClusterExpansion.noncommProd_apply_of_pairwiseDisjoint (X := X)
      (fun C ↦ sitesOver pos (C.biUnion reg)) (fun C ↦ clusterOp Φ.term C β)
      (clusters (overlapGraph reg) A)
    exact h3 h1 h2 _ x y
  rw [h0]
  -- the product over the vertices is split into the regions of the clusters and the rest
  rw [← Finset.prod_mul_prod_compl ((clusters (overlapGraph reg) A).biUnion (·.biUnion reg)),
    mul_comm, Finset.prod_biUnion hd]
  congr 1
  · refine Finset.prod_congr rfl fun C hC ↦ ?_
    have h1 : ∀ v ∈ C.biUnion reg, clusterWeight l anchor K v
        (familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y v)
        (fun i ↦ x i, fun i ↦ y i) =
          if v = anchor C then K C (fun i ↦ x i) (fun i ↦ y i) else 1 := fun v hv ↦ by
      rw [familyState_of_mem hd hC hv,
        clusterWeight_clusterLabel (hcl C hC).1 (hcl C hC).2 hv]
    rw [Finset.prod_congr rfl h1, Finset.prod_ite_eq' , ite_eq_left (hanchor C (hne C hC)), hK,
      place_apply, ite_eq_left fun v hv ↦ (ite_eq_right hv).symm]
    congr 1
    funext i
    exact ite_eq_left i.property
  · have h1 : ∀ v ∈ ((clusters (overlapGraph reg) A).biUnion (·.biUnion reg))ᶜ,
        clusterWeight l anchor K v
          (familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y v)
          (fun i ↦ x i, fun i ↦ y i) =
            if ∀ i : {i // pos i = v}, x i = y i then 1 else 0 := fun v hv ↦ by
      rw [familyState_of_forall_notMem fun C hC h ↦ mem_compl.1 hv (mem_biUnion.2 ⟨C, hC, h⟩)]
      exact if_congr funext_iff rfl rfl
    have h2 : (∀ j ∈ ((clusters (overlapGraph reg) A).biUnion fun C ↦
        sitesOver pos (C.biUnion reg))ᶜ, x j = y j) ↔
        ∀ v ∈ ((clusters (overlapGraph reg) A).biUnion (·.biUnion reg))ᶜ,
          ∀ i : {i // pos i = v}, x i = y i := by
      refine ⟨fun h v hv i ↦ h i (mem_compl.2 fun hi ↦ mem_compl.1 hv ?_),
        fun h i hi ↦ h (pos i) (mem_compl.2 fun hv ↦ mem_compl.1 hi ?_) ⟨i, rfl⟩⟩
      · obtain ⟨C, hC, hi⟩ := mem_biUnion.1 hi
        exact mem_biUnion.2 ⟨C, hC, i.property ▸ mem_sitesOver.1 hi⟩
      · obtain ⟨C, hC, hv⟩ := mem_biUnion.1 hv
        exact mem_biUnion.2 ⟨C, hC, mem_sitesOver.2 hv⟩
    rw [Finset.prod_congr rfl h1, Finset.prod_boole, Finset.prod_boole]
    by_cases h : ∀ j ∈ ((clusters (overlapGraph reg) A).biUnion fun C ↦
        sitesOver pos (C.biUnion reg))ᶜ, x j = y j
    · rw [ite_eq_left h, ite_eq_left (h2.1 h)]
    · rw [ite_eq_right h, ite_eq_right (mt h2.2 h)]

variable {tail head : E → V}

omit [DecidableEq I] [∀ i, Fintype (X i)] in
/-- A configuration of the states of the vertices whose labels agree on all links and whose weights
are nonzero is that of the clusters of a set of terms without large clusters. -/
theorem exists_eq_familyState {l : ℕ} {anchor : Finset κ → V}
    (hreg : ∀ k, ((linkGraph tail head).induce (reg k : Set V)).Connected)
    {K : (C : Finset κ) → Matrix (RegionConfig X (sitesOver pos (C.biUnion reg)))
      (RegionConfig X (sitesOver pos (C.biUnion reg))) ℂ} {x y : Config X}
    {σ : V → ClusterState X pos reg}
    (hσ : ∀ e, cutLabel (tail e) (head e) (σ (tail e)) = cutLabel (tail e) (head e) (σ (head e)))
    (hw : ∀ v, clusterWeight l anchor K v (σ v) (fun i ↦ x i, fun i ↦ y i) ≠ 0) :
    ∃ A, NoLargeCluster (overlapGraph reg) (fun C ↦ l < #C) A ∧
      σ = familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y := by
  classical
  -- the state of a vertex is that of its cluster, and it is the same on the region of the cluster
  have h1 (v : V) (C : Finset κ) (a b) (h : σ v = some ⟨C, a, b⟩) :
      ∀ u ∈ C.biUnion reg, σ u = some ⟨C, a, b⟩ := by
    have h2 := (of_clusterWeight_ne_zero (h ▸ hw v)).1
    refine forall_mem_biUnion_of_connected h2.2.1 (fun k _ ↦ hreg k) h2.2.2 h
      fun u hu u' hu' hadj h3 ↦ ?_
    obtain ⟨-, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := linkGraph_adj.1 hadj
    · have h4 := cutLabel_eq_some.2 ⟨h3, hu, hu'⟩
      rw [hσ e] at h4
      exact (cutLabel_eq_some.1 h4).1
    · have h4 := cutLabel_eq_some.2 ⟨h3, hu', hu⟩
      rw [← hσ e] at h4
      exact (cutLabel_eq_some.1 h4).1
  have h2 (v : V) (C : Finset κ) (a b) (h : σ v = some ⟨C, a, b⟩) :
      some ⟨C, a, b⟩ = clusterLabel pos reg x y C := by
    have h3 (i : {i // i ∈ sitesOver pos (C.biUnion reg)}) : a i = x i ∧ b i = y i := by
      have h4 := hw (pos i)
      rw [h1 v C a b h _ (mem_sitesOver.1 i.property)] at h4
      exact (of_clusterWeight_ne_zero h4).2 ⟨i, rfl⟩ i.property
    have ha : a = fun i : {i // i ∈ sitesOver pos (C.biUnion reg)} ↦ x i :=
      funext fun i ↦ (h3 i).1
    have hb : b = fun i : {i // i ∈ sitesOver pos (C.biUnion reg)} ↦ y i :=
      funext fun i ↦ (h3 i).2
    rw [ha, hb, clusterLabel]
  let 𝒮 : Finset (Finset κ) := univ.filter fun C ↦ ∃ v, σ v = clusterLabel pos reg x y C
  have h3 (C : Finset κ) (hC : C ∈ 𝒮) : (#C ≤ l ∧
      ((overlapGraph reg).induce (C : Set κ)).Connected) ∧
        ∀ u ∈ C.biUnion reg, σ u = clusterLabel pos reg x y C := by
    obtain ⟨v, hv⟩ := (mem_filter.1 hC).2
    have h4 := (of_clusterWeight_ne_zero (hv ▸ hw v)).1
    exact ⟨⟨h4.1, h4.2.1⟩, h1 v C _ _ hv⟩
  have h𝒮 : 𝒮 ∈ ClusterExpansion.validFamilies reg fun _ _ ↦ True := by
    refine ClusterExpansion.mem_validFamilies.2 ⟨fun C hC ↦ ⟨fun k _ ↦ ?_, (h3 C hC).1.2,
      fun ⟨_, _, _, _, h⟩ ↦ h trivial⟩, fun C hC C' hC' hne ↦ disjoint_left.2 fun v hv hv' ↦ hne ?_⟩
    · obtain ⟨⟨v, hv⟩⟩ := (hreg k).nonempty
      exact ⟨v, hv⟩
    · have h4 := ((h3 C hC).2 v hv).symm.trans ((h3 C' hC').2 v hv')
      exact congrArg Sigma.fst (Option.some.inj h4)
  have h4 := ClusterExpansion.clusters_biUnion_of_mem_validFamilies h𝒮
  refine ⟨𝒮.biUnion id, fun C hC ↦ not_lt.2 (h3 C ?_).1.1, funext fun v ↦ ?_⟩
  · rw [← h4]
    exact (mem_clusters _).2 hC
  · rw [h4]
    have hd := (ClusterExpansion.mem_validFamilies.1 h𝒮).2
    cases h : σ v with
    | none =>
      refine (familyState_of_forall_notMem fun C hC hv ↦ ?_).symm
      rw [(h3 C hC).2 v hv] at h
      cases h
    | some p =>
      obtain ⟨C, a, b⟩ := p
      rw [h2 v C a b h]
      exact (familyState_of_mem hd (mem_filter.2 ⟨mem_univ _, v, h.trans (h2 v C a b h)⟩)
        (of_clusterWeight_ne_zero (h ▸ hw v)).1.2.2).symm

/-- **The truncated cluster expansion as a sum over the states of the vertices**, restricted by the
condition that the two ends of every link agree on its label. -/
theorem exists_truncatedExp_apply_eq_sum [Fintype V] [Fintype E] [Nonempty V]
    (Φ : Interaction X T) (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k)
    (hreg : ∀ k, ((linkGraph tail head).induce (reg k : Set V)).Connected) (β : ℝ) (l : ℕ) :
    ∃ (anchor : Finset κ → V) (K : (C : Finset κ) →
      Matrix (RegionConfig X (sitesOver pos (C.biUnion reg)))
        (RegionConfig X (sitesOver pos (C.biUnion reg))) ℂ), ∀ x y : Config X,
      truncatedExp (overlapGraph reg) (fun C ↦ l < #C) Φ.term β x y =
        ∑ σ : V → ClusterState X pos reg,
          if ∀ e, cutLabel (tail e) (head e) (σ (tail e)) = cutLabel (tail e) (head e) (σ (head e))
          then ∏ v, clusterWeight l anchor K v (σ v) (fun i ↦ x i, fun i ↦ y i) else 0 := by
  classical
  have h1 (C : Finset κ) : ∃ K, clusterOp Φ.term C β = place (sitesOver pos (C.biUnion reg)) K := by
    refine exists_eq_place_of_mem_supportedOperators (supportedOperators_mono (fun i hi ↦ ?_)
      (ClusterExpansion.clusterOp_mem_supportedOperators Φ C β))
    obtain ⟨k, hk, hi⟩ := mem_biUnion.1 hi
    exact mem_sitesOver.2 (mem_biUnion.2 ⟨k, hk, hT k i hi⟩)
  choose K hK using h1
  have h2 (C : Finset κ) : ∃ v, (C.biUnion reg).Nonempty → v ∈ C.biUnion reg := by
    by_cases h : (C.biUnion reg).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨Classical.arbitrary V, fun h' ↦ absurd h' h⟩
  choose anchor hanchor using h2
  have hne (k : κ) : (reg k).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := (hreg k).nonempty
    exact ⟨v, hv⟩
  refine ⟨anchor, K, fun x y ↦ ?_⟩
  rw [truncatedExp_eq_sum_clusterOp, Matrix.sum_apply]
  refine Finset.sum_of_injOn
    (fun A ↦ familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y) ?_
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_ ?_
  · -- the clusters can be read off from the states
    have h3 (A B : Finset κ) (h : familyState (reg := reg) pos (clusters (overlapGraph reg) A) x y =
        familyState (reg := reg) pos (clusters (overlapGraph reg) B) x y) :
        clusters (overlapGraph reg) A ⊆ clusters (overlapGraph reg) B := fun C hC ↦ by
      obtain ⟨⟨k, hk⟩⟩ := ((mem_clusters _).1 hC).2.1.nonempty
      obtain ⟨v, hv⟩ := hne k
      have h4 := congrFun h v
      rw [familyState_of_mem (ClusterExpansion.pairwiseDisjoint_clusters A) hC
        (mem_biUnion.2 ⟨k, hk, hv⟩)] at h4
      exact (exists_of_familyState_eq_some h4.symm).1
    intro A _ B _ h
    rw [← biUnion_clusters (overlapGraph reg) A, ← biUnion_clusters (overlapGraph reg) B,
      (h3 A B h).antisymm (h3 B A h.symm)]
  · intro σ _ hσ
    by_contra h3
    rw [ite_eq_right_iff, Classical.not_imp] at h3
    obtain ⟨A, hA, rfl⟩ := exists_eq_familyState hreg h3.1 fun v ↦
      Finset.prod_ne_zero_iff.1 h3.2 v (mem_univ v)
    exact hσ ⟨A, by simpa using hA, rfl⟩
  · intro A hA
    rw [ite_eq_left fun e ↦ cutLabel_familyState (ClusterExpansion.pairwiseDisjoint_clusters A) _ _]
    exact clusterOp_apply_eq_prod_clusterWeight Φ hT hanchor hne hK (mem_filter.1 hA).2 x y

end Expansion

/-! ### The bond dimension -/

section Count

variable [DecidableEq I] [Fintype κ] [DecidableEq κ] [∀ i, Fintype (X i)] {l Δ q s : ℕ}

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (X i)] [∀ i, Fintype (X i)] in
/-- The number of the connected sets of at most `l` terms whose region contains a given vertex. -/
theorem card_filter_connected_mem_biUnion_le (hΔ : ∀ k, (overlapGraph reg).degree k ≤ Δ) (v : V)
    [DecidablePred fun C : Finset κ ↦ #C ≤ l ∧
      ((overlapGraph reg).induce (C : Set κ)).Connected ∧ v ∈ C.biUnion reg] :
    #{C : Finset κ | #C ≤ l ∧ ((overlapGraph reg).induce (C : Set κ)).Connected ∧
      v ∈ C.biUnion reg} ≤ (Δ + 1) * (l * ((Δ + 2) ^ 2) ^ l) := by
  classical
  have h1 : #{k | v ∈ reg k} ≤ Δ + 1 := by
    rcases ({k | v ∈ reg k} : Finset κ).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
    · rw [h]
      exact Nat.zero_le _
    · refine (card_le_card fun k hk ↦ ?_).trans ((card_insert_le k₀
        ((overlapGraph reg).neighborFinset k₀)).trans (Nat.succ_le_succ (hΔ k₀)))
      rw [mem_insert, mem_neighborFinset]
      by_cases h : k = k₀
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm h, v, mem_inter.2 ⟨(mem_filter.1 hk₀).2, (mem_filter.1 hk).2⟩⟩
  have h2 (k : κ) (n : ℕ) (hn : n ∈ Icc 1 l) : #{S : Finset κ | k ∈ S ∧ #S = n ∧
      ((overlapGraph reg).induce (S : Set κ)).Connected} ≤ ((Δ + 2) ^ 2) ^ l := by
    refine (card_connected_induce_mem_le _ hΔ k n).trans ?_
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) _).trans
      (Nat.pow_le_pow_right (by positivity) (by have := mem_Icc.1 hn; omega))
  calc _ ≤ #(({k | v ∈ reg k} : Finset κ).biUnion fun k ↦ (Icc 1 l).biUnion fun n ↦
        {S : Finset κ | k ∈ S ∧ #S = n ∧
          ((overlapGraph reg).induce (S : Set κ)).Connected}) := by
        refine card_le_card fun C hC ↦ ?_
        obtain ⟨-, hl, hC, hv⟩ := mem_filter.1 hC
        obtain ⟨k, hk, hv⟩ := mem_biUnion.1 hv
        exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hv⟩, mem_biUnion.2 ⟨#C,
          mem_Icc.2 ⟨card_pos.2 ⟨k, hk⟩, hl⟩, mem_filter.2 ⟨mem_univ _, hk, rfl, hC⟩⟩⟩
    _ ≤ #({k | v ∈ reg k} : Finset κ) * (l * ((Δ + 2) ^ 2) ^ l) := by
        refine card_biUnion_le_card_mul _ _ _ fun k _ ↦ ?_
        refine (card_biUnion_le_card_mul _ _ _ (h2 k)).trans (le_of_eq ?_)
        rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := Nat.mul_le_mul_right _ h1

omit [∀ i, DecidableEq (X i)] [Fintype κ] [DecidableEq κ] in
/-- The number of the configurations over the region of a set of at most `l` terms. -/
theorem card_regionConfig_sitesOver_biUnion_le (hq0 : 1 ≤ q) (hq : ∀ i, Fintype.card (X i) ≤ q)
    (hs : ∀ k, #(sitesOver pos (reg k)) ≤ s) {C : Finset κ} (hC : #C ≤ l) :
    Fintype.card (RegionConfig X (sitesOver pos (C.biUnion reg))) ≤ q ^ (l * s) := by
  classical
  rw [card_regionConfig]
  refine (Finset.prod_le_pow_card _ _ _ fun i _ ↦ hq i).trans (Nat.pow_le_pow_right hq0 ?_)
  have h1 : sitesOver pos (C.biUnion reg) ⊆ C.biUnion fun k ↦ sitesOver pos (reg k) := fun i hi ↦ by
    obtain ⟨k, hk, hi⟩ := mem_biUnion.1 (mem_sitesOver.1 hi)
    exact mem_biUnion.2 ⟨k, hk, mem_sitesOver.2 hi⟩
  exact (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun k _ ↦ hs k).trans
    (Nat.mul_le_mul_right _ hC))

variable [Fintype V] [Fintype E] [DecidableEq E] {tail head : E → V} {T : κ → Finset I}

/-- **The truncated cluster expansion is a tensor network on the graph of the lattice** (after
M. B. Hastings, arXiv:cond-mat/0508554, and A. Molnar, N. Schuch, F. Verstraete, J. I. Cirac,
arXiv:1406.2973). Let the terms of an interaction be supported over connected regions `reg k` of the
graph with the links `E`, with at most `s` sites of dimension at most `q` over each region, and let
every region meet at most `Δ` others. The part of the power series of `e^{-βH}` whose clusters have
at most `l` terms is a tensor network on the links with bond dimension at most
`(2 (Δ + 2)³ q^{2s}) ^ l`, for every `β`. -/
theorem isNetworkOperator_truncatedExp [Nonempty V] (Φ : Interaction X T)
    (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k)
    (hreg : ∀ k, ((linkGraph tail head).induce (reg k : Set V)).Connected)
    (hΔ : ∀ k, (overlapGraph reg).degree k ≤ Δ) (hq0 : 1 ≤ q) (hq : ∀ i, Fintype.card (X i) ≤ q)
    (hs : ∀ k, #(sitesOver pos (reg k)) ≤ s) (β : ℝ) (l : ℕ) :
    IsNetworkOperator tail head pos ((2 * (Δ + 2) ^ 3 * q ^ (2 * s) : ℝ) ^ l)
      (truncatedExp (overlapGraph reg) (fun C ↦ l < #C) Φ.term β) := by
  classical
  obtain ⟨anchor, K, h⟩ := exists_truncatedExp_apply_eq_sum (pos := pos) Φ hT hreg β l
  -- the labels which occur on the link `e`
  let 𝒞 (v : V) : Finset (Finset κ) := {C | #C ≤ l ∧
    ((overlapGraph reg).induce (C : Set κ)).Connected ∧ v ∈ C.biUnion reg}
  let 𝓑 (e : E) : Finset (ClusterState X pos reg) :=
    insert none (((𝒞 (tail e)).sigma fun _ ↦ univ).image some)
  refine isNetworkOperator_of_vertexModel (tail := tail) (head := head) (pos := pos)
    (S := fun _ ↦ ClusterState X pos reg) (B := fun _ ↦ ClusterState X pos reg)
    (fun e ↦ cutLabel (tail e) (head e))
    (fun e ↦ cutLabel (tail e) (head e)) (clusterWeight l anchor K) 𝓑 (fun e σ p hp ↦ ?_)
    (fun e ↦ ?_) h
  · cases h1 : cutLabel (tail e) (head e) σ with
    | none => exact mem_insert_self _ _
    | some r =>
      obtain ⟨C, a, b⟩ := r
      rw [(cutLabel_eq_some.1 h1).1] at hp
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _,
        (of_clusterWeight_ne_zero hp).1⟩, mem_univ _⟩))
  · have h1 : #(𝓑 e) ≤ (Δ + 1) * (l * ((Δ + 2) ^ 2) ^ l) * (q ^ (l * s) * q ^ (l * s)) + 1 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_))
      rw [card_sigma]
      refine (sum_le_card_nsmul _ _ (q ^ (l * s) * q ^ (l * s)) fun C hC ↦ ?_).trans ?_
      · have h2 := card_regionConfig_sitesOver_biUnion_le hq0 hq hs (mem_filter.1 hC).2.1
        rw [card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul h2 h2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_connected_mem_biUnion_le hΔ (tail e))
    have h2 : (Δ + 1) * (l * ((Δ + 2) ^ 2) ^ l) * (q ^ (l * s) * q ^ (l * s)) + 1 ≤
        (2 * (Δ + 2) ^ 3 * q ^ (2 * s)) ^ l := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      have h3 : (q ^ (l * s) * q ^ (l * s)) = (q ^ (2 * s)) ^ l := by
        rw [← pow_add, ← pow_mul]
        ring_nf
      have h4 : 1 ≤ ((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l := Nat.succ_le_of_lt (by positivity)
      calc _ = (Δ + 1) * l * (((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l) + 1 := by
            rw [h3]
            ring
        _ ≤ (Δ + 1) * 2 ^ l * (((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l) +
            2 ^ l * (((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l) := by
            refine Nat.add_le_add (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)) ?_
            exact Nat.succ_le_of_lt (by positivity)
        _ = (Δ + 2) * (2 ^ l * (((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l)) := by ring
        _ ≤ (Δ + 2) ^ l * (2 ^ l * (((Δ + 2) ^ 2) ^ l * (q ^ (2 * s)) ^ l)) :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow hl.ne' _)
        _ = _ := by
            rw [mul_pow, mul_pow, pow_succ' (Δ + 2) 2, mul_pow (Δ + 2)]
            ring
    exact_mod_cast h1.trans h2

end Count

end TNLean.Network
