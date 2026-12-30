/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathVertices
import LGTLean.Net.PolymerSums
import LGTLean.States.PEPS.GaugeInvariance

/-!
# The tensor network of a sum over disjoint clusters

Let `𝓙` be a finite set of connected sets of links of a finite lattice, and let `K J x` be a number
for `J ∈ 𝓙` and a configuration `x` of the links that depends on the states of the links of `J`
only. Consider the vector

`ψ(x) = Σ_𝒥 Π_{J ∈ 𝒥} K J x`,

the sum over the sets `𝒥 ⊆ 𝓙` of pairwise disjoint sets of links such that `x` is in the state `o`
outside `⋃ 𝒥` (`LGT.PEPS.clusterSum`). It is the state of a network with tensors on the vertices and
the links of the lattice (`LGT.PEPS.gpeps_eq_clusterSum`). The label of a link is the cluster
`J` to which the link belongs together with the configuration on `J`, or nothing. The tensor of a
vertex checks that a link of a cluster at this vertex has the label of the other links of this
cluster there. The number `K J x` is put at one link of `J`. So the bond dimension at a link `e` is
one plus the number of the pairs `(J, y)` with `e ∈ J` (`LGT.PEPS.card_clusterBond`).

That sums of products of operators on disjoint clusters are tensor networks, with the cluster of an
edge as its label, is in arXiv:1406.2973, `Intro_v4.tex`, lines 521–568, for operators on the
vertices of a graph.
-/

open Finset ManyBody TNLean.Network.DependentBondNetwork

noncomputable section

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {κ : Type*}
  [DecidableEq κ]

/-- The configuration `x` on `J`, and `o` elsewhere. -/
def restrictTo (o : κ) (J : Finset E) (x : E → κ) : E → κ := fun e ↦ if e ∈ J then x e else o

open Classical in
/-- **The sum over disjoint clusters**: over the sets of pairwise disjoint elements of `𝓙` that
cover the links that are not in the state `o`. -/
def clusterSum (o : κ) (𝓙 : Finset (Finset E)) (K : Finset E → (E → κ) → ℂ) (x : E → κ) : ℂ :=
  ∑ 𝒥 ∈ 𝓙.powerset.filter fun 𝒥 : Finset (Finset E) ↦
    (𝒥 : Set (Finset E)).PairwiseDisjoint id ∧ ∀ e, x e ≠ o → ∃ J ∈ 𝒥, e ∈ J, ∏ J ∈ 𝒥, K J x

/-- A label: a set of links and a configuration. -/
abbrev ClusterLabel (E κ : Type*) := Finset E × (E → κ)

/-- The labels of a link `e`: none, or a label whose set of links contains `e`. -/
abbrev ClusterBond (𝓛 : Finset (ClusterLabel E κ)) (e : E) : Type _ :=
  Option {l : ClusterLabel E κ // l ∈ 𝓛 ∧ e ∈ l.1}

instance (𝓛 : Finset (ClusterLabel E κ)) (e : E) :
    Fintype {l : ClusterLabel E κ // l ∈ 𝓛 ∧ e ∈ l.1} :=
  Fintype.subtype (𝓛.filter fun l ↦ e ∈ l.1) fun _ ↦ mem_filter

/-- The label without the proof that it belongs to the link. -/
def ClusterBond.label {𝓛 : Finset (ClusterLabel E κ)} {e : E} (d : ClusterBond 𝓛 e) :
    Option (ClusterLabel E κ) :=
  d.map Subtype.val

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
theorem ClusterBond.label_injective {𝓛 : Finset (ClusterLabel E κ)} {e : E} :
    Function.Injective (ClusterBond.label : ClusterBond 𝓛 e → _) :=
  Option.map_injective Subtype.val_injective

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
theorem ClusterBond.mem_of_label {𝓛 : Finset (ClusterLabel E κ)} {e : E} {d : ClusterBond 𝓛 e}
    {l : ClusterLabel E κ} (h : d.label = some l) : l ∈ 𝓛 ∧ e ∈ l.1 := by
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact a.property

/-- The link `e` is the one of `J` that carries the weight. -/
def rootLink (J : Finset E) (e : E) : Prop := ∃ h : J.Nonempty, h.choose = e

open Classical in
/-- The tensor of a link: the two ends have the same label, the state of the link is that of the
label, and one link of the cluster carries the weight. -/
def clusterLink (o : κ) (𝓛 : Finset (ClusterLabel E κ)) (K : Finset E → (E → κ) → ℂ) (e : E)
    (k : κ) : Matrix (ClusterBond 𝓛 e) (ClusterBond 𝓛 e) ℂ := fun d d' ↦
  if d = d' then
    match d.label with
    | none => if k = o then 1 else 0
    | some l => if l.2 e = k then if rootLink l.1 e then K l.1 l.2 else 1 else 0
  else 0

open Classical in
/-- The tensor of a vertex: if a link at the vertex has the label `(J, y)`, all links of `J` at the
vertex have it. -/
def clusterVertex (Λ : Lattice V E) (𝓛 : Finset (ClusterLabel E κ)) (v : V)
    (η : LocalConfig Λ.src Λ.dst (ClusterBond 𝓛) v) (_ : Unit) : ℂ :=
  if ∀ p q l, (η p).label = some l → q.val.1 ∈ l.1 → (η q).label = some l then 1 else 0

/-- The two vertices of a link (specialized alias for `LGT.Lattice.linkEnds`). -/
abbrev linkEnds (Λ : Lattice V E) (e : E) : Finset V := Λ.linkEnds e

section Proof

variable {Λ : Lattice V E} {o : κ} {𝓙 : Finset (Finset E)} {𝓛 : Finset (ClusterLabel E κ)}
  {K : Finset E → (E → κ) → ℂ} {x : E → κ}

open Classical in
/-- The product of the tensors at a configuration of the labels. -/
def clusterTerm (Λ : Lattice V E) (o : κ) (𝓛 : Finset (ClusterLabel E κ))
    (K : Finset E → (E → κ) → ℂ) (x : E → κ) (β : EndpointConfig (ClusterBond 𝓛)) : ℂ :=
  bondProd (ClusterBond 𝓛) (fun e ↦ clusterLink o 𝓛 K e (x e)) β *
    ∏ v, clusterVertex Λ 𝓛 v (endpointSiteEquiv Λ.src Λ.dst (ClusterBond 𝓛) β v) ()

/-- The conditions under which a configuration `g` of the labels of the links contributes. -/
structure IsLabelling (o : κ) (𝓛 : Finset (ClusterLabel E κ)) (x : E → κ)
    (g : E → Option (ClusterLabel E κ)) : Prop where
  /-- A link without a label is in the state `o`. -/
  vacuum : ∀ e, g e = none → x e = o
  /-- The label of a link belongs to it and has its state. -/
  state : ∀ e l, g e = some l → l ∈ 𝓛 ∧ e ∈ l.1 ∧ l.2 e = x e
  /-- All links of a cluster have its label. -/
  const : ∀ e l, g e = some l → ∀ e' ∈ l.1, g e' = some l

/-- A configuration that contributes is a labelling. -/
theorem isLabelling_of_clusterTerm_ne_zero (h𝓛 : ∀ l ∈ 𝓛, IsConnectedFamily (linkEnds Λ) l.1)
    {β : EndpointConfig (ClusterBond 𝓛)} (hβ : clusterTerm Λ o 𝓛 K x β ≠ 0) :
    (∀ e, β (e, true) = β (e, false)) ∧ IsLabelling o 𝓛 x fun e ↦ (β (e, true)).label := by
  have h1 := prod_ne_zero_iff.1 (left_ne_zero_of_mul hβ)
  have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul hβ)
  have heq : ∀ e, β (e, true) = β (e, false) := fun e ↦ by
    by_contra h
    exact h1 e (mem_univ e) (by simp only [clusterLink, h, ite_false])
  have hβe : ∀ (e : E) (b : Bool), β (e, b) = β (e, true) := fun e b ↦ by
    cases b
    · exact (heq e).symm
    · rfl
  -- The check at a vertex.
  have hv : ∀ v (p q : Endpoint E), endpointVertex Λ.src Λ.dst p = v →
      endpointVertex Λ.src Λ.dst q = v → ∀ l, (β p).label = some l → q.1 ∈ l.1 →
        (β q).label = some l := fun v p q hp hq l hl hql ↦ by
    have h3 := h2 v (mem_univ v)
    rw [clusterVertex, ne_eq, ite_eq_right_iff, not_forall] at h3
    exact h3.1 ⟨p, hp⟩ ⟨q, hq⟩ l hl hql
  refine ⟨heq, ⟨fun e he ↦ ?_, fun e l he ↦ ?_, fun e l he ↦ ?_⟩⟩
  · by_contra h
    refine h1 e (mem_univ e) ?_
    simp only [clusterLink, heq, ite_true]
    rw [← heq, he]
    simp [h]
  · obtain ⟨h3, h4⟩ := ClusterBond.mem_of_label he
    refine ⟨h3, h4, ?_⟩
    by_contra h
    refine h1 e (mem_univ e) ?_
    simp only [clusterLink, heq, ite_true]
    rw [← heq, he]
    simp [h]
  · -- The links of the cluster that have its label are all.
    obtain ⟨h3, h4⟩ := ClusterBond.mem_of_label he
    by_contra h5
    push Not at h5
    obtain ⟨e₁, he₁, h5⟩ := h5
    set U := l.1.filter fun e' ↦ (β (e', true)).label = some l with hU
    obtain ⟨f, hf, h6⟩ := (h𝓛 l h3).2 U (filter_subset _ _) ⟨e, mem_filter.2 ⟨h4, he⟩⟩ fun h7 ↦
      h5 (mem_filter.1 (h7 ▸ he₁ : e₁ ∈ U)).2
    obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.1 h6
    obtain ⟨f', hf', hv3⟩ := mem_biUnion.1 hv2
    obtain ⟨h8, h9⟩ := mem_sdiff.1 hf'
    refine h9 (mem_filter.2 ⟨h8, ?_⟩)
    have hend : ∀ e' : E, v ∈ linkEnds Λ e' →
        ∃ b, endpointVertex Λ.src Λ.dst ((e', b) : Endpoint E) = v := fun e' he' ↦ by
      rw [linkEnds, Lattice.linkEnds, mem_insert, mem_singleton] at he'
      obtain rfl | rfl := he'
      · exact ⟨false, by simp [endpointVertex]⟩
      · exact ⟨true, by simp [endpointVertex]⟩
    obtain ⟨b, hb⟩ := hend f hv1
    obtain ⟨b', hb'⟩ := hend f' hv3
    rw [← hβe f' b']
    exact hv v (f, b) (f', b') hb hb' l (by rw [hβe]; exact (mem_filter.1 hf).2) h8

/-- The configuration of a label is that of the links on its cluster. -/
theorem IsLabelling.eq_restrictTo {g : E → Option (ClusterLabel E κ)} (hg : IsLabelling o 𝓛 x g)
    (hs : ∀ l ∈ 𝓛, ∀ e ∉ l.1, l.2 e = o) {e : E} {l : ClusterLabel E κ} (h : g e = some l) :
    l = (l.1, restrictTo o l.1 x) := by
  refine Prod.ext rfl (funext fun e' ↦ ?_)
  change l.2 e' = if e' ∈ l.1 then x e' else o
  split_ifs with h1
  · exact (hg.state e' l (hg.const e l h e' h1)).2.2
  · exact hs l (hg.state e l h).1 e' h1

open Classical in
/-- The clusters of a configuration of the labels. -/
def clustersOf (g : E → Option (ClusterLabel E κ)) (𝓙 : Finset (Finset E)) : Finset (Finset E) :=
  𝓙.filter fun J ↦ ∃ e l, g e = some l ∧ l.1 = J

theorem mem_clustersOf (h𝓙 : ∀ l ∈ 𝓛, l.1 ∈ 𝓙) {g : E → Option (ClusterLabel E κ)}
    (hg : IsLabelling o 𝓛 x g) {J : Finset E} :
    J ∈ clustersOf g 𝓙 ↔ ∃ e l, g e = some l ∧ l.1 = J := by
  rw [clustersOf, mem_filter, and_iff_right_iff_imp]
  rintro ⟨e, l, h, rfl⟩
  exact h𝓙 l (hg.state e l h).1

/-- The label of a link is determined by the clusters. -/
theorem IsLabelling.apply_eq_iff {g : E → Option (ClusterLabel E κ)}
    (hg : IsLabelling o 𝓛 x g) (h𝓙 : ∀ l ∈ 𝓛, l.1 ∈ 𝓙) (hs : ∀ l ∈ 𝓛, ∀ e ∉ l.1, l.2 e = o) {e : E}
    {l : ClusterLabel E κ} :
    g e = some l ↔ l.1 ∈ clustersOf g 𝓙 ∧ e ∈ l.1 ∧ l.2 = restrictTo o l.1 x := by
  constructor
  · intro h
    exact ⟨(mem_clustersOf h𝓙 hg).2 ⟨e, l, h, rfl⟩, (hg.state e l h).2.1,
      congrArg Prod.snd (hg.eq_restrictTo hs h)⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨e', l', h4, h5⟩ := (mem_clustersOf h𝓙 hg).1 h1
    have h6 : l' = l := by
      rw [hg.eq_restrictTo hs h4, h5]
      exact Prod.ext rfl h3.symm
    rw [← h6]
    exact hg.const e' l' h4 e (h5 ▸ h2)

/-- The value of a configuration of labels that contributes. -/
theorem clusterTerm_eq (h𝓙 : ∀ l ∈ 𝓛, l.1 ∈ 𝓙) (hs : ∀ l ∈ 𝓛, ∀ e ∉ l.1, l.2 e = o)
    (hK : ∀ J, K J (restrictTo o J x) = K J x) {β : EndpointConfig (ClusterBond 𝓛)}
    (heq : ∀ e, β (e, true) = β (e, false))
    (hg : IsLabelling o 𝓛 x fun e ↦ (β (e, true)).label) :
    clusterTerm Λ o 𝓛 K x β = ∏ J ∈ clustersOf (fun e ↦ (β (e, true)).label) 𝓙, K J x := by
  classical
  set g : E → Option (ClusterLabel E κ) := fun e ↦ (β (e, true)).label with hgdef
  have hβe : ∀ (e : E) (b : Bool), β (e, b) = β (e, true) := fun e b ↦ by
    cases b
    · exact (heq e).symm
    · rfl
  have hv : ∏ v, clusterVertex Λ 𝓛 v
      (endpointSiteEquiv Λ.src Λ.dst (ClusterBond 𝓛) β v) () = 1 := prod_eq_one fun v _ ↦ by
    rw [clusterVertex, ite_eq_left]
    rintro ⟨⟨e, b⟩, hp⟩ ⟨⟨e', b'⟩, hq⟩ l h1 h2
    rw [endpointSiteEquiv_apply] at h1 ⊢
    dsimp only at h1 h2 ⊢
    rw [hβe] at h1 ⊢
    exact hg.const e l h1 e' h2
  have hne : ∀ J ∈ clustersOf g 𝓙, J.Nonempty := fun J hJ ↦ by
    obtain ⟨e, l, h1, rfl⟩ := (mem_clustersOf h𝓙 hg).1 hJ
    exact ⟨e, (hg.state e l h1).2.1⟩
  -- The factor of a link.
  have hfac : ∀ e, clusterLink o 𝓛 K e (x e) (β (e, true)) (β (e, false)) =
      match g e with
      | none => 1
      | some l => if rootLink l.1 e then K l.1 x else 1 := fun e ↦ by
    simp only [clusterLink, heq, ite_true]
    rw [← heq]
    change (match g e with
      | none => if x e = o then (1 : ℂ) else 0
      | some l => if l.2 e = x e then if rootLink l.1 e then K l.1 l.2 else 1 else 0) = _
    cases h1 : g e with
    | none => simp [hg.vacuum e h1]
    | some l =>
      have h2 := (hg.state e l h1).2.2
      have h3 : K l.1 l.2 = K l.1 x := by
        conv_lhs => rw [hg.eq_restrictTo hs h1]
        exact hK l.1
      simp only [h2, ite_true, h3]
  have hroot : ∀ J (hJ : J ∈ clustersOf g 𝓙), ∃ l, g (hne J hJ).choose = some l ∧ l.1 = J :=
    fun J hJ ↦ by
      obtain ⟨e, l, h1, rfl⟩ := (mem_clustersOf h𝓙 hg).1 hJ
      exact ⟨l, hg.const e l h1 _ (hne _ hJ).choose_spec, rfl⟩
  rw [clusterTerm, hv, mul_one, bondProd, prod_congr rfl fun e _ ↦ hfac e]
  symm
  refine prod_bij_ne_one (fun J hJ _ ↦ (hne J hJ).choose) (fun _ _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro J hJ _ J' hJ' _ h1
    obtain ⟨l, h2, rfl⟩ := hroot J hJ
    obtain ⟨l', h3, rfl⟩ := hroot J' hJ'
    rw [h1, h3] at h2
    rw [Option.some.inj h2]
  · intro e _ he
    cases h1 : g e with
    | none => simp [h1] at he
    | some l =>
      rw [h1] at he
      obtain ⟨h2, h3⟩ := ite_ne_right_iff.1 he
      obtain ⟨h4, h5⟩ := h2
      exact ⟨l.1, (mem_clustersOf h𝓙 hg).2 ⟨e, l, h1, rfl⟩, h3, h5⟩
  · intro J hJ _
    obtain ⟨l, h2, h3⟩ := hroot J hJ
    rw [h2]
    have h4 : rootLink J (hne J hJ).choose := ⟨hne J hJ, rfl⟩
    simp only [h3, h4, ite_true]

end Proof

/-- **A sum over disjoint clusters is a tensor network** on the vertices and the links of the
lattice. The clusters are connected sets of links, `K J x` depends on the states of the links of `J`
only, and `𝓛` contains the pairs `(J, y)`, `y` the configuration on `J` and `o` outside, for which
`K J y` does not vanish. The bond dimension at a link `e` is one plus the number of the pairs
`(J, y) ∈ 𝓛` with `e ∈ J`. -/
theorem gpeps_eq_clusterSum (Λ : Lattice V E) (o : κ) {𝓙 : Finset (Finset E)}
    {𝓛 : Finset (ClusterLabel E κ)} {K : Finset E → (E → κ) → ℂ}
    (h𝓛 : ∀ l ∈ 𝓛, IsConnectedFamily (linkEnds Λ) l.1) (h𝓙 : ∀ l ∈ 𝓛, l.1 ∈ 𝓙)
    (hs : ∀ l ∈ 𝓛, ∀ e ∉ l.1, l.2 e = o) (hne : ∀ J ∈ 𝓙, J.Nonempty)
    (hK : ∀ J x, K J (restrictTo o J x) = K J x)
    (hK𝓛 : ∀ J ∈ 𝓙, ∀ x, K J x ≠ 0 → (J, restrictTo o J x) ∈ 𝓛) (x : E → κ) :
    gpeps Λ (ClusterBond 𝓛) (P := fun _ ↦ Unit) (clusterVertex Λ 𝓛) (clusterLink o 𝓛 K)
      (fun _ ↦ ()) x = clusterSum o 𝓙 K x := by
  classical
  rw [gpeps, contraction, finsum_eq_sum_of_fintype, clusterSum]
  change ∑ β, clusterTerm Λ o 𝓛 K x β = _
  refine sum_bij_ne_zero (fun β _ _ ↦ clustersOf (fun e ↦ (β (e, true)).label) 𝓙) ?_ ?_ ?_ ?_
  · intro β _ hβ
    obtain ⟨-, hg⟩ := isLabelling_of_clusterTerm_ne_zero h𝓛 hβ
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun J hJ J' hJ' hJJ ↦ ?_,
      fun e he ↦ ?_⟩
    · obtain ⟨e, l, h1, rfl⟩ := (mem_clustersOf h𝓙 hg).1 (mem_coe.1 hJ)
      obtain ⟨e', l', h2, rfl⟩ := (mem_clustersOf h𝓙 hg).1 (mem_coe.1 hJ')
      refine disjoint_left.2 fun f hf hf' ↦ hJJ ?_
      have h3 := hg.const e l h1 f hf
      rw [hg.const e' l' h2 f hf'] at h3
      rw [Option.some.inj h3]
    · obtain h1 | ⟨l, h1⟩ := Option.eq_none_or_eq_some (β (e, true)).label
      · exact absurd (hg.vacuum e h1) he
      · exact ⟨l.1, (mem_clustersOf h𝓙 hg).2 ⟨e, l, h1, rfl⟩, (hg.state e l h1).2.1⟩
  · intro β _ hβ β' _ hβ' h
    obtain ⟨h1, hg⟩ := isLabelling_of_clusterTerm_ne_zero h𝓛 hβ
    obtain ⟨h1', hg'⟩ := isLabelling_of_clusterTerm_ne_zero h𝓛 hβ'
    have h2 : ∀ e, β (e, true) = β' (e, true) := fun e ↦
      ClusterBond.label_injective (Option.ext fun l ↦ by
        have h3 := hg.apply_eq_iff h𝓙 hs (e := e) (l := l)
        have h4 := hg'.apply_eq_iff h𝓙 hs (e := e) (l := l)
        rw [h] at h3
        exact h3.trans h4.symm)
    funext ⟨e, b⟩
    cases b
    · rw [← h1, ← h1', h2]
    · exact h2 e
  · intro 𝒥 h𝒥 h0
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h𝒥
    rw [mem_powerset] at h1
    have h4 : ∀ J ∈ 𝒥, (J, restrictTo o J x) ∈ 𝓛 := fun J hJ ↦
      hK𝓛 J (h1 hJ) x (prod_ne_zero_iff.1 h0 J hJ)
    -- The label of a link: the cluster that contains it.
    let β : EndpointConfig (ClusterBond 𝓛) := fun p ↦
      if h : ∃ J ∈ 𝒥, p.1 ∈ J then
        some ⟨(h.choose, restrictTo o h.choose x), h4 _ h.choose_spec.1, h.choose_spec.2⟩
      else none
    have hβ1 : ∀ J ∈ 𝒥, ∀ e ∈ J, ∀ b, (β (e, b)).label = some (J, restrictTo o J x) :=
      fun J hJ e he b ↦ by
        have h : ∃ J ∈ 𝒥, e ∈ J := ⟨J, hJ, he⟩
        have h5 : h.choose = J := by_contra fun h6 ↦
          disjoint_left.1 (h2 (mem_coe.2 h.choose_spec.1) (mem_coe.2 hJ) h6) h.choose_spec.2 he
        have h7 : β (e, b) = some ⟨(h.choose, restrictTo o h.choose x),
            h4 _ h.choose_spec.1, h.choose_spec.2⟩ := dite_eq_left h
        rw [h7]
        change some (h.choose, restrictTo o h.choose x) = _
        rw [h5]
    have hβ2 : ∀ e, (¬ ∃ J ∈ 𝒥, e ∈ J) → ∀ b, (β (e, b)).label = none := fun e he b ↦ by
      have h7 : β (e, b) = none := dite_eq_right he
      rw [h7]
      rfl
    have hβ3 : ∀ e l, (β (e, true)).label = some l →
        l.1 ∈ 𝒥 ∧ e ∈ l.1 ∧ l = (l.1, restrictTo o l.1 x) := fun e l h ↦ by
      by_cases he : ∃ J ∈ 𝒥, e ∈ J
      · obtain ⟨J, hJ, heJ⟩ := he
        rw [hβ1 J hJ e heJ] at h
        obtain rfl := Option.some.inj h
        exact ⟨hJ, heJ, rfl⟩
      · rw [hβ2 e he] at h
        exact absurd h (by simp)
    have hg : IsLabelling o 𝓛 x fun e ↦ (β (e, true)).label :=
      { vacuum := fun e he ↦ by
          by_contra h5
          obtain ⟨J, hJ, heJ⟩ := h3 e h5
          rw [hβ1 J hJ e heJ] at he
          exact absurd he (by simp)
        state := fun e l h ↦ by
          obtain ⟨h5, h6, h7⟩ := hβ3 e l h
          refine ⟨h7 ▸ h4 _ h5, h6, ?_⟩
          rw [h7]
          change (if e ∈ l.1 then x e else o) = x e
          rw [ite_eq_left h6]
        const := fun e l h e' he' ↦ by
          obtain ⟨h5, h6, h7⟩ := hβ3 e l h
          rw [hβ1 _ h5 e' he']
          exact congrArg some h7.symm }
    have heq : ∀ e, β (e, true) = β (e, false) := fun e ↦ rfl
    have hcl : clustersOf (fun e ↦ (β (e, true)).label) 𝓙 = 𝒥 := by
      ext J
      rw [mem_clustersOf h𝓙 hg]
      constructor
      · rintro ⟨e, l, h, rfl⟩
        exact (hβ3 e l h).1
      · intro hJ
        obtain ⟨e, he⟩ := hne J (h1 hJ)
        exact ⟨e, _, hβ1 J hJ e he true, rfl⟩
    refine ⟨β, mem_univ _, ?_, hcl⟩
    rw [clusterTerm_eq h𝓙 hs (fun J ↦ hK J x) heq hg, hcl]
    exact h0
  · intro β _ hβ
    obtain ⟨h1, hg⟩ := isLabelling_of_clusterTerm_ne_zero h𝓛 hβ
    exact clusterTerm_eq h𝓙 hs (fun J ↦ hK J x) h1 hg

omit [Fintype E] [DecidableEq κ] in
/-- The bond dimension of the network. -/
theorem card_clusterBond (𝓛 : Finset (ClusterLabel E κ)) (e : E) :
    Fintype.card (ClusterBond 𝓛 e) = (𝓛.filter fun l ↦ e ∈ l.1).card + 1 := by
  rw [Fintype.card_option, Fintype.subtype_card]

end PEPS

end LGT

end
