/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ClosedPathLinks
import LGTLean.Gauge.PathConnectivity
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Reduction.ProductVacuum.ClusterSign

/-!
# The graph of the links and vertices, for the networks of a lattice gauge theory with fermions

The sites of a lattice gauge theory with fermions are the links and the vertices of the lattice. In
the graph of this file (`LGT.YangMills.MatterSites.halfLinks`) a link is joined to its two ends, so
that a bond is one of the two halves of a link.

* The support of a hopping term, a link and its ends, is connected in this graph. That of a
  plaquette becomes connected if the ends of its links are added
  (`LGT.YangMills.MatterSites.networkSites`); it has then at most eight sites
  (`LGT.YangMills.MatterSites.card_networkSites_le`).
* A plaquette and a hopping term raise the total height of the links by at most four
  (`LGT.YangMills.MatterSites.IsFermionMatter.sum_height_le`).
* The exchange factor of the fermions for an order of the vertices is that for an order of all sites
  (`LGT.YangMills.MatterSites.exchange_eq_siteFactor`), and the terms are local for it on the larger
  supports (`LGT.YangMills.MatterSites.IsFermionMatter.isLocalFor_networkSites`).
-/

open Finset ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff LGT.FermionicPEPS
open scoped lp TensorProduct

noncomputable section

namespace LGT

/-! ### Locality on larger sets, and the order of the sites -/

theorem ProductVacuum.IsLocal.mono {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*}
    [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {o : Config X} {σ : ExchangeFactor o}
    {S S' : Finset E} {A : Matrix (Config X) (Config X) ℂ} (h : IsLocal σ S A) (hS : S ⊆ S') :
    IsLocal σ S' A where
  commute x hx := h.commute x fun e he ↦ hx e (hS he)
  excited_iff x y hxy e he := h.excited_iff x y hxy e fun h' ↦ he (hS h')

theorem LocalCutoff.IsLocalFor.mono {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ]
    {o : κ} {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*} [AddCommGroup Q] {q : (𝔼 → κ) → Q}
    {S S' : P → Finset 𝔼} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h : IsLocalFor σ q S T)
    (hS : ∀ i, S i ⊆ S' i) : IsLocalFor σ q S' T where
  join_eq := h.join_eq
  isCentral := h.isCentral
  eq_of_ne_zero := h.eq_of_ne_zero
  isLocal s i := (h.isLocal s i).mono (hS i)

/-- The exchange factor of fermions depends on the order of the sites with odd states only. -/
theorem ProductVacuum.fermionic_congr {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*}
    [∀ e, DecidableEq (X e)] {o : Config X} {p : ∀ e, X e → ZMod 2}
    {r r' : E → E → Prop} [DecidableRel r] [DecidableRel r'] (hp : ∀ e, p e (o e) = 0)
    (h : ∀ e e' a a', p e a ≠ 0 → p e' a' ≠ 0 → (r e e' ↔ r' e e')) :
    ExchangeFactor.fermionic p r hp = ExchangeFactor.fermionic p r' hp := by
  have h1 : ∀ x y : Config X, exchangeExponent p r x y = exchangeExponent p r' x y := fun x y ↦ by
    refine sum_congr rfl fun e _ ↦ sum_congr rfl fun e' _ ↦ ?_
    by_cases h1 : p e (x e) = 0
    · simp [h1]
    by_cases h2 : p e' (y e') = 0
    · simp [h2]
    exact if_congr (h e' e _ _ h2 h1) rfl rfl
  unfold ExchangeFactor.fermionic
  congr 1
  funext x y
  rw [h1]

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Graph

variable {V E P : Type*} [DecidableEq V] [DecidableEq E]

/-- **The graph of the links and vertices**: every link is joined to its two ends, by the bond
`(e, false)` to its source and by the bond `(e, true)` to its target. -/
def halfLinks (Λ : Lattice V E) : Lattice (E ⊕ V) (E × Bool) where
  src a := .inl a.1
  dst a := .inr (if a.2 then Λ.dst a.1 else Λ.src a.1)

variable {Λ : Lattice V E}

/-- A link and its two ends are connected. -/
theorem isSiteConnected_hopSites [Fintype E] (e : E) :
    IsSiteConnected (halfLinks Λ) (hopSites Λ e) := by
  refine ⟨⟨.inl e, by simp [hopSites]⟩, fun U hU hne hUJ ↦ ?_⟩
  have hbond : ∀ s ∈ hopSites Λ e, s ≠ .inl e → ∃ c, (halfLinks Λ).dst (e, c) = s := by
    intro s hs hse
    simp only [hopSites, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [⟨false, rfl⟩, (hse rfl).elim, ⟨true, rfl⟩]
  by_cases he : .inl e ∈ U
  · obtain ⟨s, hs, hsU⟩ := exists_of_ssubset (hU.ssubset_of_ne hUJ)
    obtain ⟨c, hc⟩ := hbond s hs fun h ↦ hsU (h ▸ he)
    exact ⟨(e, c), .inl ⟨he, mem_sdiff.2 ⟨hc ▸ hs, hc ▸ hsU⟩⟩⟩
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨c, hc⟩ := hbond s (hU hs) fun h ↦ he (h ▸ hs)
    exact ⟨(e, c), .inr ⟨hc ▸ hs, mem_sdiff.2 ⟨by simp [halfLinks, hopSites], he⟩⟩⟩

/-- **The links and vertices of a term**: the links and their ends for a plaquette, and a link and
its ends for a hopping term. -/
def networkSites (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (plaq p).2.links.biUnion (hopSites Λ)) (hopSites Λ)

theorem fermionSites_subset (plaq : P → Σ x : V, Λ.Path x x) (i : P ⊕ E) :
    fermionSites plaq i ⊆ networkSites plaq i := by
  rcases i with p | e
  · intro s hs
    obtain ⟨e, he, rfl⟩ := mem_map.1 hs
    exact mem_biUnion.2 ⟨e, he, by simp [hopSites]⟩
  · exact subset_rfl

theorem isSiteConnected_networkSites [Fintype E] {plaq : P → Σ x : V, Λ.Path x x}
    (h : ∀ p, (plaq p).2.links.Nonempty) (i : P ⊕ E) :
    IsSiteConnected (halfLinks Λ) (networkSites plaq i) := by
  rcases i with p | e
  · refine IsSiteConnected.biUnion isSiteConnected_hopSites
      ⟨h p, fun U hU hne hUQ ↦ ?_⟩
    obtain ⟨e, he, h1⟩ := (Lattice.isConnectedFamily_links (plaq p).2 (h p)).1.2 U hU hne hUQ
    refine ⟨e, he, ?_⟩
    obtain ⟨v, hv, h2⟩ := not_disjoint_iff.1 h1
    obtain ⟨e', he', h3⟩ := mem_biUnion.1 h2
    have h4 : ∀ {e : E}, v ∈ Λ.linkEnds e → (.inr v : E ⊕ V) ∈ hopSites Λ e := fun {e} h ↦ by
      simp only [Lattice.linkEnds, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl <;> simp [hopSites]
    exact not_disjoint_iff.2 ⟨.inr v, h4 hv, mem_biUnion.2 ⟨e', he', h4 h3⟩⟩
  · exact isSiteConnected_hopSites e

open Classical in
/-- **The number of terms at a link or vertex** of the network, from the largest number `a` of
plaquettes at a link and the largest number `c` of links at a vertex: a plaquette at a vertex has
two of its links there. -/
theorem card_filter_networkSites_le [Fintype P] [Fintype E] (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    {plaq : P → Σ x : V, Λ.Path x x} (hp : ∀ p, (plaq p).2.linkList.Nodup) {a c d : ℕ}
    (ha : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ a)
    (hc : ∀ v, (univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ c) (h1 : a + 1 ≤ d)
    (h2 : c * a + 2 * c ≤ 2 * d) (s : E ⊕ V) :
    (univ.filter fun p ↦ s ∈ networkSites plaq p).card ≤ d := by
  have h3 : (univ.filter fun p ↦ s ∈ networkSites plaq p) =
      (univ.filter fun p ↦ s ∈ networkSites plaq (.inl p)).disjSum
        (univ.filter fun e ↦ s ∈ hopSites Λ e) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_disjSum]
    rcases p with p | e <;> simp [networkSites]
  rw [h3, card_disjSum]
  rcases s with e | v
  · have h4 : (univ.filter fun e' ↦ (.inl e : E ⊕ V) ∈ hopSites Λ e') = {e} := by
      ext e'
      simp [hopSites, eq_comm]
    have h5 : (univ.filter fun p ↦ (.inl e : E ⊕ V) ∈ networkSites plaq (.inl p)) =
        univ.filter fun p ↦ e ∈ (plaq p).2.links := by
      ext p
      simp [networkSites, hopSites]
    rw [h4, h5, card_singleton]
    exact (Nat.add_le_add_right (ha e) 1).trans h1
  · have h4 : (univ.filter fun e' ↦ (.inr v : E ⊕ V) ∈ hopSites Λ e') =
        univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v := by
      ext e'
      simp [hopSites, eq_comm]
    have h5 : (univ.filter fun p ↦ (.inr v : E ⊕ V) ∈ networkSites plaq (.inl p)) =
        univ.filter fun p ↦ ∃ e ∈ (plaq p).2.links, Λ.src e = v ∨ Λ.dst e = v := by
      ext p
      simp [networkSites, hopSites, eq_comm]
    rw [h4, h5]
    have h6 := two_mul_card_filter_closed_le hloop plaq hp ha v (hc v)
    have h7 := hc v
    omega

omit [DecidableEq E] in
/-- The number of the vertices of a path. -/
theorem card_ends_le [DecidableEq E] : ∀ {x y : V} (p : Λ.Path x y),
    (insert x (p.links.biUnion (Lattice.linkEnds Λ))).card ≤ p.steps.length + 1 ∧
      y ∈ insert x (p.links.biUnion (Lattice.linkEnds Λ))
  | _, _, .nil _ => by simp [Lattice.Path.links, Lattice.Path.steps]
  | _, _, .forward e p => by
    obtain ⟨h1, h2⟩ := card_ends_le p
    have h3 : insert (Λ.src e) ((Lattice.Path.forward e p).links.biUnion (Lattice.linkEnds Λ)) =
        insert (Λ.src e) (insert (Λ.dst e) (p.links.biUnion (Lattice.linkEnds Λ))) := by
      rw [Lattice.Path.links, biUnion_insert, Lattice.linkEnds]
      ext v
      simp
    rw [h3]
    exact ⟨(card_insert_le _ _).trans (Nat.succ_le_succ h1), mem_insert_of_mem h2⟩
  | _, _, .backward e p => by
    obtain ⟨h1, h2⟩ := card_ends_le p
    have h3 : insert (Λ.dst e) ((Lattice.Path.backward e p).links.biUnion (Lattice.linkEnds Λ)) =
        insert (Λ.dst e) (insert (Λ.src e) (p.links.biUnion (Lattice.linkEnds Λ))) := by
      rw [Lattice.Path.links, biUnion_insert, Lattice.linkEnds]
      ext v
      simp only [mem_insert, mem_union, mem_singleton]
      tauto
    rw [h3]
    exact ⟨(card_insert_le _ _).trans (Nat.succ_le_succ h1), mem_insert_of_mem h2⟩

/-- A closed path has at most as many vertices as steps. -/
theorem card_ends_closed_le : ∀ {x : V} (p : Λ.Path x x),
    (p.links.biUnion (Lattice.linkEnds Λ)).card ≤ p.steps.length
  | _, .nil _ => by simp [Lattice.Path.links]
  | _, .forward e p => by
    obtain ⟨h1, h2⟩ := card_ends_le p
    refine (card_le_card ?_).trans h1
    rw [Lattice.Path.links, biUnion_insert, Lattice.linkEnds]
    refine union_subset (insert_subset h2 (singleton_subset_iff.2 (mem_insert_self _ _)))
      (subset_insert _ _)
  | _, .backward e p => by
    obtain ⟨h1, h2⟩ := card_ends_le p
    refine (card_le_card ?_).trans h1
    rw [Lattice.Path.links, biUnion_insert, Lattice.linkEnds]
    refine union_subset (insert_subset (mem_insert_self _ _) (singleton_subset_iff.2 h2))
      (subset_insert _ _)

/-- **A term has at most eight sites.** -/
theorem card_networkSites_le {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, (plaq p).2.steps.length = 4) (h4 : ∀ p, (plaq p).2.links.card = 4) (i : P ⊕ E) :
    (networkSites plaq i).card ≤ 8 := by
  rcases i with p | e
  · have h1 : networkSites plaq (.inl p) ⊆ (plaq p).2.links.map Function.Embedding.inl ∪
        ((plaq p).2.links.biUnion (Lattice.linkEnds Λ)).map Function.Embedding.inr := by
      intro s hs
      obtain ⟨e, he, h2⟩ := mem_biUnion.1 hs
      simp only [hopSites, mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact mem_union_right _ (mem_map_of_mem _
          (mem_biUnion.2 ⟨e, he, by simp [Lattice.linkEnds]⟩))
      · exact mem_union_left _ (mem_map_of_mem _ he)
      · exact mem_union_right _ (mem_map_of_mem _
          (mem_biUnion.2 ⟨e, he, by simp [Lattice.linkEnds]⟩))
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    rw [card_map, card_map, h4]
    have h2 := card_ends_closed_le (plaq p).2
    rw [hp] at h2
    omega
  · exact card_le_three.trans (by norm_num)

end Graph

/-! ### The order of the sites -/

section Order

variable {V E κ m : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (V E) in
/-- A rank of the links and vertices, the links first, and the vertices in the order `r`. -/
def siteRank (r : V ↪ ℕ) : E ⊕ V ↪ ℕ where
  toFun := Sum.elim (fun e ↦ (Fintype.equivFin E e : ℕ)) fun v ↦ Fintype.card E + r v
  inj' := by
    rintro (e | v) (e' | v') h
    · exact congrArg _ ((Fintype.equivFin E).injective (Fin.ext h))
    · have h1 := (Fintype.equivFin E e).isLt
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      omega
    · have h1 := (Fintype.equivFin E e').isLt
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      omega
    · exact congrArg _ (r.injective (Nat.add_left_cancel h))

/-- **The exchange factor for the order of the sites.** -/
theorem exchange_eq_siteFactor [DecidableEq κ] [DecidableEq m]
    (t : V → m → ℂ) (o : κ) (μ₀ : m) (r : V ↪ ℕ) :
    letI := rankOrder r
    letI := rankOrder (siteRank V E r)
    exchange t o μ₀ = siteFactor (o := fun _ : E ⊕ V ↦ (o, μ₀)) (vertexParity t μ₀)
      (vertexParity_vacuum t o μ₀) := by
  refine fermionic_congr (vertexParity_vacuum t o μ₀) fun s s' a a' h h' ↦ ?_
  rcases s with e | v
  · exact (h rfl).elim
  rcases s' with e' | w
  · exact (h' rfl).elim
  · change r v < r w ↔ Fintype.card E + r v < Fintype.card E + r w
    omega

end Order

/-! ### The terms -/

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {q : V → m → ℂ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-- The total height of the links. -/
def totalHeight (f : κ → ℕ) (x : E ⊕ V → κ × m) : ℕ := ∑ s, f (x s).1

/-- An operator of a link raises the total height as on the link. -/
theorem raisesBy_total_linkAlg {j : ℕ} (e : E) {A : Module.End ℂ (Space D)}
    (h : RaisesBy b f j A) : RaisesBy 𝐁 (totalHeight f) j (linkAlg V b bm e A) := fun k k' hk ↦ by
  calc ∑ s, f (k' s).1 ≤ ∑ s, (f (k s).1 + if s = .inl e then j else 0) :=
        sum_le_sum fun s _ ↦ raisesBy_linkAlg e h s k k' hk
    _ = _ := by rw [sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _)]; rfl

/-- An operator of the matter raises no height. -/
theorem raisesBy_total_matterAlg (v : V) (A : Module.End ℂ Mm) :
    RaisesBy 𝐁 (totalHeight f) 0 (matterAlg E b bm v A) := fun k k' hk ↦
  sum_le_sum fun s _ ↦ raisesBy_matterAlg (E := E) (b := b) v A s k k' hk

theorem raisesBy_total_wilsonLine (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {x y : V}
    (p : Λ.Path x y) : ∀ i j,
      RaisesBy 𝐁 (totalHeight f) p.steps.length ((𝐒).wilsonLine p i j) := by
  induction p with
  | nil v =>
    intro i j
    change RaisesBy _ _ 0 ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact .one
    · rw [Matrix.one_apply_ne hij]; exact .zero
  | forward e p ih =>
    rw [Lattice.Path.steps, List.length_cons, add_comm]
    exact RaisesBy.matrix_mul (fun i j ↦ raisesBy_total_linkAlg e (hf.raisesBy i j)) ih
  | backward e p ih =>
    rw [Lattice.Path.steps, List.length_cons, add_comm]
    exact RaisesBy.matrix_mul (fun i j ↦ raisesBy_total_linkAlg e (hf.raisesBy_inv i j)) ih

theorem raisesBy_total_jwStringOn (s : Finset V) :
    RaisesBy 𝐁 (totalHeight f) 0 ((𝐒).jwStringOn τ s) := by
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact RaisesBy.one
  | insert a s ha ih =>
    rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    exact (raisesBy_total_matterAlg a _).mul ih

theorem raisesBy_total_fermionHopping [LinearOrder V] (hf : IsUnitaryLink b f (linkU D)
    (linkUrev D)) {x y : V} (p : Λ.Path x y) :
    RaisesBy 𝐁 (totalHeight f) p.steps.length ((𝐒).fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, mulVec]
  refine RaisesBy.sum _ fun i _ ↦ ((((raisesBy_total_jwStringOn _).mul
    (raisesBy_total_matterAlg x _)).mul (RaisesBy.sum _ fun j _ ↦
      (raisesBy_total_wilsonLine hf p i j).mul ((raisesBy_total_jwStringOn _).mul
        (raisesBy_total_matterAlg y _))))).mono (by omega)

namespace IsFermionMatter

variable [DecidableEq κ] [DecidableEq m] (h : IsFermionMatter bm matter τ q)
  (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include h hf

/-- **A term raises the total height of the links by at most four.** -/
theorem sum_height_le (hp : ∀ p, (plaq p).2.steps.length = 4) (i : P ⊕ E) (x y : E ⊕ V → κ × m)
    (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    ∑ s, f (x s).1 ≤ ∑ s, f (y s).1 + 4 := by
  rw [fermionCoupling, hermitianTerm, extendL2_ketL2_apply (h.isL2Bounded_smul_add hf r _ i)] at hxy
  have key : RaisesBy 𝐁 (totalHeight f) 4 (fermionTerm b bm Λ matter τ r plaq i) ∧
      RaisesBy 𝐁 (totalHeight f) 4 (fermionTermAdjoint b bm Λ matter τ r plaq i) := by
    let _ := rankOrder r
    rcases i with p | e
    · refine ⟨RaisesBy.sum _ fun i _ ↦ (raisesBy_total_wilsonLine hf _ i i).mono (hp p).le,
        RaisesBy.sum _ fun i _ ↦ (raisesBy_total_wilsonLine hf _ i i).mono ?_⟩
      rw [Lattice.Path.steps_reverse, List.length_reverse, List.length_map]
      exact (hp p).le
    · exact ⟨(raisesBy_total_fermionHopping hf _).mono (by simp [Lattice.Path.steps]),
        (raisesBy_total_fermionHopping hf _).mono (by simp [Lattice.Path.steps])⟩
  exact ((key.1.smul _).add (key.2.smul _)) y x hxy

/-- **The terms are local on the sites of the network**, for the order of the sites. -/
theorem isLocalFor_networkSites (o : κ) (μ₀ : m) :
    letI := rankOrder (siteRank V E r)
    IsLocalFor (siteFactor (o := fun _ : E ⊕ V ↦ (o, μ₀)) (vertexParity q μ₀)
        (vertexParity_vacuum q o μ₀))
      (parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀)) (networkSites plaq)
      (fermionCoupling b bm Λ matter τ r plaq β t) := by
  have h1 := (h.isLocalFor (Λ := Λ) (plaq := plaq) (β := β) (t := t) hf r o μ₀).mono
    (fermionSites_subset plaq)
  rwa [exchange_eq_siteFactor] at h1

end IsFermionMatter

end Terms

end MatterSites

end YangMills

end LGT

end
