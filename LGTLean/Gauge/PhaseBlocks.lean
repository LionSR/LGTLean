/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseRouting

/-!
# A block factorization of the entropy for phases on a graph

Let `Λ` be a finite graph with a phase `x e ∈ U(1)` on each link, and let
`φ v = Q v · ∏ x_out / ∏ x_in` at each vertex, with fixed `Q v`. The density is `∏_v w (φ v)` with
respect to the product of Haar measures, where `e^{-β a(z)} ≤ w z ≤ b e^{-β a(z)}` and `a ≥ 0`
(`PhaseBounds a w β b`). `BlockEntropy I U K` means `Ent F ≤ K ∑_{i ∈ I} E Ent_{U i} F` for all `F`,
where `Ent_{U i}` is the entropy in the links of `U i` with the others fixed.

The theorem `phase_block_entropy`: let `Λ` be connected with degrees at most `d`, `1 ≤ k ≤ |V|`, and
`2k a(e^{it}) ≤ s` for `|t| ≤ 2π/k`. Then `BlockEntropy I U K` holds with connected sets `U i` of at
most `3(4k + 1)` links, each link in at most `3(2kd + 4)` of them, and `K` depending only on `k`,
`d`, `b`, `β s` and the Haar measure of a small arc, not on `|V|`.

The vertices are numbered such that consecutive ones are at distance at most three
(`SpanningOrder`), and auxiliary links between consecutive vertices are added (`O.augmented`). The
numbers are divided into consecutive blocks of `k` to `2k` vertices (`Grouping`). Averaging over the
auxiliary links inside a block bounds its factor from both sides (`Patch.average`), because a phase
can be spread evenly over at least `k` vertices. The remaining factors form a chain of blocks, for
which the entropy factorizes, and the auxiliary links are then replaced by paths of `Λ`
(`LGTLean/Gauge/PhaseRouting.lean`).

## Main definitions

* `LGT.Lattice.SpanningOrder.Grouping`, `LGT.Lattice.phaseFactor`, `LGT.Lattice.phaseArc`,
  `LGT.Lattice.blockRatio`.

## Main results

* `LGT.Lattice.Patch.average`, `LGT.Lattice.SpanningOrder.Grouping.blockEntropy`,
  `LGT.Lattice.phase_block_entropy`.
-/

noncomputable section

open Finset MeasureTheory Real

namespace LGT.Lattice

open AngleModel HeatBath

variable {V E : Type*} {Λ : Lattice V E}

/-- The union of two connected patches and a link from the first to the second is a connected patch.
-/
theorem Patch.join [DecidableEq V] [DecidableEq E] {S U : Finset V} {T R : Finset E}
    (h : Λ.Patch S T) (g : Λ.Patch U R) {e : E} (hs : Λ.src e ∈ S) (hu : Λ.dst e ∈ U) :
    Λ.Patch (S ∪ U) (insert e (T ∪ R)) := by
  let B := insert e (T ∪ R)
  have hb (v) (hv : v ∈ S ∪ U) : Λ.Linked B (Λ.src e) v := by
    rcases mem_union.mp hv with hv | hv
    · exact Linked.mono (h.connected _ hs _ hv) (subset_union_left.trans (subset_insert _ _))
    · exact (Linked.single Λ (mem_insert_self e _)).trans
        (Linked.mono (g.connected _ hu _ hv) (subset_union_right.trans (subset_insert _ _)))
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact ⟨mem_union_left _ hs, mem_union_right _ hu⟩
    rcases mem_union.mp hf with hf | hf
    · exact ⟨mem_union_left _ (h.ends f hf).1, mem_union_left _ (h.ends f hf).2⟩
    · exact ⟨mem_union_right _ (g.ends f hf).1, mem_union_right _ (g.ends f hf).2⟩
  · exact fun x hx y hy ↦ (hb x hx).symm.trans (hb y hy)

namespace SpanningOrder

variable [Fintype V] [DecidableEq E] {O : Λ.SpanningOrder}

local notation "X" => E ⊕ Fin (Fintype.card V - 1)

/-- The size `k` of the blocks into which the numbered vertices are divided, with `1 ≤ k ≤ |V|`. -/
structure Grouping (O : Λ.SpanningOrder) where
  /-- The size of the blocks; the last block may have up to `2k - 1` vertices. -/
  k : ℕ
  /-- The blocks are not empty. -/
  pos : 0 < k
  /-- There is at least one full block. -/
  fits : k ≤ Fintype.card V

namespace Grouping

variable (g : O.Grouping)

/-- The labels `0, …, ⌊|V|/k⌋ - 1` of the blocks. -/
def labels : Finset ℕ := range (Fintype.card V / g.k)

/-- The label of the block that contains the vertex with the number `n`: `⌊n/k⌋`, but the last label
for the remainder. -/
def index (n : ℕ) := min (n / g.k) (Fintype.card V / g.k - 1)

/-- The label of the block of the vertex `v`. -/
def label (v : V) := g.index (O.rank v)

/-- The vertices of the block `i`. -/
def sites (i : ℕ) : Finset V := univ.filter (fun v ↦ g.label v = i)

theorem label_mem (v : V) : g.label v ∈ g.labels := by
  have h : 1 ≤ Fintype.card V / g.k := (Nat.le_div_iff_mul_le g.pos).mpr (by simpa using g.fits)
  rw [labels, mem_range, label, index]
  omega

theorem site_mem (v : V) : v ∈ g.sites (g.label v) := mem_filter.mpr ⟨mem_univ _, rfl⟩

private theorem index_mono : Monotone g.index := fun _ _ h ↦
  min_le_min (Nat.div_le_div_right h) le_rfl

private theorem index_step (n : ℕ) : g.index (n + 1) ≤ g.index n + 1 := by
  have h : (n + 1) / g.k < n / g.k + 2 := by
    rw [Nat.div_lt_iff_lt_mul g.pos, add_mul, two_mul]
    have h' := Nat.lt_mul_div_succ n g.pos
    rw [mul_add, mul_one, mul_comm g.k] at h'
    have := g.pos
    omega
  unfold index
  omega

/-- Each block has at least `k` vertices. -/
theorem sites_lower {i : ℕ} (hi : i ∈ g.labels) : g.k ≤ #(g.sites i) := by
  have hn : (i + 1) * g.k ≤ Fintype.card V :=
    (Nat.le_div_iff_mul_le g.pos).mp (mem_range.mp hi)
  let A := Ico (i * g.k) ((i + 1) * g.k)
  have ht {n : ℕ} (h : n ∈ A) : n < Fintype.card V := (mem_Ico.mp h).2.trans_le hn
  have hm : Set.MapsTo O.vertex A (g.sites i) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    have h₁ := (Nat.le_div_iff_mul_le g.pos).mpr hl
    have h₂ := (Nat.div_lt_iff_lt_mul g.pos).mpr hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [label, O.rank_vertex n (ht hn), index]
    have := mem_range.mp hi
    omega
  have hinj : Set.InjOn O.vertex A := by
    intro n hn m hm h
    have := congrArg O.rank h
    rwa [O.rank_vertex _ (ht hn), O.rank_vertex _ (ht hm)] at this
  simpa [A, Nat.card_Ico, add_mul] using card_le_card_of_injOn O.vertex hm hinj

/-- Each block has at most `2k` vertices. -/
theorem sites_upper (i : ℕ) : #(g.sites i) ≤ 2 * g.k := by
  let A := Ico (i * g.k) (i * g.k + 2 * g.k)
  have hm : Set.MapsTo O.rank (g.sites i) A := by
    intro v hv
    have h := (mem_filter.mp hv).2
    rw [label, index] at h
    have hu := Nat.lt_mul_div_succ (O.rank v) g.pos
    have hn := Nat.lt_mul_div_succ (Fintype.card V) g.pos
    rw [mul_comm, add_mul, one_mul] at hu hn
    have hl := (Nat.le_div_iff_mul_le g.pos).mp
      (h ▸ min_le_left (O.rank v / g.k) (Fintype.card V / g.k - 1) :
        i ≤ O.rank v / g.k)
    refine mem_Ico.mpr ⟨hl, ?_⟩
    rcases min_choice (O.rank v / g.k) (Fintype.card V / g.k - 1) with he | he
    · rw [← h, he]
      omega
    · have hx : Fintype.card V / g.k ≤ i + 1 := by omega
      have := Nat.mul_le_mul_right g.k hx
      rw [add_mul, one_mul] at this
      have := O.lt v
      omega
  simpa [A, Nat.card_Ico] using card_le_card_of_injOn O.rank hm O.injective.injOn

/-- The labels of the blocks that contain the ends of the link `e` of the augmented lattice. -/
def incident (e : X) : Finset ℕ :=
  {g.label (O.augmented.src e), g.label (O.augmented.dst e)}

theorem card_incident (e : X) : #(g.incident e) ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

/-- The auxiliary links with both ends in the block `i`. -/
def internal (i : ℕ) : Finset X :=
  (univ.image Sum.inr).filter fun e ↦
    g.label (O.augmented.src e) = i ∧ g.label (O.augmented.dst e) = i

/-- The auxiliary links between different blocks. -/
def bridges : Finset X :=
  (univ.image Sum.inr).filter fun e ↦ g.label (O.augmented.src e) ≠ g.label (O.augmented.dst e)

theorem internal_bridges :
    g.labels.biUnion g.internal ∪ g.bridges = univ.image Sum.inr := by
  ext z
  simp only [mem_union, mem_biUnion, internal, bridges, mem_filter]
  constructor
  · rintro (⟨_, _, he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro h
    by_cases he : g.label (O.augmented.src z) = g.label (O.augmented.dst z)
    · exact Or.inl ⟨_, g.label_mem _, h, he, rfl⟩
    · exact Or.inr ⟨h, he⟩

/-- Every link of the augmented lattice is an auxiliary link inside a block, an auxiliary link
between two blocks, or a link of `Λ`. -/
theorem cover [Fintype E] :
    g.labels.biUnion g.internal ∪ (g.bridges ∪ univ.image Sum.inl) = (univ : Finset X) := by
  rw [← union_assoc, internal_bridges]
  ext z
  cases z <;> simp

private theorem labels_step (i : Fin (Fintype.card V - 1)) :
    g.label (O.augmented.src (.inr i)) = g.index i.val ∧
      g.label (O.augmented.dst (.inr i)) = g.index (i.val + 1) := by
  change g.label (O.vertex i.val) = _ ∧ g.label (O.vertex (i.val + 1)) = _
  rw [label, label, O.rank_vertex _ (by omega), O.rank_vertex _ (by omega)]
  exact ⟨rfl, rfl⟩

private theorem bridge_step {i : Fin (Fintype.card V - 1)} (hi : Sum.inr i ∈ g.bridges) :
    g.index (i.val + 1) = g.index i.val + 1 := by
  have h := (mem_filter.mp hi).2
  rw [(g.labels_step i).1, (g.labels_step i).2] at h
  have h₀ := g.index_mono (show i.val ≤ i.val + 1 from Nat.le_succ _)
  have h₁ := g.index_step i.val
  omega

/-- The label of the block that contains the target of `e`. It is injective on the auxiliary links
between blocks. -/
def position (e : X) := g.label (O.augmented.dst e)

/-- Different auxiliary links between blocks lead to different blocks. -/
theorem inj : Set.InjOn g.position g.bridges := by
  intro z hz w hw he
  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
  rw [position, position, (g.labels_step i).2, (g.labels_step j).2] at he
  have hi := g.bridge_step hz
  have hj := g.bridge_step hw
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := g.index_mono (show i.val + 1 ≤ j.val from h)
    omega
  · exact congrArg Sum.inr (Fin.ext h)
  · have := g.index_mono (show j.val + 1 ≤ i.val from h)
    omega

/-- An auxiliary link between blocks whose target is in the block `j` has its ends in the blocks
`j - 1` and `j`. -/
theorem incident_position (z : X) (hz : z ∈ g.bridges) (i : ℕ) (hi : i ∈ g.incident z) :
    i ≤ g.position z ∧ g.position z ≤ i + 1 := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  rw [incident, mem_insert, mem_singleton, (g.labels_step k).1, (g.labels_step k).2] at hi
  rw [position, (g.labels_step k).2]
  have := g.bridge_step hz
  omega

private theorem connected_aux {a b i : ℕ} (ha : a ≤ b) (hb : b < Fintype.card V)
    (h₁ : g.index a = i) (h₂ : g.index b = i) :
    O.augmented.Linked (g.internal i) (O.vertex a) (O.vertex b) := by
  induction b, ha using Nat.le_induction with
  | base => exact .refl _ _ _
  | succ b h ih =>
    have h' : g.index b = i :=
      le_antisymm ((g.index_mono (show b ≤ b + 1 by omega)).trans_eq h₂)
        (h₁.symm.le.trans (g.index_mono h))
    let j : Fin (Fintype.card V - 1) := ⟨b, by omega⟩
    have hj : Sum.inr j ∈ g.internal i := mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _), (g.labels_step j).1.trans h', (g.labels_step j).2.trans h₂⟩
    exact (ih (by omega) h').trans (Linked.single _ hj)

/-- The vertices of a block are connected by its auxiliary links. -/
theorem patch (i : ℕ) : O.augmented.Patch (g.sites i) (g.internal i) := by
  constructor
  · intro e he
    have h := (mem_filter.mp he).2
    exact ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
  · intro x hx y hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    rw [← O.vertex_rank x, ← O.vertex_rank y]
    rcases le_total (O.rank x) (O.rank y) with h | h
    · exact g.connected_aux h (O.lt y) h₁ h₂
    · exact (g.connected_aux h (O.lt x) h₂ h₁).symm

/-- A block has at most `2k` auxiliary links. -/
theorem card_internal (i : ℕ) : #(g.internal i) ≤ 2 * g.k := by
  refine le_trans (card_le_card_of_injOn O.augmented.src
    (fun e he ↦ ((g.patch i).ends e he).1) ?_) (g.sites_upper i)
  intro z hz w hw he
  obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
  change O.vertex a.val = O.vertex b.val at he
  have h := congrArg O.rank he
  rw [O.rank_vertex _ (by omega), O.rank_vertex _ (by omega)] at h
  exact congrArg Sum.inr (Fin.ext h)

/-- The sets of links in which the entropy is taken: for a block its auxiliary links, and for
another link `e` this link with the auxiliary links of the blocks at its ends. -/
def update : ℕ ⊕ X → Finset X :=
  Sum.elim g.internal fun e ↦ insert e ((g.incident e).biUnion g.internal)

variable [Fintype E] [DecidableEq V]

/-- The index set of these sets: the blocks, the auxiliary links between blocks, and the links of
`Λ`. -/
def updates := g.labels.disjSum (g.bridges ∪ (univ.image Sum.inl : Finset X))

omit [DecidableEq V] in
/-- Each of these sets has at most `4k + 1` links and connects a set of at least `k` and at most
`4k` vertices that contains all their ends. -/
theorem update_patch (a) (ha : a ∈ g.updates) :
    ∃ S, O.augmented.Patch S (g.update a) ∧ g.k ≤ #S ∧ #S ≤ 4 * g.k ∧
      #(g.update a) ≤ 4 * g.k + 1 := by
  classical
  rcases mem_disjSum.mp ha with ⟨i, hi, rfl⟩ | ⟨e, _, rfl⟩
  · have hu := g.sites_upper i
    have hm := g.card_internal i
    exact ⟨_, g.patch i, g.sites_lower hi, by omega, hm.trans (by omega)⟩
  · let i := g.label (O.augmented.src e)
    let j := g.label (O.augmented.dst e)
    have h := (g.patch i).join (g.patch j) (g.site_mem (O.augmented.src e))
      (g.site_mem (O.augmented.dst e))
    have he : g.update (Sum.inr e) = insert e (g.internal i ∪ g.internal j) := by
      simp only [update, Sum.elim_inr, incident, biUnion_insert, singleton_biUnion, i, j]
    rw [he]
    refine ⟨_, h, (g.sites_lower (g.label_mem _)).trans (card_le_card subset_union_left),
      (card_union_le _ _).trans ?_, (card_insert_le _ _).trans ?_⟩
    · have := g.sites_upper i
      have := g.sites_upper j
      omega
    · have := (card_union_le _ _).trans (add_le_add (g.card_internal i) (g.card_internal j))
      omega

variable {δ : ℕ}

/-- If the degrees of `Λ` are at most `δ`, at most `2kδ` links of `Λ` have an end in a given block.
-/
theorem raw_count (hd : ∀ v, Λ.linkDegree univ v ≤ δ) (i : ℕ) :
    #{z ∈ (univ.image Sum.inl : Finset X) | i ∈ g.incident z} ≤ 2 * g.k * δ := by
  let L (v : V) := (univ.filter fun e ↦ Λ.src e = v) ∪ (univ.filter fun e ↦ Λ.dst e = v)
  have hl (v : V) : #(L v) ≤ δ := (card_union_le _ _).trans (hd v)
  have hs : {z ∈ (univ.image Sum.inl : Finset X) | i ∈ g.incident z} ⊆
      ((g.sites i).biUnion L).image Sum.inl := by
    intro z hz
    obtain ⟨hz, hi⟩ := mem_filter.mp hz
    obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    rw [incident, mem_insert, mem_singleton] at hi
    refine mem_image_of_mem _ (mem_biUnion.mpr ?_)
    rcases hi with hi | hi
    · exact ⟨Λ.src e, mem_filter.mpr ⟨mem_univ _, hi.symm⟩,
        mem_union_left _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
    · exact ⟨Λ.dst e, mem_filter.mpr ⟨mem_univ _, hi.symm⟩,
        mem_union_right _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
  refine (card_le_card hs).trans (card_image_le.trans
    (card_biUnion_le.trans ((sum_le_sum fun v _ ↦ hl v).trans ?_)))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (g.sites_upper i)

omit [Fintype E] [DecidableEq V] in
/-- At most two auxiliary links between blocks have an end in a given block. -/
theorem bridge_count (i : ℕ) : #{z ∈ g.bridges | i ∈ g.incident z} ≤ 2 := by
  let U := {z ∈ g.bridges | i ∈ g.incident z}
  have h : Set.MapsTo g.position U (Icc i (i + 1) : Finset ℕ) := by
    intro z hz
    exact mem_Icc.mpr (g.incident_position _ (mem_filter.mp hz).1 _ (mem_filter.mp hz).2)
  have hb : Set.InjOn g.position U := fun _ hz _ hw ↦
    g.inj (mem_filter.mp hz).1 (mem_filter.mp hw).1
  refine (card_le_card_of_injOn g.position h hb).trans ?_
  rw [Nat.card_Icc]
  omega

/-- If the degrees of `Λ` are at most `δ`, each link of the augmented lattice belongs to at most
`2kδ + 4` of the sets `update`. -/
theorem overlap (hd : ∀ v, Λ.linkDegree univ v ≤ δ) (z : X) :
    #{a ∈ g.updates | z ∈ g.update a} ≤ 2 * g.k * δ + 4 := by
  let i := g.label (O.augmented.src z)
  let A := g.bridges ∪ (univ.image Sum.inl : Finset X)
  let B := A.filter (fun e ↦ i ∈ g.incident e)
  have hb : #B ≤ 2 + 2 * g.k * δ := by
    unfold B A
    rw [filter_union]
    exact (card_union_le _ _).trans (add_le_add (g.bridge_count i) (g.raw_count hd i))
  have hs : {a ∈ g.updates | z ∈ g.update a} ⊆
      insert (Sum.inl i) ((insert z B).image Sum.inr) := by
    intro a ha
    obtain ⟨ha, hz⟩ := mem_filter.mp ha
    rcases mem_disjSum.mp ha with ⟨j, _, rfl⟩ | ⟨e, he, rfl⟩
    · exact mem_insert.mpr (Or.inl (congrArg Sum.inl (mem_filter.mp hz).2.1.symm))
    · refine mem_insert_of_mem (mem_image_of_mem _ (mem_insert.mpr ?_))
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inl rfl
      obtain ⟨j, hj, h⟩ := mem_biUnion.mp hz
      have heq : i = j := (mem_filter.mp h).2.1
      exact Or.inr (mem_filter.mpr ⟨he, heq.symm ▸ hj⟩)
  refine (card_le_card hs).trans ((card_insert_le _ _).trans ?_)
  have h' := card_image_le (f := (Sum.inr : X → ℕ ⊕ X)) (s := insert z B)
  have := card_insert_le z B
  omega

end Grouping

end SpanningOrder

section Factors

variable [DecidableEq V] [Fintype E] {a : C(Circle, ℝ)} {w : Circle → ℝ} {β b : ℝ}
  (Λ : Lattice V E) (Q : V → Circle) (hw : PhaseBounds a w β b)

/-- The product `∏_{v ∈ S} w (φ v)` of the factors of the density at the vertices of `S`. -/
def phaseFactor (S : Finset V) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ ∏ v ∈ S, w (Λ.phaseField Q x v),
    continuous_finsetProd _ fun v _ ↦ hw.continuous.comp (Λ.continuous_phaseField Q v)⟩

theorem phaseFactor_pos (S : Finset V) (x) : 0 < Λ.phaseFactor Q hw S x :=
  prod_pos fun _ _ ↦ hw.pos _

/-- The product over `S` does not depend on the links without an end in `S`. -/
theorem phaseFactor_off {S : Finset V} {A : Finset E}
    (h : ∀ e ∈ A, Λ.src e ∉ S ∧ Λ.dst e ∉ S) : Off A (Λ.phaseFactor Q hw S) := by
  intro x y hxy
  refine prod_congr rfl fun v hv ↦ congrArg w ?_
  have he (s : E → V) (hs : ∀ e ∈ A, s e ∉ S) :
      (∏ e, if s e = v then x e else 1) = ∏ e, if s e = v then y e else 1 := by
    refine prod_congr rfl fun e _ ↦ ?_
    by_cases ha : e ∈ A
    · have hn : s e ≠ v := fun h ↦ hs e ha (h.symm ▸ hv)
      simp [hn]
    · rw [hxy e ha]
  rw [phaseField, phaseField, circleDivergence_eq, circleDivergence_eq,
    he Λ.src (fun e he ↦ (h e he).1), he Λ.dst (fun e he ↦ (h e he).2)]

end Factors

namespace SpanningOrder

variable [Fintype V] [DecidableEq E] {O : Λ.SpanningOrder}

local notation "X" => E ⊕ Fin (Fintype.card V - 1)

namespace Grouping

variable (g : O.Grouping) [Fintype E] [DecidableEq V]
  {a : C(Circle, ℝ)} {w : Circle → ℝ} {β b r : ℝ} {δ : ℕ}

/-- The density on the augmented lattice is the product of the factors of the blocks, and the factor
of a block depends only on the links with an end in this block. -/
theorem blocks (Q : V → Circle) (hw : PhaseBounds a w β b) :
    (hw.density O.augmented Q).Blocks g.labels g.internal g.incident
      (fun i ↦ O.augmented.phaseFactor Q hw (g.sites i)) := by
  constructor
  · exact fun i _ ↦ O.augmented.phaseFactor_pos Q hw _
  · ext x
    rw [prod_apply]
    exact (prod_fiberwise_of_maps_to (s := univ) (fun v _ ↦ g.label_mem v)
      (fun v ↦ w (O.augmented.phaseField Q x v))).symm
  · intro i _ e he j hj
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp he).2
    simpa only [incident, h₁, h₂, mem_insert, mem_singleton, or_self] using hj
  · intro i _ A h
    apply phaseFactor_off
    intro e he
    have h' := h e he
    simp only [incident, mem_insert, mem_singleton, not_or] at h'
    exact ⟨fun h ↦ h'.1 (mem_filter.mp h).2.symm, fun h ↦ h'.2 (mem_filter.mp h).2.symm⟩

/-- **The factorization from bounds on averaged blocks.** Let the degrees of `Λ` be at most `δ`.
Suppose that for each block the average of its factor over its auxiliary links lies between
`c i > 0` and `r c i`, with `r ≥ 1`. Then the density on `Λ` satisfies `BlockEntropy` with the
constant `cost (2kδ) r`, for connected sets of at most `3(4k + 1)` links that connect at least `k`
vertices, such that each link belongs to at most `3(2kδ + 4)` of them. -/
theorem blockEntropy (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (Q : V → Circle) (hw : PhaseBounds a w β b) (hd : ∀ v, Λ.linkDegree univ v ≤ δ)
    (hr : 1 ≤ r) {c : ℕ → ℝ} (hc : ∀ i ∈ g.labels, 0 < c i)
    (hb : ∀ i ∈ g.labels, ∀ x,
      let F := O.augmented.phaseFactor Q hw (g.sites i)
      c i ≤ resample (fun _ ↦ ν) (g.internal i) F x ∧
      resample (fun _ ↦ ν) (g.internal i) F x ≤ r * c i) :
    ∃ U : ℕ ⊕ X → Finset E, (hw.density Λ Q).BlockEntropy (fun _ ↦ ν)
        g.updates U (Weight.Blocks.cost (2 * g.k * δ) r) ∧
      (∀ e, #{i ∈ g.updates | e ∈ U i} ≤ 3 * (2 * g.k * δ + 4)) ∧
      ∀ i ∈ g.updates, ∃ S, Λ.Patch S (U i) ∧ g.k ≤ #S ∧
        #S ≤ 4 * g.k + 6 * (4 * g.k + 1) ∧ #(U i) ≤ 3 * (4 * g.k + 1) := by
  have ho : Off (univ.image Sum.inl : Finset X) (resample (fun _ ↦ ν)
      (g.labels.biUnion g.internal ∪ g.bridges) (hw.density O.augmented Q).val) := by
    rw [internal_bridges]
    exact O.flat ν Q hw _
  have h := (g.blocks Q hw).of_chain (fun _ ↦ ν) g.cover ho hr hc hb
    g.position id g.inj (Set.injOn_id _) g.incident_position
    (fun e _ ↦ g.card_incident e) (g.raw_count hd)
  exact O.transfer ν (zero_le_one.trans (Weight.Blocks.one_le_cost hr)) h
    (g.overlap hd) g.update_patch

end Grouping

end SpanningOrder

section Average

variable [DecidableEq V] [DecidableEq E] [Fintype E]
  {S : Finset V} {T : Finset E} {a : C(Circle, ℝ)} {w : Circle → ℝ}
  {β b δ σ : ℝ} {k : ℕ}

/-- On a connected patch with the nonempty set `S` of vertices and the set `T` of links, every
configuration can be changed on `T` such that all phases at the vertices of `S` are equal to one
number `e^{it}` with `|t| ≤ π/|S|`. -/
theorem Patch.fill (hp : Λ.Patch S T) (hs : S.Nonempty) (Q : V → Circle) (x : E → Circle) :
    ∃ y t, AgreeOff T x y ∧ |t| ≤ π / #S ∧ ∀ v ∈ S, Λ.phaseField Q y v = Circle.exp t := by
  obtain ⟨Γ, i, j, h, hi, hj, _, ⟨p⟩⟩ := hp.model hs
  let R := Λ.phaseField Q (slice j x 1) ∘ i
  let Φ := (↑(∏ v, R v) : ℂ).arg
  have hR : ∏ v, R v = Circle.exp Φ := (Circle.exp_arg _).symm
  obtain ⟨u, hu⟩ := exists_uniform_phase p hR
  refine ⟨slice j x u, Φ / #S, ?_, ?_, ?_⟩
  · intro e he
    exact (slice_outside j x u e (by simpa [← hj] using he)).symm
  · rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)
  · intro v hv
    obtain ⟨v, rfl⟩ := (hi _).mp hv
    rw [h.phaseField]
    simpa only [Fintype.card_fin] using hu v

/-- The open arc of the unit circle of the points at an angle below `δ` from `1`. -/
def phaseArc (δ : ℝ) : Set Circle := {z | arccos (z : ℂ).re < δ}

theorem isOpen_phaseArc (δ : ℝ) : IsOpen (phaseArc δ) :=
  isOpen_lt (continuous_arccos.comp (Complex.continuous_re.comp continuous_subtypeVal))
    continuous_const

/-- For `δ > 0` the arc has positive Haar measure. -/
theorem phaseArc_pos (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (hd : 0 < δ) : 0 < ν.real (phaseArc δ) :=
  ENNReal.toReal_pos ((isOpen_phaseArc δ).measure_pos ν
    ⟨1, by simpa [phaseArc] using hd⟩).ne' (measure_ne_top _ _)

omit [DecidableEq E] in
private theorem divergence_bound (Λ : Lattice V E) (t : E → ℝ)
    (ht : ∀ e ∉ T, t e = 0) (hd : 0 ≤ δ) (hb : ∀ e ∈ T, |t e| ≤ δ) (v : V) :
    |Λ.divergence t v| ≤ #T * δ := by
  rw [divergence, ← sum_sub_distrib, ← sum_subset (subset_univ T) (by
    intro e _ he
    simp [ht e he])]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he ↦
    show |(if Λ.src e = v then t e else 0) - (if Λ.dst e = v then t e else 0)| ≤ δ
      from ?_).trans ?_)
  · split_ifs <;> simp [hb e he, hd]
  · rw [sum_const, nsmul_eq_mul]

omit [DecidableEq E] in
private theorem phase_near (Λ : Lattice V E) (Q : V → Circle) {y z : E → Circle}
    {t : ℝ} {v : V} (ht : Λ.phaseField Q y v = Circle.exp t)
    (hd : 0 < δ) (h : AgreeOff T y z) (hx : ∀ e ∈ T, (y e)⁻¹ * z e ∈ phaseArc δ) :
    ∃ u : ℝ, |u| ≤ |t| + #T * δ ∧ Λ.phaseField Q z v = Circle.exp u := by
  let c (e) := (↑((y e)⁻¹ * z e) : ℂ).arg
  have hc (e) (he : e ∉ T) : c e = 0 := by simp [c, h e he]
  have he (e) (he : e ∈ T) : |c e| ≤ δ := by
    have h' := hx e he
    rw [phaseArc, Set.mem_ofPred_eq, principal_angle] at h'
    exact h'.le
  have heq : z = y * fun e ↦ Circle.exp (c e) := by
    funext e
    rw [Pi.mul_apply, show Circle.exp (c e) = (y e)⁻¹ * z e from Circle.exp_arg _,
      mul_inv_cancel_left]
  refine ⟨t + Λ.divergence c v, (abs_add_le _ _).trans
    (add_le_add le_rfl (divergence_bound Λ c hc hd.le he _)), ?_⟩
  rw [heq, phaseField_mul, ht, circleDivergence_exp, Circle.exp_add]

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- **Bounds on an averaged factor.** Let a connected patch have between `k` and `2k` vertices and
at most `2k` links, let `δ > 0` and `σ ≥ 0`, and let `a(e^{it}) ≤ σ` for `|t| ≤ π/k + 2kδ`. The
average over the links of the patch of the product of its factors is at most `b^{2k}` and at least
`μ^{2k} e^{-2kβσ}`, where `μ` is the Haar measure of the arc of angle `δ`, for all values of the
other links. -/
theorem Patch.average (hp : Λ.Patch S T) (hk : 0 < k) (hs : k ≤ #S)
    (hn : #S ≤ 2 * k) (hm : #T ≤ 2 * k) (Q : V → Circle) (hw : PhaseBounds a w β b)
    (hd : 0 < δ) (hσ : 0 ≤ σ)
    (hc : ∀ t, |t| ≤ π / k + 2 * k * δ → a (Circle.exp t) ≤ σ) (x : E → Circle) :
    let F := Λ.phaseFactor Q hw S
    ν.real (phaseArc δ) ^ (2 * k) * exp (β * -(2 * k * σ)) ≤
        resample (fun _ ↦ ν) T F x ∧ resample (fun _ ↦ ν) T F x ≤ b ^ (2 * k) := by
  let F := Λ.phaseFactor Q hw S
  have hβ := hw.coupling
  have hb := hw.one_le
  constructor
  · obtain ⟨y, t, hy, ht, hq⟩ := hp.fill (card_pos.mp (hk.trans_le hs)) Q x
    refine resample_ge_of_near ν (isOpen_phaseArc δ) hm
      (fun z ↦ (Λ.phaseFactor_pos Q hw S z).le) hy (exp_pos _).le ?_
    intro z hz hnear
    have hm' : (#T : ℝ) ≤ 2 * k := by exact_mod_cast hm
    have hn' : (#S : ℝ) ≤ 2 * k := by exact_mod_cast hn
    have hcost (v : V) (hv : v ∈ S) : a (Λ.phaseField Q z v) ≤ σ := by
      obtain ⟨u, hu, he⟩ := phase_near Λ Q (hq v hv) hd hz hnear
      rw [he]
      apply hc u
      exact hu.trans (add_le_add (ht.trans (div_le_div_of_nonneg_left pi_pos.le
        (by positivity) (by exact_mod_cast hs))) (mul_le_mul_of_nonneg_right hm' hd.le))
    have hsum : ∑ v ∈ S, a (Λ.phaseField Q z v) ≤ 2 * k * σ := by
      refine (sum_le_sum hcost).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn' hσ
    refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hsum) hβ)) ?_
    rw [← sum_neg_distrib, mul_sum, exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun _ _ ↦ (hw.bounds _).1
  · have hu : F ≤ (b ^ (2 * k)) • (1 : C(E → Circle, ℝ)) := by
      refine ContinuousMap.le_def.mpr fun z ↦ ?_
      rw [smul_apply, smul_eq_mul, one_apply, mul_one]
      have hle (v : V) : w (Λ.phaseField Q z v) ≤ b :=
        (hw.bounds _).2.trans (mul_le_of_le_one_right (zero_le_one.trans hb)
          (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ (neg_nonpos.mpr (hw.nonneg _)))))
      refine le_trans (prod_le_prod₀ (s := S) (fun _ _ ↦ (hw.pos _).le) (fun v _ ↦ hle v)) ?_
      rw [prod_const]
      exact pow_le_pow_right₀ hb hn
    have h := resample_mono (fun _ ↦ ν) T hu
    rw [map_smul, resample_fixed _ (Off.one _)] at h
    simpa using (ContinuousMap.le_def.mp h x)

/-- The ratio `b^{2k} / μ^{2k}` of the two bounds without the factor of the coupling, where `μ` is
the Haar measure of the arc of angle `π / (2k²)`. -/
def blockRatio (b : ℝ) (k : ℕ) : ℝ :=
  b ^ (2 * k) / ν.real (phaseArc (π / (2 * (k : ℝ) ^ 2))) ^ (2 * k)

theorem one_le_blockRatio (hb : 1 ≤ b) (hk : 0 < k) : 1 ≤ blockRatio ν b k := by
  have hp := phaseArc_pos ν (show 0 < π / (2 * (k : ℝ) ^ 2) by positivity)
  rw [blockRatio, one_le_div (by positivity)]
  exact (pow_le_one₀ hp.le measureReal_le_one).trans (one_le_pow₀ hb)

/-- **Entropy factorization into connected blocks.** Let `Λ` be finite and connected, with degrees
at most `d`, let `1 ≤ k ≤ |V|` and `s ≥ 0`, and let `2k a(e^{it}) ≤ s` for `|t| ≤ 2π/k`. Then the
density satisfies `BlockEntropy` with the constant `cost (2kd) (blockRatio ν b k · e^{βs})` for
connected sets of at most `3(4k + 1)` links that connect at least `k` and at most `4k + 6(4k + 1)`
vertices, such that each link belongs to at most `3(2kd + 4)` of them. None of the constants depends
on the number of vertices. -/
theorem phase_block_entropy [Fintype V] {r : V} {d : ℕ} {s : ℝ}
    (p : ∀ v, Λ.Path v r) (hd : ∀ v, Λ.linkDegree univ v ≤ d)
    (hk : 0 < k) (hn : k ≤ Fintype.card V) (hs : 0 ≤ s)
    (ha : ∀ t, |t| ≤ 2 * π / k → 2 * k * a (Circle.exp t) ≤ s)
    (Q : V → Circle) (hw : PhaseBounds a w β b) :
    let K := Weight.Blocks.cost (2 * k * d) (blockRatio ν b k * exp (β * s))
    ∃ (I : Finset (ℕ ⊕ E ⊕ Fin (Fintype.card V - 1)))
      (U : ℕ ⊕ E ⊕ Fin (Fintype.card V - 1) → Finset E),
      (hw.density Λ Q).BlockEntropy (fun _ ↦ ν) I U K ∧
      (∀ e, #{i ∈ I | e ∈ U i} ≤ 3 * (2 * k * d + 4)) ∧
      ∀ i ∈ I, ∃ S, Λ.Patch S (U i) ∧ k ≤ #S ∧
        #S ≤ 4 * k + 6 * (4 * k + 1) ∧ #(U i) ≤ 3 * (4 * k + 1) := by
  obtain ⟨O, _⟩ := SpanningOrder.exists_of_paths p
  let g : O.Grouping := ⟨k, hk, hn⟩
  let q := π / (2 * (k : ℝ) ^ 2)
  let c := ν.real (phaseArc q) ^ (2 * k) * exp (β * -s)
  have hq : 0 < q := by unfold q; positivity
  have hv := phaseArc_pos ν hq
  have hc : 0 < c := by unfold c; positivity
  have hr : 1 ≤ blockRatio ν b k * exp (β * s) :=
    one_le_mul_of_one_le_of_one_le (one_le_blockRatio ν hw.one_le hk)
      (one_le_exp_iff.mpr (mul_nonneg hw.coupling hs))
  refine ⟨g.updates, g.blockEntropy ν Q hw hd hr (c := fun _ ↦ c) (fun _ _ ↦ hc) ?_⟩
  intro i hi x
  have hcost (t) (ht : |t| ≤ π / k + 2 * k * q) : a (Circle.exp t) ≤ s / (2 * k) := by
    rw [show π / k + 2 * k * q = 2 * π / k by unfold q; field_simp; ring] at ht
    exact (le_div_iff₀' (by positivity)).mpr (ha t ht)
  have h := (g.patch i).average ν hk (g.sites_lower hi) (g.sites_upper i)
    (g.card_internal i) Q hw hq (div_nonneg hs (by positivity)) hcost x
  rw [mul_div_cancel₀ _ (show 2 * (k : ℝ) ≠ 0 by positivity)] at h
  have he : blockRatio ν b k * exp (β * s) * c = b ^ (2 * k) := by
    change b ^ (2 * k) / ν.real (phaseArc q) ^ (2 * k) * exp (β * s) *
      (ν.real (phaseArc q) ^ (2 * k) * exp (β * -s)) = _
    rw [mul_neg, exp_neg]
    field_simp
  exact ⟨h.1, h.2.trans_eq he.symm⟩

end Average

end LGT.Lattice
