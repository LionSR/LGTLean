/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.Leafless
import LGTLean.Gauge.PathVertices
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sets of links without a loose end, and the girth of a lattice

In the strong-coupling limit the electric energy of a gauge-invariant state of a pure lattice
gauge theory is carried by its excited links, those with a nontrivial representation. At a vertex
with exactly one excited link end there is no invariant tensor, so the excited links form a set
`S` in which **no vertex has degree one**, a loop counting twice (`LGT.Lattice.IsLeafless`). Unlike
the support of a divergence-free abelian flux, such a set need not be bridgeless: two cycles
joined by a line of links are leafless. This file proves the combinatorial facts that bound the
number of excited links from below.

* **A nonempty leafless set contains a cycle**, a closed path of positive length that follows no
  link twice (`LGT.Lattice.IsLeafless.exists_closed_path`), and the links of such a closed path are
  leafless (`LGT.Lattice.Path.isLeafless_links`). So the least number of links of a nonempty
  leafless set is the **girth** of the lattice, the least length of a cycle
  (`LGT.Lattice.IsLeafless.girth_le_card`, `LGT.Lattice.exists_isLeafless_card_eq_girth`).
* On a lattice without loops, without two links joining the same two vertices and without
  triangles (`LGT.Lattice.IsTriangleFree`), a nonempty leafless set has **at least four links**
  (`LGT.Lattice.IsTriangleFree.four_le_card`), and the girth is four as soon as there is a cycle
  of four links (`LGT.Lattice.IsTriangleFree.girth_eq_four`). A function of the vertices with
  values in `ZMod n`, `n ≠ 1, 3`, that increases by one along every link excludes loops and
  triangles (`LGT.Lattice.IsTriangleFree.of_potential`).

The square and hypercubic lattices are treated in `LGTLean/Gauge/Lattices/Girth.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1135: the strong-coupling
vacuum has no excited link, every excited link raises the energy by the Casimir, and the Gauss law
restricts the excited links to closed lines or lines between charges. The combinatorial statements
are not spelled out there.

This file mentions only graphs; it belongs in QICLean or Mathlib with `LGT.Lattice` once the
interface of lattices is settled there.

## Main definitions

* `LGT.Lattice.linkDegree` — the number of ends at a vertex of the links of a set. The set is
  leafless when no vertex has degree one (`LGT.Lattice.isLeafless_iff_linkDegree_ne_one`).
* `LGT.Lattice.girth` — the least length of a cycle, zero if there is none.
* `LGT.Lattice.Joins` — a link joins two vertices, in either direction.
* `LGT.Lattice.IsTriangleFree` — no loops, no double links and no triangles.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-! ### Links joining two vertices -/

/-- The link `e` joins `v` to `w`, followed forwards or backwards. -/
def Joins (e : E) (v w : V) : Prop :=
  (Λ.src e = v ∧ Λ.dst e = w) ∨ (Λ.dst e = v ∧ Λ.src e = w)

variable {Λ}

theorem Joins.symm {e : E} {v w : V} (h : Λ.Joins e v w) : Λ.Joins e w v := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inr ⟨h₂, h₁⟩
  · exact .inl ⟨h₂, h₁⟩

/-- The two vertices a link joins are determined up to order. -/
theorem Joins.eq_or_eq {e : E} {v w v' w' : V} (h : Λ.Joins e v w) (h' : Λ.Joins e v' w') :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-! ### Leafless sets -/

variable (Λ)

/-- **The degree of a vertex in a set of links**: the number of ends at `v` of the links of `S`,
the outgoing links plus the incoming ones. A loop at `v` counts twice. -/
def linkDegree [DecidableEq V] (S : Finset E) (v : V) : ℕ :=
  (S.filter (Λ.src · = v)).card + (S.filter (Λ.dst · = v)).card

variable {Λ}

@[simp]
theorem linkDegree_empty [DecidableEq V] (v : V) : Λ.linkDegree ∅ v = 0 := by
  simp [linkDegree]

theorem linkDegree_insert [DecidableEq V] [DecidableEq E] {S : Finset E} {e : E} (he : e ∉ S)
    (v : V) : Λ.linkDegree (insert e S) v =
      Λ.linkDegree S v + ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then 1 else 0) := by
  simp only [linkDegree, Finset.filter_insert]
  split_ifs <;> simp [he] <;> omega

/-- **A link of a leafless set does not end alone**: at each of its ends, unless it is a loop,
another link of the set arrives. -/
theorem IsLeafless.exists_ne_joins {S : Finset E} (hS : Λ.IsLeafless (· ∈ S)) {e : E}
    (he : e ∈ S) {v w : V} (hj : Λ.Joins e v w) (hvw : v ≠ w) :
    ∃ f ∈ S, f ≠ e ∧ ∃ z, Λ.Joins f v z := by
  obtain ⟨f, hfe, hf, h⟩ := hS v e he (by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Ne.symm hvw])
  exact ⟨f, hf, hfe, h.elim (fun h ↦ ⟨_, .inl ⟨h, rfl⟩⟩) fun h ↦ ⟨_, .inr ⟨h, rfl⟩⟩⟩

/-- **A finite set of links is leafless exactly when no vertex has degree one in it.** -/
theorem isLeafless_iff_linkDegree_ne_one [DecidableEq V] {S : Finset E} :
    Λ.IsLeafless (· ∈ S) ↔ ∀ v, Λ.linkDegree S v ≠ 1 := by
  constructor
  · intro hS v h
    have key : ∀ e ∈ S, Λ.src e = v ∨ Λ.dst e = v →
        (∀ f ∈ S, f ≠ e → Λ.src f ≠ v ∧ Λ.dst f ≠ v) → ¬ (Λ.src e = v ↔ Λ.dst e = v) → False :=
      fun e he _ hu hv ↦ by
        obtain ⟨f, hfe, hf, h⟩ := hS v e he hv
        exact h.elim (hu f hf hfe).1 (hu f hf hfe).2
    rw [linkDegree, Nat.add_eq_one_iff] at h
    rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;>
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h₁ <;>
      have h₂ := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h₀) <;>
      obtain ⟨heS, hev⟩ := Finset.mem_filter.mp (he.symm ▸ Finset.mem_singleton_self e)
    · refine key e heS (.inr hev) (fun f hf hne ↦ ⟨h₂ hf, fun hfv ↦ hne ?_⟩)
        fun h ↦ h₂ heS (h.mpr hev)
      exact Finset.mem_singleton.mp (he ▸ Finset.mem_filter.mpr ⟨hf, hfv⟩)
    · refine key e heS (.inl hev) (fun f hf hne ↦ ⟨fun hfv ↦ hne ?_, h₂ hf⟩)
        fun h ↦ h₂ heS (h.mp hev)
      exact Finset.mem_singleton.mp (he ▸ Finset.mem_filter.mpr ⟨hf, hfv⟩)
  · intro h v e he hv
    by_contra! hne
    refine h v ?_
    by_cases hs : Λ.src e = v
    · have hd : Λ.dst e ≠ v := by tauto
      rw [linkDegree, Finset.card_eq_one.mpr ⟨e, ?_⟩, Finset.card_eq_zero.mpr ?_]
      · refine Finset.filter_eq_empty_iff.mpr fun f hf hfv ↦ ?_
        rcases eq_or_ne f e with rfl | hfe
        · exact hd hfv
        · exact (hne f hfe hf).2 hfv
      · ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hf ↦ by_contra fun hfe ↦ (hne f hfe hf.1).1 hf.2,
          by rintro rfl; exact ⟨he, hs⟩⟩
    · have hd : Λ.dst e = v := by tauto
      rw [linkDegree, Finset.card_eq_zero.mpr ?_, Finset.card_eq_one.mpr ⟨e, ?_⟩]
      · ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hf ↦ by_contra fun hfe ↦ (hne f hfe hf.1).2 hf.2,
          by rintro rfl; exact ⟨he, hd⟩⟩
      · refine Finset.filter_eq_empty_iff.mpr fun f hf hfv ↦ ?_
        rcases eq_or_ne f e with rfl | hfe
        · exact hs hfv
        · exact (hne f hfe hf).1 hfv

/-! ### Cycles -/

namespace Path

variable [DecidableEq V] [DecidableEq E]

/-- The ends of the links of a path are vertices of the path. -/
theorem mem_vertices_of_joins : ∀ {x y : V} (p : Λ.Path x y) {f : E}, f ∈ p.links →
    ∀ {v w : V}, Λ.Joins f v w → v ∈ p.vertices
  | _, _, nil _, _, hf, _, _, _ => by simp [links] at hf
  | _, _, forward e p, f, hf, v, w, hj => by
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem p.fst_mem_vertices
    · exact Finset.mem_insert_of_mem (p.mem_vertices_of_joins hf hj)
  | _, _, backward e p, f, hf, v, w, hj => by
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Finset.mem_insert_of_mem p.fst_mem_vertices
      · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (p.mem_vertices_of_joins hf hj)

omit [DecidableEq V] in
/-- A link prepended to a path. -/
theorem exists_prepend {f : E} {z x : V} (hj : Λ.Joins f z x) {y : V} (p : Λ.Path x y) :
    ∃ q : Λ.Path z y, q.links = insert f p.links ∧ q.length = p.length + 1 := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.forward f p, rfl, rfl⟩
  · exact ⟨.backward f p, rfl, rfl⟩

omit [DecidableEq V] in
theorem links_card_of_insert {x y : V} {p : Λ.Path x y} {e : E}
    (h : (insert e p.links).card = p.length + 1) : e ∉ p.links ∧ p.links.card = p.length := by
  have hle := p.card_links_le_length
  by_cases he : e ∈ p.links
  · rw [Finset.insert_eq_of_mem he] at h
    omega
  · rw [Finset.card_insert_of_notMem he] at h
    exact ⟨he, by omega⟩

/-- **A path without repeated links, cut at a vertex it visits**: the first part is a path without
repeated links along links of the path. -/
theorem exists_initial : ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length →
    ∀ {z : V}, z ∈ p.vertices →
      ∃ q : Λ.Path x z, q.links ⊆ p.links ∧ q.links.card = q.length
  | _, _, nil v, _, z, hz => by
    obtain rfl : z = v := by simpa [vertices] using hz
    exact ⟨.nil z, by simp [links], rfl⟩
  | _, _, forward e p, hp, z, hz => by
    obtain ⟨he, hp'⟩ := links_card_of_insert hp
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨.nil _, by simp [links], rfl⟩
    · obtain ⟨q, hq, hq'⟩ := p.exists_initial hp' hz
      refine ⟨.forward e q, Finset.insert_subset_insert _ hq, ?_⟩
      rw [links, length, Finset.card_insert_of_notMem fun h ↦ he (hq h), hq']
  | _, _, backward e p, hp, z, hz => by
    obtain ⟨he, hp'⟩ := links_card_of_insert hp
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨.nil _, by simp [links], rfl⟩
    · obtain ⟨q, hq, hq'⟩ := p.exists_initial hp' hz
      refine ⟨.backward e q, Finset.insert_subset_insert _ hq, ?_⟩
      rw [links, length, Finset.card_insert_of_notMem fun h ↦ he (hq h), hq']

omit [DecidableEq V] in
/-- Two vertices joined by a path are joined by a path without repeated links, stated from `y` to
`x` for the induction. -/
private theorem exists_card_links_eq_aux : ∀ {x y : V} (_ : Λ.Path x y),
    ∃ q : Λ.Path y x, q.links.card = q.length
  | _, _, nil v => ⟨.nil v, rfl⟩
  | _, _, forward e p => by
    classical
    obtain ⟨q, hq⟩ := exists_card_links_eq_aux p
    by_cases h : Λ.src e ∈ q.vertices
    · obtain ⟨q', -, h'⟩ := q.exists_initial hq h
      exact ⟨q', h'⟩
    · have he : e ∉ q.links := fun he ↦ h (q.mem_vertices_of_joins he (.inl ⟨rfl, rfl⟩))
      refine ⟨q.append (.backward e (.nil _)), ?_⟩
      rw [links_append, length_append, links, links, length, length, Finset.union_insert,
        Finset.union_empty, Finset.card_insert_of_notMem he, hq]
  | _, _, backward e p => by
    classical
    obtain ⟨q, hq⟩ := exists_card_links_eq_aux p
    by_cases h : Λ.dst e ∈ q.vertices
    · obtain ⟨q', -, h'⟩ := q.exists_initial hq h
      exact ⟨q', h'⟩
    · have he : e ∉ q.links := fun he ↦ h (q.mem_vertices_of_joins he (.inr ⟨rfl, rfl⟩))
      refine ⟨q.append (.forward e (.nil _)), ?_⟩
      rw [links_append, length_append, links, links, length, length, Finset.union_insert,
        Finset.union_empty, Finset.card_insert_of_notMem he, hq]

omit [DecidableEq V] in
/-- **Two vertices joined by a path are joined by a path that follows no link twice.** -/
theorem exists_card_links_eq {x y : V} (p : Λ.Path x y) :
    ∃ q : Λ.Path x y, q.links.card = q.length :=
  exists_card_links_eq_aux p.reverse

/-- **The degrees of a path without repeated links**: every vertex has an even number of link
ends on the path, plus one for each of the two ends of the path at that vertex. -/
theorem linkDegree_links_mod_two : ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length →
    ∀ v, Λ.linkDegree p.links v % 2 =
      ((if x = v then 1 else 0) + if y = v then 1 else 0) % 2
  | _, _, nil w, _, v => by
    rw [links, linkDegree_empty]
    split_ifs <;> rfl
  | _, _, forward e p, hp, v => by
    obtain ⟨he, hp'⟩ := links_card_of_insert hp
    have ih := p.linkDegree_links_mod_two hp' v
    rw [links, linkDegree_insert he]
    split_ifs at ih ⊢ <;> omega
  | _, _, backward e p, hp, v => by
    obtain ⟨he, hp'⟩ := links_card_of_insert hp
    have ih := p.linkDegree_links_mod_two hp' v
    rw [links, linkDegree_insert he]
    split_ifs at ih ⊢ <;> omega

omit [DecidableEq V] in
/-- **The links of a cycle are leafless**: a closed path that follows no link twice has an even
number of link ends at every vertex. -/
theorem isLeafless_links {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length) :
    Λ.IsLeafless (· ∈ p.links) := by
  classical
  refine isLeafless_iff_linkDegree_ne_one.mpr fun v h ↦ ?_
  have := p.linkDegree_links_mod_two hp v
  rw [h] at this
  split_ifs at this

end Path

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
/-- **A nonempty leafless set of links contains a cycle**: a closed path of positive length that
follows no link twice and only links of the set. A path along the set that visits no vertex twice
can be continued at its start by another link of the set, and either stays such a path or closes;
the first case cannot go on for more steps than the set has links. -/
theorem IsLeafless.exists_closed_path {S : Finset E} (hS : Λ.IsLeafless (· ∈ S))
    (hne : S.Nonempty) :
    ∃ (x : V) (p : Λ.Path x x), 0 < p.length ∧ p.links.card = p.length ∧ p.links ⊆ S := by
  classical
  by_contra! hno
  -- a path along `S` whose first link, joining `x` to `x'`, is followed by `p`
  have key : ∀ n : ℕ, ∃ (x x' y : V) (e : E) (p : Λ.Path x' y), Λ.Joins e x x' ∧
      e ∉ p.links ∧ p.links.card = p.length ∧ insert e p.links ⊆ S ∧ x ∉ p.vertices ∧
      p.length = n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨e, he⟩ := hne
      refine ⟨Λ.src e, Λ.dst e, Λ.dst e, e, .nil _, .inl ⟨rfl, rfl⟩, by simp [Path.links], rfl,
        by simpa [Path.links] using he, ?_, rfl⟩
      intro h
      have h' : Λ.src e = Λ.dst e := by simpa [Path.vertices] using h
      obtain ⟨q, hq, hq'⟩ := Path.exists_prepend
        (show Λ.Joins e (Λ.src e) (Λ.src e) from .inl ⟨rfl, h'.symm⟩) (.nil (Λ := Λ) (Λ.src e))
      refine hno _ q (by omega) ?_ ?_
      · rw [hq, hq']; simp [Path.links, Path.length]
      · rw [hq]; simpa [Path.links] using he
    | succ n ih =>
      obtain ⟨x, x', y, e, p, hj, hep, hp, hsub, hxp, hn⟩ := ih
      have hxx' : x ≠ x' := fun h ↦ hxp (h ▸ p.fst_mem_vertices)
      obtain ⟨f, hfS, hfe, z, hfz⟩ :=
        hS.exists_ne_joins (hsub (Finset.mem_insert_self _ _)) hj hxx'
      have hfp : f ∉ p.links := fun h ↦ hxp (p.mem_vertices_of_joins h hfz)
      obtain ⟨q, hq, hq'⟩ := Path.exists_prepend hj p
      have hqc : q.links.card = q.length := by
        rw [hq, hq', Finset.card_insert_of_notMem hep, hp]
      have hfq : f ∉ q.links := by rw [hq]; simp [hfe, hfp]
      have hqS : q.links ⊆ S := hq ▸ hsub
      refine ⟨z, x, y, f, q, hfz.symm, hfq, hqc, Finset.insert_subset hfS hqS, fun hz ↦ ?_,
        by omega⟩
      -- the link `f` closes the path from `x` to `z` along `q`
      obtain ⟨r, hr, hr'⟩ := q.exists_initial hqc hz
      obtain ⟨c, hc, hc'⟩ := Path.exists_prepend hfz.symm r
      refine hno z c (by omega) ?_ ?_
      · rw [hc, hc', Finset.card_insert_of_notMem fun h ↦ hfq (hr h), hr']
      · rw [hc]
        exact Finset.insert_subset hfS (hr.trans hqS)
  obtain ⟨x, x', y, e, p, -, hep, hp, hsub, -, hn⟩ := key S.card
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hep] at this
  omega

/-! ### The girth -/

omit [DecidableEq V] in
variable (Λ) in
/-- **The girth of a lattice**: the least length of a cycle, a closed path of positive length
that follows no link twice; zero on a lattice without cycles. A loop is a cycle of length one and
two links joining the same two vertices form a cycle of length two. -/
noncomputable def girth : ℕ :=
  sInf {n | ∃ (x : V) (p : Λ.Path x x), 0 < p.length ∧ p.links.card = p.length ∧ p.length = n}

omit [DecidableEq V] in
/-- **A nonempty leafless set has at least as many links as the girth.** -/
theorem IsLeafless.girth_le_card {S : Finset E} (hS : Λ.IsLeafless (· ∈ S))
    (hne : S.Nonempty) :
    Λ.girth ≤ S.card := by
  classical
  obtain ⟨x, p, h₀, h₁, h₂⟩ := hS.exists_closed_path hne
  have h : Λ.girth ≤ p.length := Nat.sInf_le ⟨x, p, h₀, h₁, rfl⟩
  exact h.trans (h₁ ▸ Finset.card_le_card h₂)

omit [DecidableEq V] in
/-- The girth of a lattice with a cycle is attained by a cycle. -/
theorem exists_length_eq_girth {x : V} {p : Λ.Path x x} (h₀ : 0 < p.length)
    (h₁ : p.links.card = p.length) :
    ∃ (y : V) (q : Λ.Path y y), 0 < q.length ∧ q.links.card = q.length ∧ q.length = Λ.girth :=
  Nat.sInf_mem (s := {n | ∃ (x : V) (p : Λ.Path x x),
    0 < p.length ∧ p.links.card = p.length ∧ p.length = n}) ⟨_, x, p, h₀, h₁, rfl⟩

omit [DecidableEq V] in
/-- **The bound by the girth is sharp**: on a lattice with a cycle, some nonempty leafless set has
exactly as many links as the girth. -/
theorem exists_isLeafless_card_eq_girth {x : V} {p : Λ.Path x x} (h₀ : 0 < p.length)
    (h₁ : p.links.card = p.length) :
    ∃ S : Finset E, S.Nonempty ∧ Λ.IsLeafless (· ∈ S) ∧ S.card = Λ.girth := by
  classical
  obtain ⟨y, q, hq₀, hq₁, hq₂⟩ := exists_length_eq_girth h₀ h₁
  exact ⟨q.links, Finset.card_pos.mp (by omega), q.isLeafless_links hq₁, by omega⟩

omit [DecidableEq V] in
/-- A lattice with a nonempty leafless set has positive girth. -/
theorem IsLeafless.girth_pos {S : Finset E} (hS : Λ.IsLeafless (· ∈ S))
    (hne : S.Nonempty) :
    0 < Λ.girth := by
  classical
  obtain ⟨x, p, h₀, h₁, -⟩ := hS.exists_closed_path hne
  obtain ⟨y, q, hq₀, -, hq₂⟩ := exists_length_eq_girth h₀ h₁
  omega

/-! ### Lattices without triangles -/

omit [DecidableEq V] [DecidableEq E] in
variable (Λ) in
/-- **A lattice without cycles of fewer than four links**: no loops, no two links joining the
same two vertices, and no triangles. -/
structure IsTriangleFree : Prop where
  /-- No link is a loop. -/
  ne : ∀ {e : E} {v w : V}, Λ.Joins e v w → v ≠ w
  /-- Two vertices are joined by at most one link. -/
  unique : ∀ {e f : E} {v w : V}, Λ.Joins e v w → Λ.Joins f v w → e = f
  /-- No three links form a triangle. -/
  triangle : ∀ {e f g : E} {u v w : V}, Λ.Joins e u v → Λ.Joins f v w → ¬ Λ.Joins g w u

namespace IsTriangleFree

omit [DecidableEq V] [DecidableEq E] in
/-- **A height function excludes loops and triangles**: if a function of the vertices with values
in `ZMod n` increases by one along every link, a closed path of length one or three would give
`±1 = 0` or `±3 = 0` in `ZMod n`, so there is none for `n ≠ 1, 3`. The case `n = 2` is a bipartite
lattice, `n = 0` a height function with integer values. -/
theorem of_potential {n : ℕ} (h1 : n ≠ 1) (h3 : n ≠ 3) (φ : V → ZMod n)
    (hφ : ∀ e, φ (Λ.dst e) = φ (Λ.src e) + 1)
    (hu : ∀ e f, ({Λ.src e, Λ.dst e} : Set V) = {Λ.src f, Λ.dst f} → e = f) :
    Λ.IsTriangleFree := by
  have h1' : (1 : ZMod n) ≠ 0 := fun h ↦ h1 <| by
    simpa using (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast h)
  have h3' : (3 : ZMod n) ≠ 0 := fun h ↦ by
    have := (Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 n).mp (by exact_mod_cast h))
    omega
  have hj : ∀ {e v w}, Λ.Joins e v w → φ w = φ v + 1 ∨ φ v = φ w + 1 := by
    rintro e v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl (hφ e)
    · exact .inr (hφ e)
  refine ⟨fun {e v w} h hvw ↦ ?_, fun {e f v w} he hf ↦ hu e f ?_, fun {e f g u v w} he hf hg ↦ ?_⟩
  · subst hvw
    rcases hj h with h | h <;> exact h1' (by linear_combination -h)
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [h₁, h₂] <;> exact Set.pair_comm _ _
  · rcases hj he with h | h <;> rcases hj hf with h' | h' <;> rcases hj hg with h'' | h''
    · exact h3' (by linear_combination -h - h' - h'')
    · exact h1' (by linear_combination -h - h' + h'')
    · exact h1' (by linear_combination -h + h' - h'')
    · exact h1' (by linear_combination h - h' - h'')
    · exact h1' (by linear_combination h - h' - h'')
    · exact h1' (by linear_combination -h + h' - h'')
    · exact h1' (by linear_combination -h - h' + h'')
    · exact h3' (by linear_combination -h - h' - h'')

omit [DecidableEq V] [DecidableEq E] in
/-- **On a lattice without triangles a nonempty leafless set has at least four links.** A link of
the set is continued at both of its ends, and one of the continuations once more; the four links
are distinct, since a coincidence would make a double link or a triangle. -/
theorem four_le_card (h : Λ.IsTriangleFree) {S : Finset E} (hS : Λ.IsLeafless (· ∈ S))
    (hne : S.Nonempty) : 4 ≤ S.card := by
  classical
  obtain ⟨e, he⟩ := hne
  have hj : Λ.Joins e (Λ.src e) (Λ.dst e) := .inl ⟨rfl, rfl⟩
  generalize Λ.src e = x at hj
  generalize Λ.dst e = y at hj
  have hxy := h.ne hj
  obtain ⟨f, hf, hfe, a, hfa⟩ := hS.exists_ne_joins he hj hxy
  obtain ⟨g, hg, hge, b, hgb⟩ := hS.exists_ne_joins he hj.symm hxy.symm
  have hxa := h.ne hfa
  have hyb := h.ne hgb
  have hay : a ≠ y := fun hay ↦ hfe (h.unique (hay ▸ hfa) hj)
  have hbx : b ≠ x := fun hbx ↦ hge (h.unique (hbx ▸ hgb) hj.symm)
  have hab : a ≠ b := fun hab ↦ h.triangle hj hgb (hab ▸ hfa.symm)
  obtain ⟨k, hk, hkf, c, hkc⟩ := hS.exists_ne_joins hf hfa.symm hxa.symm
  have hfg : f ≠ g := by
    rintro rfl
    rcases hfa.eq_or_eq hgb with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hxy h₁
    · exact hbx h₁.symm
  have hke : k ≠ e := by
    rintro rfl
    rcases hkc.eq_or_eq hj with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hxa h₁.symm
    · exact hay h₁
  have hkg : k ≠ g := by
    rintro rfl
    rcases hkc.eq_or_eq hgb with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hay h₁
    · exact hab h₁
  have hcard : ({e, f, g, k} : Finset E).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hfe.symm, hge.symm, hke.symm]),
      Finset.card_insert_of_notMem (by simp [hfg, hkf.symm]),
      Finset.card_insert_of_notMem (by simp [hkg.symm]), Finset.card_singleton]
  rw [← hcard]
  exact Finset.card_le_card (by simp [Finset.insert_subset_iff, he, hf, hg, hk])

omit [DecidableEq V] in
/-- **A lattice without triangles and with a cycle of four links has girth four.** -/
theorem girth_eq_four (h : Λ.IsTriangleFree) {x : V} {p : Λ.Path x x} (h₀ : p.length = 4)
    (h₁ : p.links.card = 4) : Λ.girth = 4 := by
  classical
  obtain ⟨S, hne, hS, hcard⟩ := exists_isLeafless_card_eq_girth (p := p) (by omega) (by omega)
  refine le_antisymm ?_ (hcard ▸ h.four_le_card hS hne)
  have := (p.isLeafless_links (by omega)).girth_le_card (Finset.card_pos.mp (by omega))
  omega

end IsTriangleFree

end Lattice

end LGT
