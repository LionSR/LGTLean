/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicSquareCount
import LGTLean.Gauge.SquareMatter

/-!
# The unit cubes of the lattice `(ℤ/L)^d` as cells

The cube `b` has the vertices `b + {0, 1}^d`, the links between them and their plaquettes.

* `LGT.Hypercubic.squares`: the lattice as a graph with square plaquettes in the sense of
  `LGT.Squares`; `LGT.Hypercubic.isUniform`: each link is in `2 (d - 1)` plaquettes and each vertex
  in `2 d (d - 1)`.
* `LGT.Hypercubic.cubes`: the unit cubes as cells, for `d ≥ 2`. The links of a cube hang together
  through its plaquettes, and so do its vertices.
* `LGT.Hypercubic.card_cubes_le`: a vertex is in at most `2 ^ d` cubes, a link in `2 ^ (d - 1)`.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

variable {L d : ℕ}

/-- The links of the lattice. -/
abbrev Link (L d : ℕ) : Type := (Fin d → ZMod L) × Fin d

/-- The plaquettes of the lattice. -/
abbrev Square (L d : ℕ) : Type := (Fin d → ZMod L) × Plane d

/-- The unit vector. -/
def unit (L : ℕ) {d : ℕ} (μ : Fin d) : Fin d → ZMod L := Pi.single μ 1

@[simp] theorem unit_self (μ : Fin d) : unit L μ μ = 1 := Pi.single_eq_same _ _

theorem unit_of_ne {μ i : Fin d} (h : i ≠ μ) : unit L μ i = 0 := Pi.single_eq_of_ne h _

/-- **The lattice `(ℤ/L)^d` as a graph with square plaquettes.** -/
def squares (L d : ℕ) [Fact (1 < L)] : Squares (Fin d → ZMod L) (Link L d) (Square L d) where
  src := (hypercubicTorus L d).src
  dst := (hypercubicTorus L d).dst
  link p := ![(p.1, p.2.val.1), (p.1 + unit L p.2.val.1, p.2.val.2),
    (p.1 + unit L p.2.val.2, p.2.val.1), (p.1, p.2.val.2)]
  vert p := ![p.1, p.1 + unit L p.2.val.1, p.1 + unit L p.2.val.1 + unit L p.2.val.2,
    p.1 + unit L p.2.val.2]
  src_ne_dst := hypercubic_src_ne_dst
  link_injective p := by
    have h1 := p.2.property.ne
    have hs := single_one_ne_zero (L := L) (d := d)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [unit, h1, h1.symm, hs]
  vert_injective p := by
    have h1 := p.2.property.ne
    have hs := single_one_ne_zero (L := L) (d := d)
    have h2 : (Pi.single p.2.val.1 1 : Fin d → ZMod L) ≠ Pi.single p.2.val.2 1 := fun h ↦ by
      have := congrFun h p.2.val.1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h1] at this
      exact one_ne_zero this
    have h3 : (Pi.single p.2.val.2 1 : Fin d → ZMod L) + Pi.single p.2.val.1 1 ≠ 0 := fun h ↦ by
      have := congrFun h p.2.val.1
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1, zero_add] at this
      exact one_ne_zero this
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unit, add_assoc, hs, h2, h2.symm, h3, add_comm (Pi.single p.2.val.1 1 : Fin d → ZMod L)]
  ends_zero _ := ⟨rfl, rfl⟩
  ends_one _ := ⟨rfl, rfl⟩
  ends_two _ := ⟨rfl, add_right_comm _ _ _⟩
  ends_three _ := ⟨rfl, rfl⟩

/-- A plaquette is flat if its holonomy is one. -/
theorem flat_iff [Fact (1 < L)] {G : Type*} [Group G] (p : Square L d)
    (U : Link L d ⊕ (Fin d → ZMod L) → G) :
    (squares L d).Flat p U ↔ (hypercubicSquares L d p).2.holonomy (fun e ↦ U (.inl e)) = 1 := by
  change _ ↔ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).holonomy _ = 1
  rw [holonomy_hypercubicPlaquette, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rfl

/-! ### Cubes -/

/-- The coordinate `a` is `b` or `b + 1`. -/
def Near (b a : ZMod L) : Prop := a = b ∨ a = b + 1

theorem near_self (b : ZMod L) : Near b b := .inl rfl

theorem near_add_one (b : ZMod L) : Near b (b + 1) := .inr rfl

/-- A vertex belongs to the cube. -/
def VertexIn (b z : Fin d → ZMod L) : Prop := ∀ i, Near (b i) (z i)

/-- A link belongs to the cube. -/
def LinkIn (b : Fin d → ZMod L) (e : Link L d) : Prop :=
  e.1 e.2 = b e.2 ∧ ∀ i, i ≠ e.2 → Near (b i) (e.1 i)

/-- A plaquette belongs to the cube. -/
def SquareIn (b : Fin d → ZMod L) (p : Square L d) : Prop :=
  p.1 p.2.val.1 = b p.2.val.1 ∧ p.1 p.2.val.2 = b p.2.val.2 ∧
    ∀ i, i ≠ p.2.val.1 → i ≠ p.2.val.2 → Near (b i) (p.1 i)

variable [Fact (1 < L)] {b : Fin d → ZMod L}

theorem linkIn_link {p : Square L d} (h : SquareIn b p) (i : Fin 4) :
    LinkIn b ((squares L d).link p i) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne := p.2.property.ne
  have key : ∀ j, Near (b j) (p.1 j) := fun j ↦ by
    by_cases h4 : j = p.2.val.1
    · rw [h4, h1]; exact near_self _
    by_cases h5 : j = p.2.val.2
    · rw [h5, h2]; exact near_self _
    · exact h3 j h4 h5
  have step : ∀ μ ν : Fin d, μ ≠ ν → p.1 μ = b μ → p.1 ν = b ν →
      LinkIn b (p.1 + unit L μ, ν) := fun μ ν hμν hμ hν ↦ by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [unit_of_ne hμν.symm, hν]
    · by_cases h4 : j = μ
      · subst h4
        simp only [Pi.add_apply, unit_self, hμ]
        exact near_add_one _
      · simp only [Pi.add_apply, unit_of_ne h4, add_zero]
        exact key j
  fin_cases i
  exacts [⟨h1, fun j _ ↦ key j⟩, step _ _ hne h1 h2, step _ _ hne.symm h2 h1,
    ⟨h2, fun j _ ↦ key j⟩]

theorem vertexIn_src {e : Link L d} (h : LinkIn b e) : VertexIn b ((squares L d).src e) :=
  fun j ↦ by
    by_cases hj : j = e.2
    · subst hj
      exact .inl h.1
    · exact h.2 j hj

theorem vertexIn_dst {e : Link L d} (h : LinkIn b e) : VertexIn b ((squares L d).dst e) :=
  fun j ↦ by
    change Near (b j) ((e.1 + unit L e.2) j)
    by_cases hj : j = e.2
    · subst hj
      rw [Pi.add_apply, unit_self, h.1]
      exact near_add_one _
    · rw [Pi.add_apply, unit_of_ne hj, add_zero]
      exact h.2 j hj

theorem vertexIn_vert {p : Square L d} (h : SquareIn b p) (i : Fin 4) :
    VertexIn b ((squares L d).vert p i) := by
  have h0 := (squares L d).ends_zero p
  have h2 := (squares L d).ends_two p
  have h3 := vertexIn_src (linkIn_link h 0)
  have h4 := vertexIn_dst (linkIn_link h 0)
  have h5 := vertexIn_src (linkIn_link h 2)
  have h6 := vertexIn_dst (linkIn_link h 2)
  rw [h0.1] at h3
  rw [h0.2] at h4
  rw [h2.1] at h5
  rw [h2.2] at h6
  fin_cases i
  exacts [h3, h4, h6, h5]

/-- Two links in different directions with the same origin are in a plaquette. -/
theorem exists_square {z : Fin d → ZMod L} {μ ν : Fin d} (h : μ ≠ ν) :
    ∃ p : Square L d, p.1 = z ∧ (p.2.val = (μ, ν) ∨ p.2.val = (ν, μ)) := by
  rcases lt_or_gt_of_ne h with h | h
  exacts [⟨(z, ⟨(μ, ν), h⟩), rfl, .inl rfl⟩, ⟨(z, ⟨(ν, μ), h⟩), rfl, .inr rfl⟩]

theorem squareIn_of {z : Fin d → ZMod L} {μ ν : Fin d} {p : Square L d} (hp : p.1 = z)
    (h : p.2.val = (μ, ν) ∨ p.2.val = (ν, μ)) (hμ : z μ = b μ) (hν : z ν = b ν)
    (hz : ∀ i, i ≠ μ → i ≠ ν → Near (b i) (z i)) : SquareIn b p := by
  subst hp
  rcases h with h | h <;> rw [SquareIn, h]
  exacts [⟨hμ, hν, hz⟩, ⟨hν, hμ, fun i h1 h2 ↦ hz i h2 h1⟩]

/-- The links of a plaquette in the directions `μ`, `ν`. -/
theorem links_of {z : Fin d → ZMod L} {μ ν : Fin d} {p : Square L d} (hp : p.1 = z)
    (h : p.2.val = (μ, ν) ∨ p.2.val = (ν, μ)) :
    (∃ i, (squares L d).link p i = (z, μ)) ∧ (∃ i, (squares L d).link p i = (z, ν)) ∧
      ∃ i, (squares L d).link p i = (z + unit L ν, μ) := by
  subst hp
  rcases h with h | h
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, ⟨2, ?_⟩⟩ <;> simp [squares, h]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> simp [squares, h]

/-- **The links of a cube hang together.** -/
theorem link_const (hd : 2 ≤ d) (s : Link L d → Prop)
    (h : ∀ p, SquareIn b p → ∀ i j, s ((squares L d).link p i) → s ((squares L d).link p j))
    {e e' : Link L d} (he : LinkIn b e) (he' : LinkIn b e') : s e → s e' := by
  -- a step in the direction `ν`
  have step : ∀ (z : Fin d → ZMod L) (μ ν : Fin d), μ ≠ ν → LinkIn b (z, μ) → z ν = b ν →
      (s (z, μ) ↔ s (z + unit L ν, μ)) := fun z μ ν hμν hz hν ↦ by
    obtain ⟨p, hp, hp'⟩ := exists_square (z := z) hμν
    have h1 := squareIn_of hp hp' hz.1 hν fun i h2 _ ↦ hz.2 i h2
    obtain ⟨⟨i, hi⟩, -, ⟨j, hj⟩⟩ := links_of hp hp'
    rw [← hi, ← hj]
    exact ⟨h p h1 i j, h p h1 j i⟩
  -- all coordinates are moved to `b`
  have key : ∀ (J : Finset (Fin d)) (z : Fin d → ZMod L) (μ : Fin d), LinkIn b (z, μ) →
      (∀ i, i ∉ J → z i = b i) → (s (z, μ) ↔ s (b, μ)) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => exact fun z μ _ hz ↦ by rw [show z = b from funext fun i ↦ hz i (notMem_empty i)]
    | insert ν J _ ih =>
      intro z μ hz hJ
      by_cases hν : z ν = b ν
      · refine ih z μ hz fun i hi ↦ ?_
        by_cases h1 : i = ν
        · rw [h1, hν]
        · exact hJ i fun h2 ↦ (mem_insert.1 h2).elim h1 hi
      have hμν : μ ≠ ν := fun h1 ↦ hν (h1 ▸ hz.1)
      have h1 : z ν = b ν + 1 := (hz.2 ν hμν.symm).resolve_left hν
      have h2 : z = update z ν (b ν) + unit L ν := funext fun i ↦ by
        by_cases h3 : i = ν
        · subst h3; simp [h1]
        · simp [h3, unit_of_ne h3]
      have h3 : LinkIn b (update z ν (b ν), μ) := by
        refine ⟨?_, fun i hi ↦ ?_⟩
        · simpa [hμν] using hz.1
        · by_cases h4 : i = ν
          · subst h4; simpa using near_self _
          · simpa [h4] using hz.2 i hi
      have h4 := step _ μ ν hμν h3 (by simp)
      rw [← h2] at h4
      refine h4.symm.trans (ih _ μ h3 fun i hi ↦ ?_)
      by_cases h5 : i = ν
      · subst h5; simp
      · rw [update_of_ne h5]
        exact hJ i fun h6 ↦ (mem_insert.1 h6).elim h5 hi
  have h1 := key univ e.1 e.2 he fun i hi ↦ absurd (mem_univ i) hi
  have h2 := key univ e'.1 e'.2 he' fun i hi ↦ absurd (mem_univ i) hi
  have h3 : s (b, e.2) ↔ s (b, e'.2) := by
    by_cases h4 : e.2 = e'.2
    · rw [h4]
    obtain ⟨p, hp, hp'⟩ := exists_square (z := b) h4
    have h5 := squareIn_of (b := b) hp hp' rfl rfl fun i _ _ ↦ near_self _
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, -⟩ := links_of hp hp'
    rw [← hi, ← hj]
    exact ⟨h p h5 i j, h p h5 j i⟩
  exact fun h4 ↦ h2.2 (h3.1 (h1.1 h4))

/-- A link of a cube is in a plaquette of the cube. -/
theorem exists_squareIn (hd : 2 ≤ d) {e : Link L d} (he : LinkIn b e) :
    ∃ p, SquareIn b p ∧ ∃ i, (squares L d).link p i = e := by
  obtain ⟨z, μ⟩ := e
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨ν, hν⟩ := exists_ne μ
  by_cases h : z ν = b ν
  · obtain ⟨p, hp, hp'⟩ := exists_square (z := z) hν.symm
    exact ⟨p, squareIn_of hp hp' he.1 h fun i h2 _ ↦ he.2 i h2, (links_of hp hp').1⟩
  · have h1 : z ν = b ν + 1 := (he.2 ν hν).resolve_left h
    have h2 : z = update z ν (b ν) + unit L ν := funext fun i ↦ by
      by_cases h3 : i = ν
      · subst h3; simp [h1]
      · simp [h3, unit_of_ne h3]
    obtain ⟨p, hp, hp'⟩ := exists_square (z := update z ν (b ν)) hν.symm
    refine ⟨p, squareIn_of hp hp' ?_ (by simp) fun i h3 h4 ↦ ?_, ?_⟩
    · simpa [hν.symm] using he.1
    · simpa [h4] using he.2 i h3
    · have h5 := (links_of hp hp').2.2
      rwa [← h2] at h5

/-- The ends of a link of a cube are corners of a plaquette of the cube. -/
theorem exists_squareIn_ends (hd : 2 ≤ d) {e : Link L d} (he : LinkIn b e) :
    ∃ p, SquareIn b p ∧ (∃ i, (squares L d).vert p i = e.1) ∧
      ∃ i, (squares L d).vert p i = e.1 + unit L e.2 := by
  obtain ⟨p, hp, i, rfl⟩ := exists_squareIn hd he
  exact ⟨p, hp, (squares L d).exists_ends p i⟩

/-- **The vertices of a cube hang together.** -/
theorem vert_const (hd : 2 ≤ d) (s : (Fin d → ZMod L) → Prop)
    (h : ∀ p, SquareIn b p → ∀ i j, s ((squares L d).vert p i) → s ((squares L d).vert p j))
    {z z' : Fin d → ZMod L} (hz : VertexIn b z) (hz' : VertexIn b z') : s z → s z' := by
  have key : ∀ (J : Finset (Fin d)) (z : Fin d → ZMod L), VertexIn b z →
      (∀ i, i ∉ J → z i = b i) → (s z ↔ s b) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => exact fun z _ hz ↦ by rw [show z = b from funext fun i ↦ hz i (notMem_empty i)]
    | insert ν J _ ih =>
      intro z hz hJ
      by_cases hν : z ν = b ν
      · refine ih z hz fun i hi ↦ ?_
        by_cases h1 : i = ν
        · rw [h1, hν]
        · exact hJ i fun h2 ↦ (mem_insert.1 h2).elim h1 hi
      have h1 : z ν = b ν + 1 := (hz ν).resolve_left hν
      have h2 : z = update z ν (b ν) + unit L ν := funext fun i ↦ by
        by_cases h3 : i = ν
        · subst h3; simp [h1]
        · simp [h3, unit_of_ne h3]
      have h3 : LinkIn b (update z ν (b ν), ν) := by
        refine ⟨by simp, fun i hi ↦ ?_⟩
        simp only at hi
        simpa [hi] using hz i
      obtain ⟨p, hp, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_squareIn_ends hd h3
      simp only at hi hj
      rw [← h2] at hj
      have h4 : s z ↔ s (update z ν (b ν)) := by
        rw [← hi, ← hj]
        exact ⟨h p hp j i, h p hp i j⟩
      refine h4.trans (ih _ (fun i ↦ ?_) fun i hi ↦ ?_) <;> by_cases h5 : i = ν
      · subst h5; simpa using near_self _
      · rw [update_of_ne h5]
        exact hz i
      · subst h5; simp
      · rw [update_of_ne h5]
        exact hJ i fun h6 ↦ (mem_insert.1 h6).elim h5 hi
  exact fun h4 ↦ (key univ z' hz' fun i hi ↦ absurd (mem_univ i) hi).2
    ((key univ z hz fun i hi ↦ absurd (mem_univ i) hi).1 h4)

/-- A vertex of a cube is a corner of a plaquette of the cube. -/
theorem exists_squareIn_vert (hd : 2 ≤ d) {z : Fin d → ZMod L} (hz : VertexIn b z) :
    ∃ p, SquareIn b p ∧ ∃ i, (squares L d).vert p i = z := by
  set μ : Fin d := ⟨0, by omega⟩
  by_cases h : z μ = b μ
  · obtain ⟨p, hp, h1, -⟩ := exists_squareIn_ends hd (e := (z, μ)) ⟨h, fun i _ ↦ hz i⟩
    exact ⟨p, hp, h1⟩
  · have h1 : z μ = b μ + 1 := (hz μ).resolve_left h
    have h2 : update z μ (b μ) + unit L μ = z := funext fun i ↦ by
      by_cases h3 : i = μ
      · subst h3; simp [h1]
      · simp [h3, unit_of_ne h3]
    obtain ⟨p, hp, -, i, h3⟩ := exists_squareIn_ends (b := b) hd
      (e := (update z μ (b μ), μ))
      ⟨by simp, fun i hi ↦ by simpa [show i ≠ μ from hi] using hz i⟩
    exact ⟨p, hp, i, h3.trans h2⟩

variable [NeZero L]

open scoped Classical in
/-- **The unit cubes as cells.** -/
def cubes (L : ℕ) [Fact (1 < L)] [NeZero L] {d : ℕ} (hd : 2 ≤ d) :
    (squares L d).Cells (Fin d → ZMod L) where
  squares b := univ.filter (SquareIn b)
  var b := (univ.filter (LinkIn b)).disjSum (univ.filter (VertexIn b))
  square_subset b p hp x hx := by
    have hp := (mem_filter.1 hp).2
    rcases x with e | v
    · obtain ⟨i, rfl⟩ := Squares.inl_mem_square _ |>.1 hx
      exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, linkIn_link hp i⟩)
    · obtain ⟨i, rfl⟩ := Squares.inr_mem_square _ |>.1 hx
      exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, vertexIn_vert hp i⟩)
  exists_square b x hx := by
    rcases x with e | v
    · obtain ⟨p, hp, h⟩ := exists_squareIn hd (mem_filter.1 (inl_mem_disjSum.1 hx)).2
      exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, Squares.inl_mem_square _ |>.2 h⟩
    · obtain ⟨p, hp, h⟩ := exists_squareIn_vert hd (mem_filter.1 (inr_mem_disjSum.1 hx)).2
      exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, Squares.inr_mem_square _ |>.2 h⟩
  link_const b s h e e' he he' := link_const hd s
    (fun p hp ↦ h p (mem_filter.2 ⟨mem_univ _, hp⟩)) (mem_filter.1 (inl_mem_disjSum.1 he)).2
      (mem_filter.1 (inl_mem_disjSum.1 he')).2
  vert_const b s h v v' hv hv' := vert_const hd s
    (fun p hp ↦ h p (mem_filter.2 ⟨mem_univ _, hp⟩)) (mem_filter.1 (inr_mem_disjSum.1 hv)).2
      (mem_filter.1 (inr_mem_disjSum.1 hv')).2

theorem inl_mem_var {hd : 2 ≤ d} {e : Link L d} :
    (.inl e : Link L d ⊕ (Fin d → ZMod L)) ∈ (cubes L hd).var b ↔ LinkIn b e := by
  simp [cubes]

theorem inr_mem_var {hd : 2 ≤ d} {v : Fin d → ZMod L} :
    (.inr v : Link L d ⊕ (Fin d → ZMod L)) ∈ (cubes L hd).var b ↔ VertexIn b v := by
  simp [cubes]

/-! ### Numbers -/

omit [Fact (1 < L)] in
open scoped Classical in
/-- The points with coordinates fixed in `J` and two choices for each other one. -/
theorem card_near_le (J : Finset (Fin d)) (z c : Fin d → ZMod L) (B : (Fin d → ZMod L) → Prop)
    (h1 : ∀ b, B b → ∀ i ∈ J, b i = z i) (h2 : ∀ b, B b → ∀ i ∉ J, b i = z i ∨ b i = c i) :
    #(univ.filter B) ≤ 2 ^ (d - #J) := by
  have h3 : univ.filter B ⊆ Fintype.piFinset fun i ↦ if i ∈ J then {z i} else {z i, c i} :=
    fun b hb ↦ Fintype.mem_piFinset.2 fun i ↦ by
      have hb := (mem_filter.1 hb).2
      split_ifs with hi
      · exact mem_singleton.2 (h1 b hb i hi)
      · simpa using h2 b hb i hi
  refine (card_le_card h3).trans ?_
  rw [Fintype.card_piFinset]
  calc _ ≤ ∏ i : Fin d, (if i ∈ J then 1 else 2) := prod_le_prod' fun i _ ↦ by
        split_ifs
        exacts [(card_singleton _).le, card_le_two]
    _ = _ := by
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        congr 1
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (· ∈ J)
        rw [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at this
        omega

/-- The bound for the number of the cubes with a given variable. -/
def multiplicity (L d : ℕ) : Link L d ⊕ (Fin d → ZMod L) → ℕ :=
  Sum.elim (fun _ ↦ 2 ^ (d - 1)) fun _ ↦ 2 ^ d

theorem near_symm {a b : ZMod L} (h : Near b a) : b = a ∨ b = a - 1 :=
  h.imp Eq.symm fun h ↦ by rw [h, add_sub_cancel_right]

open scoped Classical in
/-- **The number of the cubes with a given link or vertex.** -/
theorem card_cubes_le (hd : 2 ≤ d) (x : Link L d ⊕ (Fin d → ZMod L)) :
    #(univ.filter fun b ↦ x ∈ (cubes L hd).var b) ≤ multiplicity L d x := by
  rcases x with e | v
  · simp only [inl_mem_var]
    refine (card_near_le {e.2} e.1 (fun i ↦ e.1 i - 1) _ (fun b hb i hi ↦ ?_)
      fun b hb i hi ↦ ?_).trans_eq ?_
    · rw [mem_singleton.1 hi, hb.1]
    · exact near_symm (hb.2 i fun h ↦ hi (mem_singleton.2 h))
    · rw [card_singleton]
      rfl
  · simp only [inr_mem_var]
    exact card_near_le ∅ v (fun i ↦ v i - 1) _ (fun b hb i hi ↦ absurd hi (notMem_empty i))
      fun b hb i _ ↦ near_symm (hb i)

open scoped Classical in
theorem card_cubes_square_le (hd : 2 ≤ d) (p : Square L d) :
    #(univ.filter fun b ↦ p ∈ (cubes L hd).squares b) ≤ 2 ^ (d - 2) := by
  have h0 : ∀ b, p ∈ (cubes L hd).squares b ↔ SquareIn b p := fun b ↦ by simp [cubes]
  simp only [h0]
  refine (card_near_le {p.2.val.1, p.2.val.2} p.1 (fun i ↦ p.1 i - 1) _ (fun b hb i hi ↦ ?_)
    fun b hb i hi ↦ ?_).trans_eq ?_
  · rcases mem_insert.1 hi with rfl | hi
    · exact hb.1.symm
    · rw [mem_singleton.1 hi, hb.2.1]
  · simp only [mem_insert, mem_singleton, not_or] at hi
    exact near_symm (hb.2.2 i hi.1 hi.2)
  · rw [card_pair p.2.property.ne]

open scoped Classical in
/-- **The number of the links and vertices of a cube.** -/
theorem card_var_le (hd : 2 ≤ d) (b : Fin d → ZMod L) :
    #((cubes L hd).var b) ≤ d * 2 ^ (d - 1) + 2 ^ d := by
  change #((univ.filter (LinkIn b)).disjSum (univ.filter (VertexIn b))) ≤ _
  rw [card_disjSum]
  refine add_le_add ?_ ?_
  · have h1 : univ.filter (LinkIn b) ⊆ (univ : Finset (Fin d)).biUnion fun μ ↦
        (univ.filter fun z ↦ LinkIn b (z, μ)).image fun z ↦ (z, μ) := fun e he ↦
      mem_biUnion.2 ⟨e.2, mem_univ _, mem_image.2
        ⟨e.1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩, rfl⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (2 ^ (d - 1)) fun μ _ ↦
      card_image_le.trans ?_).trans_eq (by rw [card_univ, Fintype.card_fin]))
    refine (card_near_le {μ} b (fun i ↦ b i + 1) _ (fun z hz i hi ↦ ?_)
      fun z hz i hi ↦ ?_).trans_eq (by rw [card_singleton])
    · rw [mem_singleton.1 hi]
      exact hz.1
    · exact hz.2 i fun h ↦ hi (mem_singleton.2 h)
  · exact card_near_le ∅ b (fun i ↦ b i + 1) _ (fun z _ i hi ↦ absurd hi (notMem_empty i))
      fun z hz i _ ↦ hz i

open scoped Classical in
/-- **Each link is in `2 (d - 1)` plaquettes, and each vertex in `2 d (d - 1)`.** -/
theorem isUniform (L d : ℕ) [Fact (1 < L)] [NeZero L] :
    (squares L d).IsUniform (2 * (d - 1)) (2 * (d * (d - 1))) where
  link e := by
    rw [← card_filter_mem_links_hypercubicSquares e]
    have h1 : ∀ p, e ∈ (hypercubicSquares L d p).2.links ↔ ∃ i, (squares L d).link p i = e :=
      fun p ↦ by
        change e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links ↔ _
        rw [links_hypercubicPlaquette]
        simp [squares, unit, Fin.exists_fin_succ, eq_comm]
    refine card_nbij (fun x ↦ x.1) (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_) fun p hp ↦ ?_
    · exact mem_filter.2 ⟨mem_univ _, (h1 _).2 ⟨x.2, (mem_filter.1 hx).2⟩⟩
    · obtain ⟨p, i⟩ := x
      obtain ⟨p', j⟩ := y
      obtain rfl : p = p' := h
      exact Prod.ext rfl ((squares L d).link_injective p
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm))
    · obtain ⟨i, hi⟩ := (h1 p).1 (mem_filter.1 hp).2
      exact ⟨(p, i), mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
  vert v := by
    set off : Plane d → Fin 4 → Fin d → ZMod L := fun π ↦
      ![0, unit L π.val.1, unit L π.val.1 + unit L π.val.2, unit L π.val.2] with hoff
    have h1 : ∀ (p : Square L d) i, (squares L d).vert p i = p.1 + off p.2 i := fun p i ↦ by
      fin_cases i <;> simp [squares, hoff, add_assoc]
    have h2 : #(univ : Finset (Plane d × Fin 4)) = 2 * (d * (d - 1)) := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← two_mul_card_plane]
      ring
    rw [← h2]
    refine card_nbij (fun x ↦ (x.1.2, x.2)) (fun _ _ ↦ mem_univ _) (fun x hx y hy h ↦ ?_)
      fun y _ ↦ ?_
    · obtain ⟨⟨z, π⟩, i⟩ := x
      obtain ⟨⟨z', π'⟩, j⟩ := y
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have h3 := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
      rw [h1, h1] at h3
      have h4 : z = z' := add_right_cancel h3
      rw [h4]
    · refine ⟨((v - off y.1 y.2, y.1), y.2), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      rw [h1, sub_add_cancel]

end LGT.Hypercubic

end
