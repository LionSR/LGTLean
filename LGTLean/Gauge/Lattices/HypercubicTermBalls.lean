/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbours
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.TermEnds

/-!
# The balls in the graph of the terms on the hypercubic lattices

On the periodic hypercubic lattice `(ℤ_L)^d` and on the lattice `{0, …, L - 1}^d` with open boundary
conditions, `4 d² + 1` local terms of a Kogut–Susskind Hamiltonian touch a vertex at most: `2 d`
electric terms, `2 d` hops, one mass term and `4 d (d - 1)` plaquettes with orientation. In the
graph in which two terms are neighbours if they touch a common vertex, at most
`3^d (4 d² + 1) (1 + r)^d` terms are within distance `r` of a given one, for every size `L` of the
lattice.

## Main definitions

* `LGT.hypercubicOpenEmb` — the open lattice as a part of the periodic lattice of side `L + 1`.
* `LGT.hypercubicConeVolume` — an explicit bound of the number of terms in the light cone of a term.

## Main results

* `LGT.card_filter_mem_linkEnds_hypercubicOpen`,
  `LGT.card_filter_mem_vertices_hypercubicOpenPlaquette` — the links and the plaquettes at a vertex
  of the open lattice.
* `LGT.hasBallGrowth_termEnds_hypercubic`, `LGT.hasBallGrowth_termEnds_hypercubicOpen` — the growth
  of the balls in the graph of the terms.
* `LGT.coneVolume_le_hypercubicConeVolume` — the volume of the light cone of a term.
-/

open Finset ManyBody

namespace LGT

variable {L d : ℕ}

/-- **Two corners of an elementary cube are equal or neighbours.** -/
theorem eq_or_hypercubicNeighbours_adj {x y y' : Fin d → ZMod L}
    (h : ∀ i, y i = x i ∨ y i = x i + 1) (h' : ∀ i, y' i = x i ∨ y' i = x i + 1) :
    y = y' ∨ (hypercubicNeighbours L d).Adj y y' := by
  refine or_iff_not_imp_left.mpr fun hne ↦ ⟨hne, fun i ↦ ?_⟩
  rcases h i with h1 | h1 <;> rcases h' i with h2 | h2 <;> rw [h1, h2]
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨0, by simp, by simp⟩

/-- The count `4 d (d - 1) + 2 (2 d) + 1 = 4 d² + 1` of the terms at a vertex. -/
private theorem card_terms_eq : ((4 * (d * d - d) + 2 * (2 * d) + 1 : ℕ) : ℝ) = 4 * d ^ 2 + 1 := by
  have h : 4 * (d * d - d) + 2 * (2 * d) + 1 = 4 * (d * d) + 1 := by
    have := Nat.le_mul_self d
    omega
  rw [h]
  push_cast
  ring

/-- **The volume of the light cone of a local term on a hypercubic lattice**,
`(4 d² + 1) d! (8/5)^{d + 1} (6 + 6 e r)^d` for `r = g |t|`, with `g` the total norm of the terms
that do not commute with a given one: a polynomial of degree `d` in the time. -/
noncomputable def hypercubicConeVolume (d : ℕ) (r : ℝ) : ℝ :=
  (4 * d ^ 2 + 1) * d.factorial * (8 / 5) ^ (d + 1) * (6 + 6 * Real.exp 1 * r) ^ d

/-- The volume of the light cone in the graph of the terms at the decay rate `1`. -/
theorem coneVolume_le_hypercubicConeVolume (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    coneVolume (3 ^ d * (4 * d ^ 2 + 1)) 1 d (2 * Real.exp 1 * r) ≤ hypercubicConeVolume d r := by
  refine (coneVolume_one_le (by positivity) d (by positivity)).trans_eq ?_
  rw [hypercubicConeVolume,
    show 6 + 6 * Real.exp 1 * r = 3 * (2 + 2 * Real.exp 1 * r) by ring, mul_pow]
  ring

/-! ### The periodic lattice -/

/-- **The balls in the graph of the terms on the hypercubic torus**: at most
`3^d (4 d² + 1) (1 + r)^d` terms are within distance `r` of a given one, for every side `L`. -/
theorem hasBallGrowth_termEnds_hypercubic [NeZero L] [DecidableEq (Fin d → ZMod L)]
    (S₀ : Finset (((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2}) ⊕
      ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) ⊕ ((Fin d → ZMod L) × Fin d))) :
    HasBallGrowth (SimpleGraph.overlapGraph ((hypercubicTorus L d).termEnds
      fun p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} ↦
        ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩)) S₀ (3 ^ d * (4 * d ^ 2 + 1)) d := by
  rw [← card_terms_eq]
  have h1 : ∀ (x : Fin d → ZMod L) (μ i : Fin d), (x + Pi.single μ 1 : Fin d → ZMod L) i = x i ∨
      (x + Pi.single μ 1 : Fin d → ZMod L) i = x i + 1 := fun x μ i ↦ by
    by_cases h : i = μ
    · subst h; exact .inr (by simp)
    · exact .inl (by simp [h])
  have key := fun hl hp ↦ (hypercubicTorus L d).hasBallGrowth_termEnds
    (fun p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} ↦
      ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩) (Γ := hypercubicNeighbours L d)
    (g := 2 * d) (h := 4 * (d * d - d)) (pos := id) Function.injective_id hl hp
    card_filter_mem_linkEnds_hypercubic card_filter_mem_vertices_hypercubicPlaquette
    card_graphBall_hypercubicNeighbours_le S₀
  refine key (fun e x hx y hy ↦ ?_) fun p x hx y hy ↦ ?_
  · have h2 : ∀ x ∈ (hypercubicTorus L d).linkEnds e, ∀ i, x i = e.1 i ∨ x i = e.1 i + 1 :=
      fun x hx i ↦ by
        rcases (Lattice.mem_linkEnds _).mp hx with rfl | rfl
        exacts [.inl rfl, h1 _ _ i]
    exact eq_or_hypercubicNeighbours_adj (h2 x hx) (h2 y hy)
  · have h2 : ∀ x ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).vertices,
        ∀ i, x i = p.1 i ∨ x i = p.1 i + 1 := fun x hx i ↦ by
      rw [vertices_hypercubicPlaquette] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact h1 _ _ i
      · by_cases h : i = p.2.val.1
        · subst h; exact .inr (by simp [p.2.property])
        · rw [Pi.add_apply _ (Pi.single p.2.val.1 1), Pi.single_eq_of_ne h, add_zero]
          exact h1 _ _ i
      · exact h1 _ _ i
    exact eq_or_hypercubicNeighbours_adj (h2 x hx) (h2 y hy)

/-! ### The open lattice -/

section Open

variable [DecidableEq (Fin d → Fin L)]

/-- The vertices of a plaquette of the open lattice: `x`, `x + μ̂`, `x + ν̂ + μ̂` and `x + ν̂`. -/
theorem vertices_hypercubicOpenPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette p).vertices =
      {p.val.1, (hypercubicOpen L d).dst p.link₁, (hypercubicOpen L d).dst p.link₃,
        (hypercubicOpen L d).dst p.link₄} := by
  simp only [hypercubicOpenPlaquette, Lattice.Path.vertices, Lattice.Path.vertices_cast]
  ext y
  simp only [mem_insert, mem_singleton]
  tauto

/-- **At most `2 d` links of the open lattice end at a vertex.** -/
theorem card_filter_mem_linkEnds_hypercubicOpen (v : Fin d → Fin L) :
    #{e | v ∈ (hypercubicOpen L d).linkEnds e} ≤ 2 * d := by
  have h1 : #{e : HypercubicOpenLink L d | v = (hypercubicOpen L d).src e} ≤ d := by
    refine (card_le_card_of_injOn (fun e ↦ e.val.2) (t := univ) (fun _ _ ↦ mem_univ _)
      fun e he e' he' h ↦ Subtype.ext (Prod.ext ?_ h)).trans_eq (by simp)
    exact (mem_filter.mp he).2.symm.trans (mem_filter.mp he').2
  have h2 : #{e : HypercubicOpenLink L d | v = (hypercubicOpen L d).dst e} ≤ d := by
    refine (card_le_card_of_injOn (fun e ↦ e.val.2) (t := univ) (fun _ _ ↦ mem_univ _)
      fun e he e' he' h ↦ Subtype.ext (Prod.ext ?_ h)).trans_eq (by simp)
    have h3 := (mem_filter.mp he).2.symm.trans (mem_filter.mp he').2
    obtain ⟨⟨x, μ⟩, hx⟩ := e
    obtain ⟨⟨x', μ'⟩, hx'⟩ := e'
    obtain rfl : μ = μ' := h
    exact hypercubicOpenStep_injective h3
  simp only [Lattice.mem_linkEnds, filter_or]
  exact (card_union_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul d).symm)

/-- **At most `4 d (d - 1)` plaquettes with orientation of the open lattice pass through a
vertex**: the vertex is one of the four corners. -/
theorem card_filter_mem_vertices_hypercubicOpenPlaquette (v : Fin d → Fin L) :
    #{p : HypercubicOpenPlaquetteIndex L d | v ∈ (hypercubicOpenPlaquette p).vertices} ≤
      4 * (d * d - d) := by
  -- for a given corner, a plaquette is determined by its directions
  have key : ∀ f : HypercubicOpenPlaquetteIndex L d → Fin d → Fin L,
      (∀ p p', p.val.2 = p'.val.2 → f p = f p' → p.val.1 = p'.val.1) →
        #{p | v = f p} ≤ d * d - d := fun f hf ↦ by
    rw [← card_ne_directions, ← card_univ]
    refine card_le_card_of_injOn (fun p ↦ p.val.2) (fun _ _ ↦ mem_univ _)
      fun p hp p' hp' h ↦ Subtype.ext (Prod.ext (hf p p' h ?_) h)
    exact (mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2
  have h0 := key (fun p ↦ p.val.1) fun _ _ _ h ↦ h
  have h1 := key (fun p ↦ (hypercubicOpen L d).dst p.link₁) fun p p' hp h ↦ by
    obtain ⟨⟨x, μν⟩, hx⟩ := p
    obtain ⟨⟨x', μν'⟩, hx'⟩ := p'
    obtain rfl : μν = μν' := hp
    exact hypercubicOpenStep_injective h
  have h2 := key (fun p ↦ (hypercubicOpen L d).dst p.link₃) fun p p' hp h ↦ by
    obtain ⟨⟨x, μν⟩, hx⟩ := p
    obtain ⟨⟨x', μν'⟩, hx'⟩ := p'
    obtain rfl : μν = μν' := hp
    exact hypercubicOpenStep_injective (hypercubicOpenStep_injective h)
  have h3 := key (fun p ↦ (hypercubicOpen L d).dst p.link₄) fun p p' hp h ↦ by
    obtain ⟨⟨x, μν⟩, hx⟩ := p
    obtain ⟨⟨x', μν'⟩, hx'⟩ := p'
    obtain rfl : μν = μν' := hp
    exact hypercubicOpenStep_injective h
  simp only [vertices_hypercubicOpenPlaquette, mem_insert, mem_singleton, filter_or]
  refine (card_union_le _ _).trans ((add_le_add h0 ((card_union_le _ _).trans
    (add_le_add h1 ((card_union_le _ _).trans (add_le_add h2 h3))))).trans_eq ?_)
  ring

/-- **The open lattice as a part of the periodic lattice of side `L + 1`.** -/
def hypercubicOpenEmb (x : Fin d → Fin L) : Fin d → ZMod (L + 1) := fun i ↦ ((x i : ℕ) : ZMod _)

omit [DecidableEq (Fin d → Fin L)] in
theorem hypercubicOpenEmb_injective :
    Function.Injective (hypercubicOpenEmb (L := L) (d := d)) := fun x y h ↦ funext fun i ↦ by
  have h1 := congrArg ZMod.val (congrFun h i)
  rw [hypercubicOpenEmb, hypercubicOpenEmb, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)] at h1
  exact Fin.ext h1

omit [DecidableEq (Fin d → Fin L)] in
/-- A step in the direction `μ` adds `1` to the coordinate `μ`. -/
theorem hypercubicOpenEmb_step (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    hypercubicOpenEmb (hypercubicOpenStep x μ h) =
      (hypercubicOpenEmb x + Pi.single μ 1 : Fin d → ZMod (L + 1)) := by
  funext i
  by_cases hi : i = μ
  · subst hi
    simp [hypercubicOpenEmb]
  · simp [hypercubicOpenEmb, hi]

/-- **The balls in the graph of the terms on the open hypercubic lattice**: at most
`3^d (4 d² + 1) (1 + r)^d` terms are within distance `r` of a given one, for every side `L`. -/
theorem hasBallGrowth_termEnds_hypercubicOpen
    (S₀ : Finset (HypercubicOpenPlaquetteIndex L d ⊕ HypercubicOpenLink L d ⊕
      (Fin d → Fin L) ⊕ HypercubicOpenLink L d)) :
    HasBallGrowth (SimpleGraph.overlapGraph ((hypercubicOpen L d).termEnds
      fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨p.val.1, hypercubicOpenPlaquette p⟩)) S₀
        (3 ^ d * (4 * d ^ 2 + 1)) d := by
  rw [← card_terms_eq]
  have h1 : ∀ (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) (i : Fin d),
      hypercubicOpenEmb (hypercubicOpenStep x μ h) i = hypercubicOpenEmb x i ∨
        hypercubicOpenEmb (hypercubicOpenStep x μ h) i = hypercubicOpenEmb x i + 1 :=
    fun x μ h i ↦ by
      rw [hypercubicOpenEmb_step]
      by_cases hi : i = μ
      · subst hi; exact .inr (by simp)
      · exact .inl (by simp [hi])
  have key := fun hl hp ↦ (hypercubicOpen L d).hasBallGrowth_termEnds
    (fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨p.val.1, hypercubicOpenPlaquette p⟩)
    (Γ := hypercubicNeighbours (L + 1) d) (g := 2 * d) (h := 4 * (d * d - d))
    hypercubicOpenEmb_injective hl hp card_filter_mem_linkEnds_hypercubicOpen
    card_filter_mem_vertices_hypercubicOpenPlaquette card_graphBall_hypercubicNeighbours_le S₀
  refine key (fun e x hx y hy ↦ ?_) fun p x hx y hy ↦ ?_
  · have h2 : ∀ x ∈ (hypercubicOpen L d).linkEnds e, ∀ i,
        hypercubicOpenEmb x i = hypercubicOpenEmb e.val.1 i ∨
          hypercubicOpenEmb x i = hypercubicOpenEmb e.val.1 i + 1 := fun x hx i ↦ by
      rcases (Lattice.mem_linkEnds _).mp hx with rfl | rfl
      exacts [.inl rfl, h1 _ _ _ i]
    exact eq_or_hypercubicNeighbours_adj (h2 x hx) (h2 y hy)
  · have h2 : ∀ x ∈ (hypercubicOpenPlaquette p).vertices, ∀ i,
        hypercubicOpenEmb x i = hypercubicOpenEmb p.val.1 i ∨
          hypercubicOpenEmb x i = hypercubicOpenEmb p.val.1 i + 1 := fun x hx i ↦ by
      rw [vertices_hypercubicOpenPlaquette] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact h1 _ _ _ i
      · rw [hypercubicOpenEmb_step, hypercubicOpenEmb_step]
        by_cases h : i = p.val.2.val.1
        · subst h; exact .inr (by simp [p.val.2.property])
        · rw [Pi.add_apply _ (Pi.single p.val.2.val.1 1), Pi.single_eq_of_ne h, add_zero,
            ← hypercubicOpenEmb_step _ _ p.property.2]
          exact h1 _ _ _ i
      · exact h1 _ _ _ i
    exact eq_or_hypercubicNeighbours_adj (h2 x hx) (h2 y hy)

end Open

end LGT
