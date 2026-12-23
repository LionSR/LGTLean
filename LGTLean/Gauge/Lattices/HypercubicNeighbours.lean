/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.PathVertices
import LGTLean.Net.ConnectedColouring

/-!
# The neighbours of a vertex of the hypercubic torus

The numbers of links and plaquettes at a vertex of the periodic hypercubic lattice `(ℤ_L)^d`, and
the growth of its balls in the graph in which two vertices are neighbours if they differ by at
most one step in every direction: a ball of radius `r` has at most `(2 r + 1)^d` vertices. The
links, the plaquettes and the elementary cubes are connected in this graph. These numbers enter
the bounds on the violation of the Gauss laws of a lattice gauge theory.

## Main definitions

* `LGT.hypercubicNeighbours` — the graph of the vertices that differ by `-1`, `0` or `1` in every
  direction.

## Main results

* `LGT.card_filter_mem_linkEnds_hypercubic` — at most `2 d` links end at a vertex.
* `LGT.card_filter_mem_vertices_hypercubicPlaquette` — at most `4 d (d - 1)` plaquettes with
  orientation pass through a vertex.
* `LGT.card_graphBall_hypercubicNeighbours_le` — a ball of radius `r` has at most `(2 r + 1)^d`
  vertices.
* `LGT.isConnectedIn_hypercubicPlaquette` — the plaquettes are connected.
-/

open Finset ManyBody

namespace LGT

variable {L d : ℕ}

section Counting

/- The decidable equality of the vertices is a variable, so that the statements apply to the one of
a linear order of the vertices, as used for the Jordan–Wigner strings. -/
variable [DecidableEq (Fin d → ZMod L)]

/-- The vertices of a plaquette: `x`, `x + μ̂`, `x + ν̂ + μ̂` and `x + ν̂`. -/
theorem vertices_hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).vertices =
      {x, x + Pi.single μ 1, x + Pi.single ν 1 + Pi.single μ 1, x + Pi.single ν 1} := by
  simp only [hypercubicPlaquette, Lattice.Path.vertices, Lattice.Path.vertices_cast]
  ext y
  simp only [mem_insert, mem_singleton]
  tauto

/-- A plaquette has at most four vertices. -/
theorem card_vertices_hypercubicPlaquette_le (x : Fin d → ZMod L) (μ ν : Fin d) :
    #(hypercubicPlaquette x μ ν).vertices ≤ 4 := by
  rw [vertices_hypercubicPlaquette]
  exact card_le_four

/-- The two orientations of a plaquette have the same vertices. -/
theorem vertices_hypercubicPlaquette_swap (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x ν μ).vertices = (hypercubicPlaquette x μ ν).vertices := by
  rw [vertices_hypercubicPlaquette, vertices_hypercubicPlaquette,
    add_right_comm x (Pi.single μ 1) (Pi.single ν 1)]
  ext y
  simp only [mem_insert, mem_singleton]
  tauto

/-- **At most `2 d` links end at a vertex.** -/
theorem card_filter_mem_linkEnds_hypercubic [NeZero L] (v : Fin d → ZMod L) :
    #{e | v ∈ (hypercubicTorus L d).linkEnds e} ≤ 2 * d := by
  let f : Fin d × Bool → (Fin d → ZMod L) × Fin d := fun a ↦
    (cond a.2 (v - Pi.single a.1 1) v, a.1)
  have h1 : ({e | v ∈ (hypercubicTorus L d).linkEnds e} : Finset ((Fin d → ZMod L) × Fin d)) ⊆
      univ.image f := by
    rintro ⟨x, μ⟩ h
    simp only [Lattice.linkEnds, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h
    rw [mem_image]
    rcases h with h | h
    · exact ⟨(μ, false), mem_univ _, by simp [f, h]⟩
    · exact ⟨(μ, true), mem_univ _, by simp [f, h]⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- **At most `4 d (d - 1)` plaquettes with orientation pass through a vertex**: the vertex is one
of the four corners. -/
theorem card_filter_mem_vertices_hypercubicPlaquette [NeZero L] (v : Fin d → ZMod L) :
    #{p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} |
      v ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).vertices} ≤ 4 * (d * d - d) := by
  let f : (Bool × Bool) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} →
      (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} := fun a ↦
    (cond a.1.1 (cond a.1.2 (v - Pi.single a.2.val.1 1 - Pi.single a.2.val.2 1)
      (v - Pi.single a.2.val.1 1)) (cond a.1.2 (v - Pi.single a.2.val.2 1) v), a.2)
  have h1 : ({p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} |
      v ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).vertices} : Finset _) ⊆
      univ.image f := by
    rintro ⟨x, a⟩ h
    simp only [vertices_hypercubicPlaquette, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton] at h
    rw [mem_image]
    rcases h with h | h | h | h
    · exact ⟨((false, false), a), mem_univ _, by simp [f, h]⟩
    · exact ⟨((true, false), a), mem_univ _, by simp [f, h]⟩
    · exact ⟨((true, true), a), mem_univ _, by simp [f, h]⟩
    · exact ⟨((false, true), a), mem_univ _, by simp [f, h]⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, card_ne_directions]
  rfl

end Counting

/-! ### The graph of neighbours -/

variable (L d) in
/-- **The graph of neighbours on the hypercubic torus**: two different vertices are neighbours if
they differ by `-1`, `0` or `1` in every direction. -/
def hypercubicNeighbours : SimpleGraph (Fin d → ZMod L) where
  Adj x y := x ≠ y ∧ ∀ i, ∃ k : ℤ, |k| ≤ 1 ∧ y i = x i + k
  symm := ⟨fun x y h ↦ ⟨h.1.symm, fun i ↦ by
    obtain ⟨k, hk, h1⟩ := h.2 i
    exact ⟨-k, by rwa [abs_neg], by rw [h1]; push_cast; ring⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A walk of `n` steps changes every coordinate by at most `n`. -/
theorem exists_int_of_walk {x y : Fin d → ZMod L} (p : (hypercubicNeighbours L d).Walk x y)
    (i : Fin d) : ∃ k : ℤ, |k| ≤ p.length ∧ y i = x i + k := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h q ih =>
    obtain ⟨k, hk, h1⟩ := ih
    obtain ⟨l, hl, h2⟩ := h.2 i
    refine ⟨l + k, ?_, by rw [h1, h2]; push_cast; ring⟩
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith [abs_add_le l k]

/-- **A ball of radius `r` has at most `(2 r + 1)^d` vertices.** -/
theorem card_graphBall_hypercubicNeighbours_le [NeZero L] (x : Fin d → ZMod L) (r : ℕ) :
    #(graphBall (hypercubicNeighbours L d) x r) ≤ (2 * r + 1) ^ d := by
  classical
  have h1 : graphBall (hypercubicNeighbours L d) x r ⊆
      (Fintype.piFinset fun _ : Fin d ↦ Icc (-(r : ℤ)) r).image fun k i ↦ x i + (k i : ZMod L) := by
    intro y hy
    rw [mem_graphBall] at hy
    have hne : (hypercubicNeighbours L d).edist x y ≠ ⊤ := fun h ↦ by
      rw [h] at hy
      exact absurd hy (by simp)
    obtain ⟨p, hp⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
    have hpr : p.length ≤ r := by
      rw [← hp] at hy
      exact_mod_cast hy
    choose k hk h2 using exists_int_of_walk p
    refine mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i ↦ ?_, funext fun i ↦ (h2 i).symm⟩
    exact mem_Icc.mpr (abs_le.mp ((hk i).trans (by exact_mod_cast hpr)))
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  exact Nat.pow_le_pow_left (by lia) d

/-- Two different vertices that differ by a vector with entries `0` and `1` are neighbours. -/
theorem hypercubicNeighbours_adj_add {x a : Fin d → ZMod L} (ha : a ≠ 0)
    (h : ∀ i, a i = 0 ∨ a i = 1) : (hypercubicNeighbours L d).Adj x (x + a) :=
  ⟨fun h' ↦ ha (by simpa using h'.symm), fun i ↦ (h i).elim
    (fun h1 ↦ ⟨0, by simp, by simp [h1]⟩) fun h1 ↦ ⟨1, by simp, by simp [h1]⟩⟩

variable [Fact (1 < L)]

theorem hypercubicNeighbours_adj_single (x : Fin d → ZMod L) (μ : Fin d) :
    (hypercubicNeighbours L d).Adj x (x + Pi.single μ 1) :=
  hypercubicNeighbours_adj_add (single_one_ne_zero μ) fun i ↦ by
    by_cases h : i = μ
    · subst h
      exact .inr (by simp)
    · exact .inl (by simp [h])

/-- **The plaquettes are connected.** -/
theorem isConnectedIn_hypercubicPlaquette [DecidableEq (Fin d → ZMod L)]
    (x : Fin d → ZMod L) (μ ν : Fin d) :
    IsConnectedIn (hypercubicNeighbours L d) (hypercubicPlaquette x μ ν).vertices := by
  have h1 := (isConnectedIn_pair (hypercubicNeighbours_adj_single x μ)).union
    (isConnectedIn_pair (hypercubicNeighbours_adj_single x ν)) (by simp)
  have h2 := h1.union (isConnectedIn_pair (hypercubicNeighbours_adj_single (x + Pi.single ν 1) μ))
    (by simp)
  convert h2 using 1
  rw [vertices_hypercubicPlaquette]
  ext y
  simp only [mem_insert, mem_singleton, mem_union]
  tauto

end LGT
