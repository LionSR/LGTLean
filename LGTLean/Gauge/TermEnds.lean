/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Gauge.PathVertices
import LGTLean.Net.OverlapBalls

/-!
# The graph of the local terms of a Kogut–Susskind Hamiltonian

The local terms of a Kogut–Susskind Hamiltonian with hopping along the links are the plaquettes, the
electric terms of the links, the mass terms of the vertices and the hops along the links, indexed by
`P ⊕ E ⊕ V ⊕ E`. `LGT.Lattice.termEnds` is the set of vertices that such a term touches: the
vertices of the plaquette, the two ends of the link, the vertex. Two terms are neighbours in the
overlap graph of these sets if they touch a common vertex.

If at most `g` links end at a vertex and at most `h` plaquettes pass through it, at most
`h + 2 g + 1` terms touch it. If moreover the lattice is mapped injectively to a graph whose balls
of radius `r` have at most `(2 r + 1)^d` vertices, and any two vertices of a link or of a plaquette
are mapped to neighbours, then a ball of radius `r` around a term contains at most
`3^d (h + 2 g + 1) (1 + r)^d` terms.

## Main definitions

* `LGT.Lattice.termEnds` — the vertices of a local term.

## Main results

* `LGT.Lattice.card_filter_mem_termEnds_le` — the number of terms at a vertex.
* `LGT.Lattice.hasBallGrowth_termEnds` — the growth of the balls in the graph of the terms.
-/

open Finset ManyBody

namespace LGT

namespace Lattice

variable {V E P : Type*} [DecidableEq V] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The vertices of a local term**: those of a plaquette, the two ends of a link for an electric
term and for a hopping term, and the vertex of a mass term. -/
def termEnds : P ⊕ E ⊕ V ⊕ E → Finset V
  | .inl p => (plaq p).2.vertices
  | .inr (.inl e) => Λ.linkEnds e
  | .inr (.inr (.inl v)) => {v}
  | .inr (.inr (.inr e)) => Λ.linkEnds e

/-- Every term touches a vertex. -/
theorem termEnds_nonempty : ∀ a, (Λ.termEnds plaq a).Nonempty
  | .inl p => ⟨_, (plaq p).2.fst_mem_vertices⟩
  | .inr (.inl _) => insert_nonempty _ _
  | .inr (.inr (.inl v)) => singleton_nonempty v
  | .inr (.inr (.inr _)) => insert_nonempty _ _

/-- **The ends of a link of a path are vertices of the path.** -/
theorem linkEnds_subset_vertices {x y : V} (p : Λ.Path x y) {e : E} [DecidableEq E]
    (he : e ∈ p.links) : Λ.linkEnds e ⊆ p.vertices := fun v hv ↦ by
  rcases Λ.mem_linkEnds.mp hv with rfl | rfl
  · exact p.mem_vertices_of_joins he (w := Λ.dst e) (.inl ⟨rfl, rfl⟩)
  · exact p.mem_vertices_of_joins he (w := Λ.src e) (.inr ⟨rfl, rfl⟩)

variable [Fintype E] [Fintype P]

/-- **The number of terms at a vertex**: with at most `g` links ending at a vertex and at most `h`
plaquettes through it, at most `h + 2 g + 1` terms touch it. -/
theorem card_filter_mem_termEnds_le [Fintype V] {g h : ℕ} {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g)
    (hh : #{p | v ∈ (plaq p).2.vertices} ≤ h) :
    #{a | v ∈ Λ.termEnds plaq a} ≤ h + 2 * g + 1 := by
  have h1 : #{a | v ∈ Λ.termEnds plaq a} = #{p | v ∈ (plaq p).2.vertices} +
      (#{e | v ∈ Λ.linkEnds e} + (#{w | v ∈ ({w} : Finset V)} + #{e | v ∈ Λ.linkEnds e})) := by
    rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [card_filter]
    rfl
  have h2 : #{w | v ∈ ({w} : Finset V)} = 1 := by simp [filter_eq]
  omega

variable {W : Type*} [Fintype W] {Γ : SimpleGraph W} {pos : V → W}

/-- **The balls in the graph of the terms.** Let the vertices be mapped injectively to a graph whose
balls of radius `r` have at most `(2 r + 1)^d` vertices, any two vertices of a link or of a
plaquette going to equal or neighbouring ones. With at most `g` links and `h` plaquettes at a
vertex, at most `3^d (h + 2 g + 1) (1 + r)^d` terms are within distance `r` of a given one. -/
theorem hasBallGrowth_termEnds (hpos : Function.Injective pos)
    (hlink : ∀ e, ∀ x ∈ Λ.linkEnds e, ∀ y ∈ Λ.linkEnds e,
      pos x = pos y ∨ Γ.Adj (pos x) (pos y))
    (hplaq : ∀ p, ∀ x ∈ (plaq p).2.vertices, ∀ y ∈ (plaq p).2.vertices,
      pos x = pos y ∨ Γ.Adj (pos x) (pos y)) {g h : ℕ} (hg : ∀ v, #{e | v ∈ Λ.linkEnds e} ≤ g)
    (hh : ∀ v, #{p | v ∈ (plaq p).2.vertices} ≤ h) {d : ℕ}
    (hball : ∀ x r, #(graphBall Γ x r) ≤ (2 * r + 1) ^ d) (S₀ : Finset (P ⊕ E ⊕ V ⊕ E)) :
    HasBallGrowth (SimpleGraph.overlapGraph (Λ.termEnds plaq)) S₀
      (3 ^ d * (h + 2 * g + 1 : ℕ)) d := by
  have := Fintype.ofInjective pos hpos
  refine hasBallGrowth_overlapGraph (Γ := Γ) (pos := pos) (fun a ↦ ?_) hpos
    (Λ.termEnds_nonempty plaq) (fun v ↦ Λ.card_filter_mem_termEnds_le plaq (hg v) (hh v)) hball S₀
  rcases a with p | e | v | e
  · exact hplaq p
  · exact hlink e
  · intro x hx y hy
    rw [termEnds, mem_singleton] at hx hy
    exact .inl (by rw [hx, hy])
  · exact hlink e

end Lattice

end LGT
