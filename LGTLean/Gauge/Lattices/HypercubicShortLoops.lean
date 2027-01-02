/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.ShortLoops

/-!
# Every vertex of a hypercubic lattice lies on a square

Two lattices are considered, in the conventions of arXiv:1804.02082, lines 150–188: the box
`{0, …, L - 1}^d` with open boundary conditions (`LGT.hypercubicOpen L d`) and the torus `(ℤ_L)^d`
(`LGT.hypercubicTorus L d`). If `L ≥ 2` and `d ≥ 2`, then through every vertex there is a closed
path of four different links, starting at this vertex. This is the property
`LGT.Lattice.HasShortLoops 4`: each vertex is the base point of a nonempty closed path of at most
four links without repetition.

In the box a vertex on the boundary is not always the lower corner of a square. It is the lower or
upper end of a link in any given direction, this link belongs to a square, and the path around the
square can be started at any of its vertices.

## Main results

* `LGT.exists_hypercubicOpenPlaquette_of_link` — every link of the box lies in a square.
* `LGT.hasShortLoops_hypercubicOpen` — the box.
* `LGT.hasShortLoops_hypercubicTorus` — the torus.
-/

namespace LGT

variable {L d : ℕ}

/-- A vertex lies at the lower or upper end of a link of any given direction. -/
private theorem exists_lower_corner (hL : 1 < L) (x : Fin d → Fin L) (i : Fin d) :
    ∃ (y : Fin d → Fin L) (h : (y i : ℕ) + 1 < L), x = y ∨ x = hypercubicOpenStep y i h := by
  by_cases h : (x i : ℕ) + 1 < L
  · exact ⟨x, h, Or.inl rfl⟩
  let y := Function.update x i (⟨(x i : ℕ) - 1, by omega⟩ : Fin L)
  have hy : (y i : ℕ) = (x i : ℕ) - 1 := by simp [y]
  refine ⟨y, by omega, Or.inr ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [hypercubicOpenStep_self]
    omega
  · rw [hypercubicOpenStep_of_ne _ _ hj]
    simp [y, hj]

/-- For `L ≥ 2`, a link of the box `{0, …, L - 1}^d` lies in a plaquette whose other direction is
`j`, for each direction `j` different from that of the link. -/
theorem exists_hypercubicOpenPlaquette_of_link (hL : 1 < L)
    (e : HypercubicOpenLink L d) (j : Fin d) (hij : e.val.2 ≠ j) :
    ∃ p : HypercubicOpenPlaquetteIndex L d, e ∈ (hypercubicOpenPlaquette p).links := by
  obtain ⟨⟨x, i⟩, hi⟩ := e
  change i ≠ j at hij
  change (x i : ℕ) + 1 < L at hi
  obtain ⟨y, hj, h | h⟩ := exists_lower_corner hL x j
  · subst y
    refine ⟨⟨(x, ⟨(i, j), hij⟩), hi, hj⟩, ?_⟩
    rw [links_hypercubicOpenPlaquette]
    exact Finset.mem_insert_self _ _
  · subst x
    have hi' : (y i : ℕ) + 1 < L := by rwa [hypercubicOpenStep_of_ne _ _ hij] at hi
    refine ⟨⟨(y, ⟨(i, j), hij⟩), hi', hj⟩, ?_⟩
    rw [links_hypercubicOpenPlaquette]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- For `L ≥ 2` and `d ≥ 2`, each vertex of the box `{0, …, L - 1}^d`, also on its boundary, is the
base point of a closed path of four different links. -/
theorem hasShortLoops_hypercubicOpen (hL : 1 < L) (hd : 2 ≤ d) :
    (hypercubicOpen L d).HasShortLoops 4 := by
  intro x
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  obtain ⟨y, hy, hx⟩ := exists_lower_corner hL x i
  let e : HypercubicOpenLink L d := ⟨(y, i), hy⟩
  obtain ⟨p, hp⟩ := exists_hypercubicOpenPlaquette_of_link hL e j (by simp [e, i, j])
  obtain ⟨q, hq, hl⟩ := (hypercubicOpenPlaquette p).exists_rebase_of_mem_links hp hx
  have h4 : q.length = 4 := by simp [hl, hypercubicOpenPlaquette, Lattice.Path.length]
  exact ⟨q, by omega, h4.le, by rw [hq, card_links_hypercubicOpenPlaquette, h4]⟩

/-- For `L ≥ 2` and `d ≥ 2`, each vertex of the torus `(ℤ_L)^d` is the base point of a closed path
of four different links. -/
theorem hasShortLoops_hypercubicTorus [NeZero L] [Fact (1 < L)] (hd : 2 ≤ d) :
    (hypercubicTorus L d).HasShortLoops 4 := by
  intro x
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have h4 : (hypercubicPlaquette x i j).length = 4 := by
    simp [hypercubicPlaquette, Lattice.Path.length]
  exact ⟨hypercubicPlaquette x i j, by omega, h4.le,
    (card_links_hypercubicPlaquette x (by simp [i, j] : i ≠ j)).trans h4.symm⟩

end LGT
