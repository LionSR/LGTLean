# Local independence of singlets on polygonal cells

Lean files: `LGTLean/Net/PolygonCell.lean`, `ValenceBondIndependence.lean`, `ValenceBondCubic.lean`.

> we conjecture that all cells where the `n` inner sites form a single polygon, and each inner site is linked to
> exactly one of `n` boundary sites, have the local independence property. Examples of such cells, for which we have
> verified this, are given in Figs. […], corresponding to `n = 3,4,5,6,7`. For all lattices that can be covered by any
> combination of such cells […], we thus have the linear independence of NNVB states.
> (arXiv:1101.1621v4, `lin_independence_Sep15.tex`, lines 686–693)

| Statement | Status |
|---|---|
| The conjecture, for every `n ≥ 3` | Lean, `PolygonCell.iSupIndep_cellSpace` |
| Linear independence of the valence bond states of a finite graph covered by such cells, of any sizes | Lean, `ValenceBond.linearIndependent_ket` |
| Every finite simple graph of degree at most three without `K₄` and `K₃,₃` | Lean, `ValenceBond.linearIndependent_ket_of_degree_le_three` |
| The same for cycles of length at least five only | Lean, `ValenceBond.linearIndependent_ket_of_five_le_egirth` |
| `K₄` and `K₃,₃` are exceptions | Lean, `not_linearIndependent_ket_top`, `not_linearIndependent_ket_bipartite` |
| The checkerboard lattice, arXiv:2607.15813 | open, see below |

The sites of a cell are different, and so are the outer sites. On a finite graph this excludes tori that are too small.
Links between outer sites are allowed.

## Proof

A covering of the cell is a matching `M` of the cycle; the sites `i` that `M` leaves out are joined to their outer
sites. Let `Σ_M s_M ω_M(τ) = 0`, where `s_M` is the product of the singlets, `τ` are the outer spins and `ω_M` does not
depend on the outer spins that `M` uses. Contract the inner spins with spinors `y_i`. A singlet on `(i, i+1)` becomes the
bracket `[y_i, y_{i+1}]`, which vanishes for equal spinors, and a singlet to an outer site becomes `[y_i, τ_i]`.

* *`M₀` with no edge or at least two.* There are spinors with `y_i = y_{i+1}` exactly for the edges outside of `M₀`:
  number the arcs between the edges of `M₀` in turn. For one edge this is impossible, as the cycle closes. They can be
  chosen with `[y_i, τ_i] ≠ 0`. Only the matchings contained in `M₀` remain, and by induction on the
  number of edges only `M₀`. So `ω_{M₀} = 0`.
* *`M₀ = {(p, p+1)}`.* Let all spinors be equal to `τ_p` except `y_{p+1}`. The edges `(p, p+1)` and `(p+1, p+2)` remain,
  and a matching that does not use `p` contributes `[y_p, τ_p] = 0`. The outer spins other than those at `p` and `p+1` are
  chosen opposite to `τ_p`, so that the remaining term has a nonzero factor; this is allowed because `ω_{M₀}` does not
  depend on them. So `ω_{M₀} = 0`.

The step to a lattice is the argument of the source: a relation holds separately for the coverings that agree on a cell.

## Graphs of degree at most three

The source treats lattices one at a time. In fact only two connected graphs of degree at most three fail, `K₄` (rank 2 of 3) and
`K₃,₃` (rank 5 of 6).

1. *Shared outer sites.* The proof above uses the outer sites only for `M₀ = {(p, p+1)}`, where one of the sites `p`, `p+1`
   must have an outer site that the sites off the edge do not share. So it also covers cells with some coincidences.
2. *Induction.* Fix a set `A` of sites on which the coverings in a relation agree, and let `H` be the graph on the other
   sites. Take the shortest cycle of `H`. It has no chord. A common outer neighbour of two of its sites is only possible for
   three or four sites, since it would shorten a longer cycle. If the condition in 1 fails, then either three sites have one common
   neighbour, which is `K₄`, or in a cycle `a, b, c, d` the sites `a, c` share `x` and `b, d` share `z`. If `x` and `z`
   are neighbours this is `K₃,₃`; otherwise the cycle `a, b, c, x` satisfies the condition. The relation then holds separately for the coverings
   that agree on the cell, and `A` grows.
3. *End.* If `H` has no cycle, the parity of the number of sites on one side of an edge decides whether it is occupied.

*Numerics* (`numerics/valence_bond_rank.py`, exact ranks modulo a prime): among the 1, 2, 5, 19, 85 connected cubic graphs with 4, 6, 8, 10, 12
sites, `K₄` and `K₃,₃` are the only ones with dependent states. For degree four the statement is different; the checkerboard
lattice has relations.

## Literature

Searched on 2026-12-25. The source proves the kagome cell in an earlier paper and verifies the others by computer. No
proof for general `n` was found. The thesis of the first author (Washington University, "Physics of Resonating Valence
Bond Spin Liquids") could not be opened from here; it may contain more on these cells.

## A further candidate

arXiv:2607.15813 (`combined_RVB.tex`). The checkerboard lattice has two dimers for each crossed plaquette.

* Two finite statements carry the proof there and are given as "Numerical Result" (lines 662–676): "Consider a `3×1` patch
  made of three plaquettes […]. If the boundary condition defined by arrows through the bottom dashed rectangle is fixed so
  that at least two arrows are incoming, then the corresponding configurations are linearly independent."; and "If the directions of
  *two* arrows are fixed within a single plaquette, then the singlet configurations on that plaquette that are consistent with the
  two fixed arrows are linearly independent."
* The number of independent ground states scales "asymptotically as (if not outright equal to) `(4/3)^{3N_p/4}`" (line 284),
  while "our numerical checks for small lattices resulted in a rank of `G` slightly smaller than the size of the Klein
  subspace" (line 417). The exact rank is open.
