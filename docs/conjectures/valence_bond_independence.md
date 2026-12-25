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
| The coverings of the checkerboard lattice, arXiv:2607.15813, have at least `N_p + 2` independent relations | paper, below |
| They have exactly `N_p + 2` relations, on every connected 4-regular graph | open; true in all computations |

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

## The checkerboard lattice

arXiv:2607.15813v1 (`combined_RVB.tex`) considers coverings with one singlet on every crossed plaquette. Their number is that of
the six-vertex configurations. The source notes that the number of independent states scales "asymptotically as (if not outright equal to)
`(4/3)^{3N_p/4}`" (line 284), and that "our numerical checks for small lattices resulted in a rank of `G` slightly smaller
than the size of the Klein subspace" (line 417).

**Setting.** Let the spins be the edges of a 4-regular graph with `V` vertices, the plaquettes. A covering is an Eulerian
orientation `S`, and its state is the product over the vertices of the singlet of the two incoming edges.

**Numerics** (`numerics/checkerboard_relations.py`, modulo a prime). The number of coverings minus the rank is `V + 2` on all connected
graphs that were tried: the tori below, `K₅`, `K₄,₄`, the octahedron, 14 random simple graphs with 6 to 9 vertices, and cycles
of 2 to 5 vertices with double edges.

| Torus | 2×2 | 2×3 | 2×4 | 3×3 | 2×5 | 3×4 | 2×6 | 3×5 | 2×7 | 4×4 |
|---|---|---|---|---|---|---|---|---|---|---|
| Coverings | 18 | 44 | 114 | 148 | 308 | 548 | 858 | 2116 | 2444 | 2970 |
| Rank | 12 | 36 | 104 | 137 | 296 | 534 | 844 | 2099 | 2428 | 2952 |
| Relations | 6 | 8 | 10 | 11 | 12 | 14 | 14 | 17 | 16 | 18 |

From `2 × 3` to `4 × 4`, except for `2 × 7`, the states in every single winding sector were also computed: they are independent there.

**The relations, on paper.** Orient the edges once and for all, and let `y_e ∈ ℂ²` be the spinor of the edge `e`. Consider the square
matrix with a row for every edge and two columns for every vertex; the row of `e` is `p_e y_e` at the head of `e`, `-q_e y_e` at its
tail, and zero elsewhere. By the Laplace expansion along pairs of columns its determinant is `Σ_S ε_S Π_v [y y']_v Π_e (p_e or q_e)`,
where `ε_S` is a sign and `p_e` is taken if `S` agrees with the fixed orientation at `e`. For `p = q = 1` every vector that is constant on the vertices
is in the kernel. The kernel has dimension at least two, so the determinant vanishes there together with its first derivatives. Hence

`Σ_S ε_S (α + Σ_e β_e S_e) |S⟩ = 0`, `S_e = ±1`, for all `α, β_e`.

*They are `V + 2` on a connected graph.* If `α + Σ β_e S_e` vanishes for all `S`, the reversal of `S` gives `α = 0` and `Σ β_e S_e = 0`.
Every cycle can be oriented as a cycle inside an Eulerian orientation, since the other edges have even degrees. Reversing the cycle
shows that `β` vanishes on it. So the linear functions modulo these `β` are the dual of the cycle space, of dimension `2V - V + 1 = V + 1`,
and the constants add one.

**Open:** that there are no other relations. Then the number of independent coverings is that of the six-vertex configurations minus `N_p + 2`,
and the entropy per site quoted in the source is not changed.

The proof in the source that coverings with a few fixed singlets are independent uses two finite statements given as "Numerical Result"
(lines 662–676). They are not proved here.
