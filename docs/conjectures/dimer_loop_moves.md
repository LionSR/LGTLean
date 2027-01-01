# Local moves of the dimer-loop model in a flux sector

Lean files: `LGTLean/Net/HeightMoves.lean`, `LGTLean/Models/QuantumDimer/DimerLoop.lean`.

> The basic idea is to identify a minimal set of local moves which suffice to go from any dimer-loop configuration to any
> other in a given fixed flux sector. […] While we do not have a rigorous proof of this fact, we believe that one such minimal
> set for the square lattice dimer-loop model comprises four different types of updates acting on an elementary plaquette that
> have configurations amenable to the execution of these moves.
> (arXiv:2305.07012v3, `fluxfrac_resubX.tex`, lines 668–670)

The four moves are the exchange of two parallel dimers, the exchange of two parallel loop segments, the conversion of a
loop of length four to two parallel dimers, and the absorption of a dimer by a loop segment that is parallel and adjacent to it, each with its
inverse.

| Statement | Status |
|---|---|
| On an `a × b` torus, `a, b` even, the moves connect all configurations with the same flux if `\|Φ_x\|/a + \|Φ_y\|/b < M/2`, `M = 2` | Lean, `DimerLoop.reflTransGen_move` |
| The same for all fillings `M`, in particular for dimers, `M = 1` | Lean, same theorem |
| For some extreme fluxes the statement is false: on the `4 × 4` torus there are two configurations with the same flux, one of which allows no move | Lean, `DimerLoop.exists_frozen` |
| All fluxes satisfy `\|Φ_x\|/a + \|Φ_y\|/b ≤ M/2` | paper, below |
| The exchange of two parallel dimers is not needed | paper: it is two of the other moves |

So the belief is correct except for extreme fluxes, where it depends on the lattice.

## Proof

Put `m = 2` on a link with a dimer, `1` on a link of a loop, and `0` otherwise. The configurations are the nonnegative integer
functions with sum `M = 2` at every site. A move lowers two opposite links of a plaquette by one and raises the other two. If the
two lowered links have the values `(1,1)`, `(2,2)` or `(2,1)`, this is one of the last three moves of the source or an inverse. The exchange of two dimers
is `(2,2) → (1,1) → (0,0)` on the lowered links.

1. *Heights.* The difference of two configurations with the same flux is the difference of a function `h` on the plaquettes across the
   links, with the sign of the sublattice.
2. *Lowering.* Consider a maximum of `h`. If the move that lowers `h` there is not possible, one of the two links that it lowers is empty in both
   configurations, and the plaquette behind it is another maximum. So one gets a walk along maxima that crosses empty links only.
3. *No closed walks.* The heights of the first configuration relative to the uniform one, `M/4` on every link, increase across an empty link by
   `M/4 ± Φ_y/b` or `M/4 ± Φ_x/a`, and the two cases alternate along the walk. If the sum of the two is positive, the heights increase
   along the walk, up to a term that depends on the sublattice of the plaquette. So the walk ends, and there a move is possible.

*The bound on the flux.* `b Φ_x` and `a Φ_y` are the staggered sums over all vertical and all horizontal links, so
`b |Φ_x| + a |Φ_y| ≤ Σ_e m_e = M a b / 2`.

*The counterexample.* `M = 2`, dimers on the horizontal links with `x + y = 2` and on the vertical ones with `x + y = 0` modulo 4, or the other way round.
Both have the flux `(2, 2)`.

## Numerics

`numerics/dimer_loop_moves.py`, exact enumeration. On the `4 × 4` torus with `M = 2` there are 24962 configurations. All sectors with
`|Φ_x| + |Φ_y| < 4` are connected. Among the extreme ones, `(2, 2)` has 3 configurations in 3 components, `(1, 3)` has 2 in 2, and `(0, 4)` has one
configuration. On the `4 × 6` torus with `M = 1` and the `2 × 6` torus with `M = 2` all sectors are connected, also the extreme ones.

## Literature

For domino tilings of simply connected regions the argument with heights is classical; on a torus there can be closed walks. No statement for the dimer-loop
model was found in a short search on 2026-12-26.
