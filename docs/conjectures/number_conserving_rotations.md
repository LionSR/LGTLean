# Particle number conserving rotations on a ring with one additional bond

Lean files: `LGTLean/Net/{HoppingLie,HoppingGraph}.lean`. This is a statement about spin chains, not about a gauge theory.

| Statement | Status |
|---|---|
| Connected graph with a triangle: the rotations on the edges generate all antisymmetric real matrices that conserve the particle number, `⊕_k so(D_k)` with `D_k = binom(N, k)` | Lean, `ManyBody.lieSpan_pairRot` |
| In the sector with `k` particles they generate `so(D_k)`, for every `k` | Lean, `ManyBody.lieSpan_sectorRot` |
| Ring of `N ≥ 4` sites with one bond `(i, i+2)`: the same, for every `N`, `k` and `i` | Lean, `ManyBody.lieSpan_ring` |
| Ring or open chain without the additional bond: dimension `N(N-1)/2` in a sector | Lean proves the faithful ordered exterior action at each nontrivial weight on the [path and cycle](../new-results/hopping_classification.md). The numerical dimension follows on paper |
| Connected graphs without a triangle | Lean for all connected simple graphs with at least four sites, [classification](../new-results/hopping_classification.md) |
| The Hubbard circuits of the source | not treated |

## The statement of the source

arXiv:2610.07173v1, `main.tex`. Line 174: "For all finite systems and sectors examined, adding a single NNN connection enlarges the DLA to the full special orthogonal Lie algebra `so(D_{N,k})` within the fixed-excitation sector". It is a numerical
observation, not a stated conjecture; the table at line 396 has the five sectors `(N, k) = (4,2), (6,3), (8,2), (8,3), (8,4)`. No proof is given; the text points out that the additional generator is not quadratic in fermions.

**Generators.** `σ_i⁺ σ_j⁻ - σ_i⁻ σ_j⁺` (up to a factor `½` with the angle), for the nearest neighbours on the ring and for one further pair at distance two. The formula is in the supplement, equation `supp_SE`, with the sentence "The same
spin-exchange form is used for both nearest-neighbor and additional non-nearest-neighbor connections in the XXZ circuit". There is no Jordan–Wigner string. This matters: with the string the additional generator would be the commutator of two others.

## Proof

Write `R_ij` for the generator on the pair `i, j`, and `F_K(S, T)` for the rotation in the plane of two configurations `S, T ⊆ K` with the same number of particles, with the identity outside `K`. Then `R_ij = F_{ij}({i}, {j})`. Call a Lie algebra *full on `K`* if it contains all
`F_K(S, T)`.

**1. The triangle.** `[R_ik, R_kj]` is `R_ij` multiplied by `+1` if the site `k` is empty and by `-1` if it is occupied. Together with `R_ij` this gives the two terms separately. So the three rotations on a triangle generate a Lie algebra that is full on it.

**2. Adding a site.** Let the Lie algebra be full on `K`, `|K| ≥ 3`, and contain `R_rx` with `r ∈ K`, `x ∉ K`. For `S ∋ r` and `T ∌ r` the commutator `[F_K(S, T), R_rx]` is a sum of two rotations on `K ∪ {x}`, in the planes of `T` and `S - r + x`, and of `S + x` and `T + r`. As
`|K| ≥ 3` there is a third configuration `U` on `K` with the same number of particles, and the commutator with `F_K(U, T)` leaves one rotation, in the plane of `U` and `S - r + x`. Commutators with the `F_K` move it to all planes, so the Lie algebra is full on `K ∪ {x}`.

**3. Conclusion.** In a connected graph the triangle can be enlarged one site at a time to the whole graph. The rotations in the coordinate planes span the antisymmetric matrices. On the ring with the bond `(i, i+2)` the triangle is `i, i+1, i+2`.

The proof does not use that the ring is closed; the open chain with one such bond has the same property. It treats all particle numbers together, so rotations in different sectors can be chosen independently.

## What is known

* If the generators are the rotations on **all** pairs, the statement for a sector is Proposition `prop:universal_so_w` of arXiv:2605.00979v2 (`lie_qc.tex`, line 217). Its proof also starts from the commutator of step 1, and uses every `R_ij` as a generator. Given step 2, the present statement reduces to this case.
* arXiv:2309.15547v4 (`Quantum.tex`, line 267) leaves the dependence of the dimension on the graph to future work.
* No proof for one additional bond was found, in a short search. The step from all pairs to a triangle is elementary, and the statement may be known to experts.

## Graphs without a triangle

See the [simultaneous graph classification](../new-results/hopping_classification.md) for the proof, the precise
comparison with the literature and 772 modular rank checks. In particular a triangle is sufficient but can be
replaced by any odd cycle together with a vertex of degree at least three.

Computed by `numerics/number_conserving_rotations.py`. On a bipartite graph the particle numbers `k` and `N - k` are not independent: for the star with three edges the dimensions in the sectors are `6, 8, 6` instead of `6, 15, 6`, and `14` in all; for the two other trees with five sites and a vertex of
degree at least three every sector is full, but the total is `55` instead of `110`. So `lieSpan_pairRot` fails for these graphs, and `lieSpan_sectorRot` fails for the star with three edges at `k = 2`. The ring of five sites is not bipartite and has no triangle; it has dimension `10` in each sector.
