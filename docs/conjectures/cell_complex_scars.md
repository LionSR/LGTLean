# Sublattice scars on cell complexes

The scars of [`scar_triangle.md`](scar_triangle.md) for other lattices and surfaces. Lean files:
`LGTLean/Net/CellLadder.lean`, `SparseGraph.lean`, `OrthogonalPair.lean` (no gauge theory) and
`LGTLean/Models/QuantumLink/CellComplex.lean`.

| Statement | Status |
|---|---|
| Reduction of the link model on a two-coloured complex to spins on the active plaquettes | Lean, `ColoredComplex.scarEquiv` |
| Ladder: `dim(O_kin = m + 2) ≤ dim(O_kin = m)` for `m ≥ 0`, symmetric in the sign | Lean, any complex |
| Scars from two orthogonal subspaces | Lean, `cellScars_ne_bot_of_orthogonal` |
| Scars with `O_kin = -2g, …, 2g` for a graph on a surface with `\|V\| = \|F\|` and a common spanning tree | Lean, `ColoredComplex.scars_ne_bot` |
| `\|O_kin\| ≤ \|E\| - 2(\|V\| - 1)` for sparse graphs | Lean, `SpinGraph.cellScars_eq_bot` |
| `\|V\| ≠ \|F\|`; entanglement; the torus is sparse | paper, below |
| Uniqueness; dimer models | open |

## The model

Every link is a side of one active and one inactive plaquette, with opposite orientations. This is
the case for a closed oriented surface whose faces are two-coloured. The plaquettes can have any
number of sides. A sublattice scar with `O_kin = z` is a function `ψ` of the orientations of the
active plaquettes with `Σ_a σˣ_a ψ = -zψ` that vanishes if the active plaquettes around some
inactive one, its *cell*, have equal orientations.

In Lean the kinetic operator on such a complex is defined by its action on the electric basis. It is
compared with Wilson lines on the square torus only.

## The ladder

`L = (Z + E - F)/2` maps scars to scars and lowers the eigenvalue of `X = Σ σˣ` by two. It is
injective for positive eigenvalues. So any scar with an even nonzero eigenvalue implies zero modes,
on every complex. On the torus the image of the scars with `O_kin = ±2` in the zero modes is the
part that the triangle relation describes; that the relation has only these three corners is the
bound on the spin.

## The determinant

Let `U, W ⊆ ℂ^A` be orthogonal, of dimension `n`, and let every cell contain the support of a
nonzero vector of `U` or `W`. Then `Φ(σ) = det(Σ_a s_a(σ) u_i(a) w_j(a))` is a scar with
`X = |A| - 2n`. It is not zero if `n` points determine the vectors of `U` and those of `W`.

Let the active plaquettes be the edges, and the inactive ones the vertices and faces, of a connected
graph on a closed orientable surface of genus `g` whose faces are discs. With `|V| = |F|`, `U` the
coboundaries and `W` the boundaries, `n = |V| - 1` and `|E| - 2n = 2g` by Euler's formula: **the total
spin of the multiplet is the genus**. The points are the edges of a common spanning tree of the graph
and its dual. The Lean theorem assumes only that the two incidence matrices are orthogonal; that
`|E| - 2(|V| - 1)` is twice the genus, and that a given surface has such a pair, is not formalized.
The state of the square torus, `tripletState`, is of this kind, but it is constructed directly and not
as an instance.

**`|V| > |F|`, on paper.** Take `W` spanned by the boundaries and `|V| - |F| ≤ 2g` further cycles.
The abstract theorem applies if the required points exist, with total spin `g - (|V| - |F|)/2`.

**Numerics.** For about 1000 random maps without loops, `|V| = |F| ≤ 6`, genus `0` to `3`: whenever
there is a common spanning tree, there is a multiplet with spin at least `g`. Without a common
spanning tree there is usually no scar. The spin is larger than `g` for some maps with multiple edges.

## The bound on the spin

If every set `W` of vertices with `2 ≤ |W| ≤ |V| - 2` contains fewer than `2(|W| - 1)` edges, a scar
has at least `|V| - 1` plaquettes of each orientation, and `|O_kin| ≤ |E| - 2(|V| - 1)`. The proof is
in the docstring of `SparseGraph.lean`. With the construction above this gives all values of `O_kin`
(`ColoredComplex.scars_ne_bot_iff`).

* *Scope.* For `|V| ≥ 4` the condition forces `|E| ≤ 2|V|`: apply it to the complements of pairs of
  vertices and add. So for `|V| = |F|` it covers genus `0` and `1` only, and a bound for `g ≥ 2` is
  open.
* *The square torus with `a, b ≥ 3` is sparse, on paper.* Call a row or column mixed if `W` contains
  some but not all of its points. Then `W` contains `2|W|` edges minus at least one for every mixed
  row and column. It remains to find three of them. Without a mixed row, `W` is a union of rows and
  all `a ≥ 3` columns are mixed; the same holds for the columns. If exactly one row and one column
  are mixed, the other rows are all empty or all full, since otherwise all columns are mixed, and
  then `|W| = 1` or `|V| - |W| = 1`. This is a second proof of the bound for `Lx, Ly ≥ 6`, without
  the certificate for the `3 × 3` torus.

## Entanglement, on paper

For a partition of the spins in two parts, the Schmidt rank of `Φ` is at most `2^k`, where `k` is the
number of vertices and faces, among those not left out, with edges in both parts. Indeed
`Φ = det(M₁(σ₁) + M₂(σ₂))`; by the multilinearity in the rows and the Laplace expansion it is a sum of
products of minors of `M₁` and `M₂`, and the rows and columns that touch only one part must be in the
minor of that part. So the entanglement entropy obeys an area law. The bound was compared with the
exact rank for 18 partitions on the `4 × 4`, `6 × 4` and `6 × 6` tori.

## Uniqueness of the triplet

Open. On a sparse graph the part of a scar with `|V| - 1` spins up is a function `p` on spanning trees
(`SpinGraph.eq_zero_of_isClosed`), and if the graph and its dual are both sparse, on common spanning
trees `D`. The equations that remain are `Σ_e p(D' ∪ e) = 0` for the sets `D'` with `|V| - 2` elements.

* *Numerics*, modulo a prime: these equations on common spanning trees have exactly one solution for 14 tori `ℤ²/Λ` without double edges and with
  `|V| = 5, 7, …, 11` vertices, among them the `6 × 6` torus. An upper bound for the
  dimension modulo a prime is one over `ℂ`. With double edges the support on
  common trees is not proved, and the `4 × 4` torus has three solutions.
* *A structure that would help*, also numerical: for a connected graph `G` with cycle space `Z`, the
  functions on its spanning trees with these equations are exactly the products
  `p(D) = det(∂|_D) ω(D)`, `ω ∈ Λ^{|V|-1} Z`. No exception in about 16000 random multigraphs with at
  most 6 vertices and 11 edges.
* *With this structure for the torus graph, the triplet is unique; on paper.* Let `G` be the `a × b` torus graph,
  `a, b ≥ 3`, `n = |V| - 1`, so `dim Z = n + 2`. By duality `ω ∈ Λ^n Z` is a 2-form `β` on `Z`, and `p(D) = ± β(z₁, z₂)`, where
  `z₁, z₂` is an integral basis of the cycles in the complement of the tree `D`. If the complement contains a boundary, `D` is not a tree of
  the dual graph and `p(D) = 0`. So `β(w, z) = 0` whenever `w` is a boundary, `z` an independent cycle, and the complement of
  `supp w ∪ supp z` is connected. For faces `f, g` without a common vertex, or with a common edge, this gives `β(∂f, ∂g) = 0`. If `f` and
  `g` meet in a vertex only, let `g'` be adjacent to both; then `β(∂f, ∂g + ∂g') = 0`. The same holds for `∂f` and a row or a column
  that does not touch `f`. Hence `β(∂f, ·) = 0`, and `β` is a 2-form on the homology, a space of dimension one.
  The connectivity was checked by computer for `3 ≤ a ≤ b ≤ 7`.
* *What is missing* is the structure for the torus graph: the equations at the vertices alone have a solution space of dimension
  `C(n+2, 2)`. By computer, modulo a prime, it is `45 = C(10, 2)` for the `3 × 3` torus. The general statement is false for
  matroids: the uniform matroid `U_{2,4}` has two solutions and `Λ²Z` has dimension one.
* *An induction that would prove it.* Let the graph be 4-regular, as the torus graph is, and let `v` be a vertex with the edges `a, b, c, d` in cyclic order. For a scar `p` with `|V| - 1` spins up, as a polynomial,
  put `X_a = X_b = α` and `X_c = X_d = β`. The result vanishes for `α = β`, so it is `(α - β) q`. Then `q` is a scar with one spin up less on the map in which `v` is smoothed: `a, b` become one edge, `c, d` another, and the
  two faces between `b, c` and between `d, a` become one. (At these two faces the condition for the merged face follows by comparing the coefficients of `X_a, …, X_d`; this uses that `p` has degree one in each.) There are two smoothings of `v`.
  1. If no `p ≠ 0` is killed by both smoothings of `v`, and the maps `G'` below have only the determinant state as solution, the solution on `G` is unique as well: a `p` killed by the first smoothing of `v` is mapped by each smoothing of another vertex `w` to a
     multiple of the determinant state; if the first smoothing of `v` does not kill that state, the multiple is zero, so both smoothings of `w` kill `p`, and `p = 0`. Here `G'` is the first smoothing of `v` and the two smoothings of `w`.
  2. *Numerics* (`numerics/triplet_smoothing.py`, modulo a prime, random maps with 3 to 6 vertices without loops or edges with the same face on both sides): no nonzero solution is killed by both smoothings, except on some maps on which the space of solutions has dimension six.
     A single smoothing does kill solutions in some cases.
  3. *Missing:* a proof of the statement on both smoothings, and a class of maps that contains the tori with `Lx, Ly ≥ 6`, on which the solution is unique, and in which such `v, w` exist until finitely many maps are left. In the maps found, uniqueness fails only if some set `W` of vertices with
     `2 ≤ |W| ≤ |V| - 2` has a cut of four edges, or if `|V| = 3`. Smoothing at a triangle creates such cuts, so the vertices have to be chosen with care.
* The equations with two terms alone do not connect all common spanning trees, so the uniqueness does
  not follow from local exchanges of two edges.

## Dimer models

Not covered. If active plaquettes cover the sites of a dimer model once, an inactive plaquette is
typically flippable for one of the two constant orientations only. The vanishing condition is then
one-sided; `ManyBody.cellSum_eq_zero` still applies to it, but the reduction has not been written down
for such a model, and no zero modes are claimed.

## Literature

Searched on 2026-12-25 for the triangle relation on general lattices, and for quantum link scars or
Klein models with determinants, spanning trees or the genus: no result of this kind was found. The
search was short and does not exclude that parts are known, in particular in the literature on
harmonic functions on the bases of a matroid.
