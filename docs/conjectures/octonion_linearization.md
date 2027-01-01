# Linearization of lattice gauge theory with links in `S⁷` and `S²`

Source: M. Skopenkov, *Lattice gauge theory and a random-medium Ising model*, arXiv:2012.02591v1.
The labels below are those of its TeX source.

## The claim

Remark after Definition `def-lattice-gauge`:

> Also we conjecture that Proposition `prop-linearization-intro` does not remain true literally for
> SU(2) replaced by S⁷ or S²; see Remark `ex-octonion` and Proposition `th-split-S2`.

Proposition `prop-linearization-intro` for `SU(2)`: let `Ω` be a polygon triangulated by regular
triangles, with faces `F`, nonboundary edges `E` and nonboundary vertices `V`, and let `g` be an
integrable function on `SU(2)^E` invariant under the reflection in each coordinate hyperplane. Then

`∫ g(U) ∏_{ABC∈F} (1 + β Re (U(AB) U(BC) U(CA))) dU`
`  = ∫ g(U) (1 + β^|F| ∑_{H∈{1,i,j,k}^V} ∏_{AB∈E} Re² (H(A)* U(AB) H(B))) dU`,

with `U(AB) = 1` and `H(A) = 1` on the boundary.

## Result

| Links | Vertex units | Boundary | Identity |
|---|---|---|---|
| `SU(2)` | `1, i, j, k` | `1`, or `h(A) h(B)*` | true on every triangulated disc |
| `S⁷` | the eight octonion units | `1` | false on a polygon with 13 faces, for every `β ≠ 0` and `g = 1` |
| `S⁷` | the eight octonion units | `1` | true on a triangulated disc in which every face has a boundary vertex |
| `S²` | `1, i, j, k` | `1`, or `h(A) h(B)*` | true on every triangulated disc |
| `S²` | `i, j, k` | `1` | false on the hexagon with 24 faces, for every `β ≠ 0` and `g = 1` |

The conjecture is therefore true for `S⁷`. The failure is not special to one polygon: for `S⁷` and
boundary values `1` the identity holds on a polygon exactly when no triangle has three nonboundary
vertices. With the sign `s(H)` defined below in the term of `H` it holds on every triangulated disc.

For `S²` it depends on the reading. If only the set of
links is changed, and the boundary values `1` and the sum over `H ∈ {1, i, j, k}^V` are kept as
printed, the identity remains true and the conjecture is false. The value `1` is not in `S²`; with
the boundary values `h(A) h(B)*`, `h(A) ≠ h(B)`, of Proposition `th-split-S2`, which are in `S²`, the
identity with the full sum is also true. Proposition `th-split-S2` restricts the sum to the `H` with
`H(A) ≠ H(B)` on every edge. The restriction changes nothing: for `H(A) = H(B)` the factor is
`Re² (H(A)* U(AB) H(A)) = Re² U(AB) = 0`. The conjecture is true for `S²` if the vertex units are
restricted to those in `S²`, namely `i, j, k`.

The source defines the right side only for boundary values `1` and `h(A) h(B)*`. Other boundary
values are not treated.

## Proof

Changing the signs of the coordinates of the nonboundary links does not change the integral against
`g`. The average of the left integrand over all these changes keeps the constant `1` and the terms
in which every nonboundary coordinate is squared. These terms are labelled by assignments of units to
the edges whose product on each face is `± 1`, and on a disc they correspond to the maps `H`. The
term of `H` has the sign `s(H) = ∏_{ABC} (u(AB) u(BC)) u(CA)`, where `u(AB) = ± H(A)* H(B)`.

For quaternions `s(H) = 1` by associativity (Lemma `l-plus`). The argument uses only that the set of
links is a sphere symmetric under the coordinate reflections, so it covers `S²`. For octonions, after
the signs of the edges are removed, `s(H)` is a product over the faces of a sign that depends on the
units at the three vertices and is `1` if one of them is `1`. A face with a boundary vertex therefore
contributes `1`. If a face has three nonboundary vertices, the units `i`, `j`, `ℓ` of a basic
nonassociative triple there and `1` elsewhere give `s(H) = -1`; as `s(H) ≤ 1` always, the two sides
differ for `g = 1`. The polygon with 13 faces has one such face, and `s(H) = -1` for 168 of the 512
maps `H`. Each `Re²` factor has the integral `1/8`, and the left side minus the right side is
`-336 β¹³ / 8¹⁵` for `g = 1`.

## Proved in Lean

All declarations are in the namespace `LGT.Euclidean`, those marked `T.` in
`LGT.Euclidean.OrientedTriangulation`. The files are in `LGTLean/Models/Linearization/`. They contain no `sorry`.

- `TriangulatedDisc.lean`: `OrientedTriangulation`, `T.IsDisc`; `T.IsDisc.exists_cobdry` (the first
  cohomology of a disc with coefficients in an elementary abelian 2-group vanishes, from the Euler
  characteristic).
- `SignAverage.lean`, `SphereAverage.lean`: `T.IsDisc.sum_sgn_prod_one_add`,
  `T.IsDisc.sum_prod_eq_sum_vertex`, `T.IsDisc.integral_linearization`, `sphereMeasure`,
  `integral_sq_sphereMeasure`.
- `QuaternionLinearization.lean`: `T.IsDisc.su2_linearization_one` and `T.IsDisc.su2_linearization`
  (Propositions `prop-linearization-intro` and `prop-linearization` for `SU(2)`);
  `T.IsDisc.s2_linearization_one` and `T.IsDisc.s2_linearization` (the same for `S²`);
  `T.IsDisc.s2_linearization_antiferromagnetic` (Proposition `th-split-S2`).
- `Octonion.lean`: `Octonion` with `Octonion.finrank_eq`, `Octonion.normSq_mul`,
  `Octonion.re_mul_assoc`, `octonion_not_assoc`, and the signs of the units, `octUnit_mul`.
- `OctonionLinearization.lean`: `T.IsDisc.octonion_linearization_signed`, the identity for `S⁷` with
  the signs, and `T.IsDisc.octonion_defect`, the difference of the two sides without them for `g = 1`.
- `OctonionCounterexample.lean`: `T.octonion_linearization_fails` and `T.polygon13_octonion_defect`
  on the polygon with 13 faces; `T.IsDisc.octonion_linearization_of_bdryVertex`, the identity when
  every face has a boundary vertex; `T.IsDisc.octonion_linearization_ne`, its failure on every
  triangulated disc with a face that has three distinct nonboundary vertices and is the only face
  with these vertices, as is the case in a polygon triangulated by regular triangles.
- `ImaginaryUnits.lean`: `T.s2_linearization_imaginary_fails`.
- `LatticePolygon.lean`: the two polygons, `T.polygon13_isDisc`, `T.polygon24_isDisc`, and their
  positions in the regular triangular lattice, `T.polygon13_lattice`, `T.polygon24_lattice`.

`T.IsDisc` is combinatorial: each edge is a side of one or two faces, the faces are connected through
edges, the graph and the nonempty boundary are connected, and the Euler characteristic is `1`. That
every polygon triangulated by regular triangles satisfies this is standard topology and is not
formalized; it is checked for the two polygons used as counterexamples.

`T.IsDisc.su2_linearization` is the identity of Proposition `prop-linearization` before division by
the normalization constants.

## Numerical check

A separate enumeration with three octonion multiplication tables gives 344 maps with `s(H) = 1` and
168 with `s(H) = -1` for the 13-face polygon, and `s(H) = 1` for all maps for the polygons with one
nonboundary vertex, with two adjacent ones, and with three in a straight or a bent row. This agrees
with the Lean theorems, and no statement above rests on it alone.

## Not treated

- The identity for `S⁷` with boundary values `h(A) h(B)*` other than `1`.
- Boundary values that are not of the form `h(A) h(B)*`.
- The part of the propositions for `U(1)`.

## Earlier work and scope

A web search and the three papers listed by Semantic Scholar as citing the source showed no published
proof or refutation. The citing papers were judged by title only. The published version, Math. Phys.
Anal. Geom. 25:18 (2022), was not compared with the arXiv version.

The Euclidean formulation is outside the scope of `docs/plan.md`. These modules were added at the
request of the repository owner; they import only Mathlib and each other, and nothing imports them.
