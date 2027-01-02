# The trivalent `SU(3)` vertex and scars of quantum link models

This page covers two finite-dimensional problems: the operators that label the states of a trivalent
`SU(3)` vertex, and exact scar eigenstates of `U(1)` quantum link models. A *sector* of the vertex
is the space with the six numbers of quanta (the irreducible representations of the three legs)
fixed.

## The trivalent `SU(3)` vertex

Each of the three legs carries irreducible Schwinger bosons. The *naive kets* of a sector are
products of loop-string-hadron creation operators applied to the vacuum; they form a chain. `T_A`
and `T_B` are the two determinant annihilation operators, and the seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B`.

### The naive kets are linearly independent

The naive kets of a sector are linearly independent.

Lean: `LGT.SU3Vertex.linearIndependent_chainKet` (`Models/SU3Vertex/CubicSpectrum.lean`)

Source: arXiv:2407.19181

### A cubic operator with a nondegenerate spectrum in every sector

Let `E₁`, `E₂` be the electric fields of two legs and
`X = tr E₁E₁E₂ + tr E₂E₁E₁ − tr E₁E₂E₂ − tr E₂E₂E₁`. This operator is Hermitian.

- `X` maps a naive ket to a combination of itself and its two neighbours in the chain, with explicit
  coefficients. A nonzero combination of naive kets whose coefficients satisfy the resulting
  three-term recurrence is an eigenvector.
- In every sector each eigenspace of `X` has dimension at most one.
- Every sector has an orthonormal basis of eigenvectors of `X` with distinct real eigenvalues.

Lean: `LGT.SU3Vertex.cubicOperator_ket` (`Models/SU3Vertex/CubicAction.lean`),
`LGT.SU3Vertex.cubicOperator_sum_chainKet`,
`LGT.SU3Vertex.finrank_sector_inf_cubic_eigenspace_le_one`, `LGT.SU3Vertex.exists_orthonormal_cubic`
(`Models/SU3Vertex/CubicSpectrum.lean`)

Source: arXiv:2407.19181, lines 687–691, asks for such an operator with eigenstates that can be
constructed systematically, and calls the last point open. The operator and the distinct eigenvalues
on the multiplicity space of a tensor product are classical (arXiv:2110.03521, lines 292–350); the
statement for the naive kets is what is proved here. Note:
[`seventh_casimir.md`](../conjectures/seventh_casimir.md)

### The spectrum of the seventh Casimir operator

In every nonzero sector the lowest eigenvalue of `C_T` is zero, and its eigenspace has dimension
one. In every sector every eigenspace of `C_T` has dimension at most one, so the sector has an
orthonormal basis of eigenvectors with distinct real eigenvalues.

Lean: `LGT.SU3Vertex.isLeast_eigenvalue`, `LGT.SU3Vertex.finrank_sector_inf_ker`
(`Models/SU3Vertex/SeventhCasimir.lean`),
`LGT.SU3Vertex.finrank_sector_inf_seventh_eigenspace_le_one`,
`LGT.SU3Vertex.exists_orthonormal_seventhCasimir` (`Models/SU3Vertex/SeventhSpectrum.lean`)

Source: proves both conjectured properties of arXiv:2407.19181v2, Eq. (67), line 885.
[Proof](../conjectures/seventh_casimir_proof.md)

### Total positivity of the creation matrix

For every nonzero sector and the sector with all six labels raised by one, there are orthonormal
bases of eigenvectors of `X`, in strictly decreasing order of eigenvalue, in which the matrix of the
product of the two determinant creation operators is real with all minors positive.

Lean: `LGT.SU3Vertex.exists_strictlyTotallyPos_creation` (`Models/SU3Vertex/CubicOrthonormal.lean`)

Note: [a stronger statement that implies the
claim](../conjectures/seventh_casimir.md#a-stronger-statement-that-implies-the-claim)

### Computing eigenvalues and eigenstates of `C_T`

Let `d ≥ 2` be the dimension of a nonzero sector.

- The characteristic polynomial of a positive integer multiple of `C_T` on the sector, evaluated at
  a point, equals a determinant computed by a band recurrence over the integers. The recurrence uses
  at most `32(d − 1)` products with earlier table entries and a history of at most 32 scalars.
- At each root, a band recurrence and a boundary system of order at most four give a nonzero vector
  that spans the eigenspace.
- A second band computation gives a dual row whose product with any coefficient vector is the
  coefficient of the orthogonal projection onto this eigenvector.

The count excludes finding the roots, the computation of the input bands, the final determinant and
the growth of the integers.

Lean: `LGT.SU3Vertex.LoopChart.LoopChain.eval_seventh`,
`LGT.SU3Vertex.LoopChart.LoopChain.linear_cost` (`Models/SU3Vertex/IntegerRecurrence.lean`),
`LGT.SU3Vertex.LoopChart.LoopChain.spectralState_spec` (`Models/SU3Vertex/SpectralState.lean`),
`LGT.SU3Vertex.LoopChart.LoopChain.dualState_spec` (`Models/SU3Vertex/SpectralDual.lean`)

Source: arXiv:2407.19181v2, Eq. (67). Note:
[algorithms](../conjectures/seventh_casimir_algorithms.md)

### The ground state of `C_T` on few naive kets

Let `d ≥ 2` be the dimension of the sector and `b ≥ 1`.

- An integer algorithm returns a nonzero vector in the sector with squared fidelity at least
  `1 − 2⁻ᵇ` with the ground state. The sizes of the local systems that it evaluates, counted with
  repetition in the search, add up to `O(√(db) + b)`. Its support has at most
  `min(d, 2r + 3)` naive kets, with `r = O(√(db))` explicit.
- For `b ≥ 3`, suppose that `s` naive kets, chosen for each sector, suffice for squared fidelity
  `1 − 2⁻ᵇ` in all sectors of dimension `d`, with arbitrary complex coefficients. Then the support
  bound of the algorithm is at most `19 s`. So the worst-case number of kets is `Θ(min(d, √(db)))`.
- Two integer recurrences give the exact ground state with alternating signs.

The lower bound concerns the support in the naive kets, over all sectors of a given dimension.

Lean: `LGT.SU3Vertex.LoopChart.LoopChain.compress_spec`,
`LGT.SU3Vertex.LoopChart.LoopChain.fullArray_state` (`Models/SU3Vertex/CompressedState.lean`),
`LGT.SU3Vertex.LoopChart.LoopChain.Suffices.lower` (`Models/SU3Vertex/Minimax.lean`),
`LGT.SU3Vertex.LoopChart.LoopChain.Suffices.binarySupport_le`
(`Models/SU3Vertex/SupportComparison.lean`)

Note: [algorithms and measurements](../conjectures/seventh_casimir_algorithms.md)

### A criterion for simple eigenvalues of a product of pentadiagonal matrices

Explicit inequalities on the rows of two real pentadiagonal matrices imply that every positive
eigenvalue of their product has geometric multiplicity one. If the normalized action of `C_T` on
signed sums of neighbouring kets is such a product, every eigenspace of `C_T` in the sector has
dimension at most one. That hypothesis is an assumption of the theorem; the simplicity theorem above
does not use it.

Lean: `ManyBody.Pentadiagonal.ProductBounds.finrank_eigenspace_le_one`
(`Net/Pentadiagonal/Product.lean`), `LGT.SU3Vertex.finrank_sector_inf_eigenspace_of_pairAction`
(`Models/SU3Vertex/Pentadiagonal.lean`)

Note: [the reduction](../conjectures/seventh_casimir.md#a-sufficient-condition-for-the-second-claim)

## Scars of quantum link models

In the spin-`1/2` `U(1)` quantum link model, `O_kin = −Σ_□ (U_□ + U_□†)` and
`O_pot = Σ_□ (U_□ + U_□†)²`. The plaquettes are coloured with two colours. A *sublattice scar* is an
eigenvector of `O_kin` on which the term `O_pot,□` has the value one on every plaquette of one
colour (the active ones) and zero on every other plaquette. On the `Lx × Ly` torus `Lx` and `Ly` are
even.

### Charge conjugation of the scars with `O_kin = 0`

On every torus with even dimensions, the charge conjugation acts on the sublattice scars with
`O_kin = 0` as `(−1)^(Lx Ly/4)`.

Lean: `LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars`
(`Models/QuantumLink/SublatticeScars.lean`)

Source: conjectured in arXiv:2311.06773. Note: [`scar_triangle.md`](../conjectures/scar_triangle.md)

### The triangle relation

Let `Lx, Ly ≥ 4` be even and `ε = ±1`. An explicit linear map is an isomorphism from the sublattice
scars with `O_kin = 2ε` onto the sublattice scars with `O_kin = 0` and unequal numbers `Lx Ly/4 ± 1`
and `Lx Ly/4 ∓ 1` of clockwise and counterclockwise active plaquettes. These spaces are not zero.

Lean: `LGT.QuantumLink.sublatticeTriangleEquiv` (`Models/QuantumLink/SublatticeTriangle.lean`),
`LGT.QuantumLink.unequalScars_ne_bot` (`Models/QuantumLink/Triplet.lean`)

Source: conjectured in arXiv:2311.06773. Not proved: uniqueness of these scars beyond the lattices
checked by computer. Note: [`scar_triangle.md`](../conjectures/scar_triangle.md)

### Exponentially many anomalous zero modes

Let `Lx` and `Ly` be even with `Ly ≥ 4`. The states without charges and with zero winding numbers
that satisfy `O_kin = 0` and `O_pot = Lx Ly/2` form a space of dimension at least `2^(Lx/2)`.

Lean: `LGT.QuantumLink.two_pow_le_finrank_anomalousZeroModes`
(`Models/QuantumLink/ShortSinglets.lean`)

Source: conjectured in arXiv:2202.03451. Note: [`scar_triangle.md`](../conjectures/scar_triangle.md)

### Scars on two-coloured cell complexes

Let every link be a side of one active and one inactive plaquette.

- For every integer `m ≥ 0`, the dimension of the space of scars with `O_kin = m + 2` is at most
  that with `O_kin = m`.
- Let the active plaquettes be the edges, and the inactive ones the vertices and faces, of a graph
  with a dual. Let `|V| = |F| ≥ 2`, and let `|V| − 1` edges form a spanning tree of both the graph
  and its dual. Then there are nonzero scars with `O_kin = −m, −m + 2, …, m`, where
  `m = |E| − 2(|V| − 1)`.

Lean: `LGT.QuantumLink.ColoredComplex.finrank_scars_add_two_le`,
`LGT.QuantumLink.ColoredComplex.scars_ne_bot` (`Models/QuantumLink/CellComplex.lean`)

Not proved in Lean: that `m` is twice the genus of the surface, and that a given surface has such a
pair of trees. Note: [`cell_complex_scars.md`](../conjectures/cell_complex_scars.md)
