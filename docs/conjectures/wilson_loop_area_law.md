# The area law of Wilson loops at strong coupling

The ground state of the untruncated Kogut–Susskind Hamiltonian without matter on `ℤ^d`, `d ≥ 2`.
Lean files: `LGTLean/Reduction/ProductVacuum/SelectionRule.lean` (no gauge theory),
`LGTLean/Gauge/Lattices/PlaneWinding.lean`, and `CenterSymmetry.lean`, `WilsonLoopCells.lean`,
`WilsonLoopAreaLaw.lean` in `LGTLean/Models/YangMills/`.

| Statement | Status |
|---|---|
| `SU(N)`, `N ≥ 2`, rectangle `R × S`, infinite volume | Lean, `LGT.YangMills.wilsonLoop_area_law_specialUnitary` |
| `U(N)`, `N ≥ 1` | Lean, `LGT.YangMills.wilsonLoop_area_law_unitary` |
| Every compact group of unitary matrices with an element `ζ 1`, `ζ ≠ 1` | Lean, `LGT.YangMills.IsInfiniteVolumeVacuum.wilsonLoop_area_law` |
| Loops of any shape | Lean, `LGT.YangMills.IsInfiniteVolumeVacuum.norm_loop_le` |
| Finite lattices whose plaquettes are plaquettes of `ℤ^d`, uniformly in the size | Lean, `LGT.YangMills.IsLinkBasis.norm_vacuumState_loopOperator_le_pow_cells` |
| The torus in finite volume; loops in other representations | not done |
| A lower bound with the area | not done |
| Weak coupling, continuum limit | open |

## Statement

For `SU(N)` let `ρ = 320 e N² (d - 1)/((N² - 1) g⁴) < 1`. Then

`|<W>| ≤ 2 N (√2 e^{1/4})^{2 (R + S)} ρ^{R S}`

for the Wilson loop `W` in the defining representation of a rectangle `R × S` in a coordinate plane.
For another loop the exponent is the number of cells of a coordinate plane around which the
projection of the loop winds a number of times not divisible by `N`; for `SU(2)`, an odd number.

## Proof

Fix a cell of the plane `(μ, ν)`, and let `W_c` translate by the central element `ζ 1` all links that
project to the ray of links in the direction `ν` to the right of the cell. It commutes with the
electric energy and fixes the state without flux. A line changes by `ζ` to the power of plus or minus
its winding number around the cell, and a plaquette only if it projects onto the cell.

If the couplings of the plaquettes over the cell are zero, `W_c` commutes with the Hamiltonian, and
the expectation value of a loop with `ζ^w ≠ 1` vanishes. This holds for complex values of the other
couplings. Now multiply the couplings over each cell by a complex variable. The expectation value is
analytic and bounded uniformly in the volume for variables of absolute value less than `1/ρ`, and it
vanishes if one of them does. The Schwarz lemma gives a factor `ρ` for every cell.

Matter in the defining representation is excluded, as its hopping terms do not commute with `W_c`.

## Relation to the literature

For the Euclidean theory the area law at strong coupling is classical: arXiv:2509.04688v2, line 72,
attributes it to Osterwalder and Seiler (1978) and proves it for a larger range of couplings
(`thm:main`, lines 130–136). We have found no statement for the ground state of the Hamiltonian,
after a short search. The symmetry of the centre is the usual mechanism, and no new one is claimed.

**A gap alone does not give this area law.** arXiv:2006.16229v5 derives the area law of the Euclidean
theory from exponential decay of correlations under arbitrary boundary conditions (`main2`, lines
517–519), and remarks after it that theories with a finite gauge group are believed to be gapped at
large `β` and not to confine. In the Hamiltonian formulation, `LGT.Z2.gap_and_wilsonLoops` proves for
`ℤ₂` in `2 + 1` dimensions that both laws occur with a gap (`z2_perimeter_law.md`). The theorems of this library that derive an area law from a gap are
about the entropy of entanglement, not about Wilson loops.
