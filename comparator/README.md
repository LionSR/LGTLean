# Statements of the new results

Each directory states one result, or a few that belong together, in the format of `lake comparator`:

* `Challenge.lean` has the statement. It imports Mathlib only and defines everything else it uses, so
  that it can be read and checked without this library. Its proofs are `sorry` on purpose.
* `Solution.lean` repeats the definitions and the statements and derives them from the library.
* `comparator.json` names the theorems and permits the axioms `propext`, `Quot.sound` and
  `Classical.choice`.

`lake comparator` checks that the two files state the same theorems, with the same definitions, that
the solution uses only these axioms, and that the kernel accepts it. It does not check that the
statement in `Challenge.lean` says what is intended: that is for the reader.

## What is included

A result is included if

1. it was not found in the literature: it is not proved in the source it is taken from, nor was a
   proof found in a dated search. Settling a published conjecture, or refuting one, counts;
2. it is proved in Lean, and every hypothesis is in the statement;
3. it is of interest apart from the formalization.

First formalizations of known theorems, classical results, routine generalizations, explicit
constants and errata are not included. "New" means no more than criterion 1: the search was by
keywords and by the citations of the sources, on 2026-12-25 and for `PlanarAreaLaw` on 2027-01-02, and
it can have missed a proof.

| Directory | Statement | Source of the question | What it does not say |
|---|---|---|---|
| `PhysicalDimension` | The dimension of the physical space of the `ℤ_N` theory with staggered fermions, `N = 2^η ≥ 4`, is not a power of two for more than two sites. For `d ≥ 2` and `η > 2` the space is not the common fixed space of Clifford operators | Two conjectures of arXiv:2607.14861 | The lattice is the periodic hypercubic one of even length, the encoding the binary one |
| `TruncatedU1Chain` | The dimension for the truncated `U(1)` chain with three field values is never a power of 3 or of 2. For five values and two cells it is `25 = 5²` | arXiv:2602.22121: the first is expected there, the second refutes a conjecture | Whether the dimensions for three values contain another perfect power |
| `UniformControl` | The matrix of a uniformly controlled gate on qudits is invertible | A conjecture of arXiv:2506.10945 | The proof is elementary: the matrix is a tensor product of invertible ones |
| `QuantumLinkScars` | Charge conjugation of the sublattice scars, the triangle relation, exponentially many anomalous zero modes, for the spin-1/2 `U(1)` quantum link model | Observed or conjectured in arXiv:2311.06773 and arXiv:2202.03451 | Even side lengths; at least 4 for the triangle relation |
| `OrbifoldLimit` | The infinite-mass limit of the orbifold lattice is the Wilson theory, with an error `O(1/m²)` | Derived formally in arXiv:2506.00755 | Euclidean theory at a fixed lattice. The Hamiltonian limit is open |
| `NoncompliantProtection` | With the sequence `(-1)^{j+1}` linear protection holds for times of the order `V`, in every volume, and fails at times of the order `V/λ²` for one initial state on six sites | Left open in arXiv:2104.07040 | Link spin 1/2. The worst case over the initial states; the initial state of the source is not covered |
| `OneLinkLargeN` | The large-`N` form of the one-link integral of `SU(N)` | A conjecture of arXiv:2008.00773 | Every coefficient in powers of `h` converges. Convergence at a fixed `h ≠ 0` is open |
| `Linearization` | The linearization of lattice gauge theory on a polygon fails for links in `S⁷`. For links in `S²` it holds with all four vertex units and fails with the three imaginary ones | A conjecture of arXiv:2012.02591 | For `S²` the answer depends on the reading; both are stated |
| `CompactQEDAreaLaw` | A gap implies the area law for compact QED in 2+1 dimensions, with a constant that depends neither on the volume nor on a cutoff, since there is none | The area law from a gap is known for spins with finitely many states | **The gap is a hypothesis**, proved in this comparator file for `g⁴ ≥ 40 e` (tightened in the library to `g⁴ ≥ 21` and generalized to compact matrix groups and canonical fermions; see [`docs/new-results/README.md`](../docs/new-results/README.md)). Nothing about the continuum limit |
| `PlanarAreaLaw` | A gap implies the area law in the plane for sites with any number of states, finite or infinite: an unbounded energy of every site and bounded terms of finite range. The constant does not depend on the number of states | The area law from a gap is known for spins with finitely many states, with a constant that depends on their number; for sites with infinitely many states it is known in one dimension (arXiv:2203.16012, arXiv:2411.02157) | **The gap is a hypothesis, and it is a gap on all states.** The region is connected, every term is a sum of boundedly many products and changes the height of a site by at most one. Bosons with the usual hopping are not covered, since their terms are unbounded. `CompactQEDAreaLaw` is the main instance, with a gap among the states that obey Gauss's law only |

None of these is a statement about the mass gap of the four-dimensional continuum theory. The
quotations from the sources and further remarks are in
[`docs/conjectures/README.md`](../docs/conjectures/README.md), and a thematic index of all new
results and significant enhancements (including those added after 2026-12-25) is in
[`docs/new-results/README.md`](../docs/new-results/README.md).

## How to run it

From the root of the repository, on Linux with `bwrap`:

```bash
lake exe cache get
lake comparator --config comparator/UniformControl/comparator.json
```

and in the same way for the other directories. The library `LGTComparator` is not a default target:
`lake build` does not build it. A challenge and its solution declare the same names, so no module
imports both.

The comparator compares the elaborated statements. If it reports a mismatch although the two texts
agree, an instance was found by another path under the imports of the solution; the remedy is to
import the Mathlib module of that instance in `Challenge.lean` as well.

**Validation, 2027-01-02**, with Lean `v4.37.0-rc2` on Linux, at the commit that added `PlanarAreaLaw`
(on top of `d87d5727` of `main`): the command above completed for each of the ten directories with
`Lean default kernel accepts the solution` and `Your solution is okay!`.
These runs were made as root and with an existing build directory. The comparator asks for an
unprivileged user and a clean build when the author of a solution is not trusted, so a check by
someone else should be made that way.
