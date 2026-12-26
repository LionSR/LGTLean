# Candidates: link models, dimer models and Hamiltonian lattice gauge theories

A search of 25 December 2026 for precise statements that the authors call a
conjecture or support by computation only. The TeX sources of 262 papers on
quantum link models, quantum dimer models and Hamiltonian lattice gauge theories
were searched for such wording, and the hits were read. Entanglement,
fragmentation, scars and zero-mode counts were left to another search.

## Chosen

**arXiv:2407.19181, Section on seventh Casimir candidates.** At a trivalent vertex
of `SU(3)` lattice gauge theory the operator `C_T = (T_A T_B)† T_A T_B` acts on
the gauge-invariant states with fixed irreps `(p₁,q₁,p₂,q₂,p₃,q₃)`. The authors
state that its spectrum in each sector is nondegenerate and that its lowest
eigenvalue is zero, on the evidence of low-dimensional sectors, "but we do not
have a proof". The sequel arXiv:2512.11796 (v2) returns to `C_T` only as an example
of a computation; no later proof was found.

There are two claims.

1. *The lowest eigenvalue is zero.* Proved in Lean, for every sector; see
   `seventh_casimir.md`.
2. *The spectrum is nondegenerate.* Proved in dimension at most two (Lean) and in dimensions three and four (computer algebra); open in general. It holds numerically (floating point, from
   exact rational matrices) in all 1102 sectors of dimension at least two with
   `1 ≤ p_I, q_I ≤ 6`, up to exchange of the legs and conjugation.

## Considered and not chosen

| Source | Statement | Reason |
|---|---|---|
| 2106.14897 | the eigenstates at `E = ± n₀` are the bubble eigenstates for every `L` | taken by another session |
| 2612.00849, 2611.11670, 2506.00755, 2104.07040 | — | taken or settled in other sessions |
| 2202.03451 | exponentially many anomalous zero modes at `Ly = 4` | zero-mode count, left to the other search |
| 2311.06773 | triangle relation of the sublattice scars | settled on this branch, see `scar_triangle.md` |
| 2612.02204 | ergodicity and gap of the triangular dimer model | proved in the source; its open problems are gap exponents and superselection theory, not finite statements |
| 2607.15813 | linear independence of the valence-bond states of its lattice | plausible second target; the lattice is specific to the paper and the statement needs a finite certificate for each cluster |
| 2601.15377 | second equality for the maximal probability of a dimer covering on the cylinder; loop sizes in double-dimer coverings | the first is an asymptotic statement, the second is qualitative |
| 2502.19152 | maximal amplitude of the XXZ ground state at `Δ = 1/2` through alternating sign matrices | Razumov–Stroganov type; not a gauge theory |
| 2405.17539 | ice-rule configurations are the global minima of a classical energy | a minimisation over real parameters, no closed form |
| 2110.04290 | capacity of entanglement for `M` boundary points | entanglement, continuum |
| 1806.04049 | Rényi transition for a general block | entanglement, asymptotic |
| 2407.19181, Section on the basis | linear independence and completeness of the naive loop-string-hadron kets, called an empirical observation there | the sequel argues for it; it is treated together with the chosen target |
| 2212.11740, 2205.08541, 2112.00756, 2207.03301, 2611.26415, hep-lat/9809084 | conjectured phase diagrams or universality classes | not finite statements |

## Second search (later on 25 December 2026)

A second search with wider wording ("we believe", "empirical", "approaches", "do not prove") read the sources of
195 further papers on Hamiltonian lattice gauge theories, loop and dual formulations, scars and fragmentation. The
best two are the following; the results are in [`dimer_cylinder_cut.md`](dimer_cylinder_cut.md). Neither arXiv number occurs on the branches of LGTLean or QICLean apart from this list.

**1. arXiv:2601.15377v4 (`supplement.tex`, lines 753–757), after arXiv:1108.1699v2.** "On the cylinder we generally have
`S_∞(L) = -log p_max = -log [Z_cyl(L_x/2,L_y)² / Z_cyl(L_x,L_y)]`", with the footnote "Formally, we do not prove the
second equality, though it holds intuitively and numerically". The statement: among all boundary configurations at a cut
of a cylinder the one without dimers across the cut is the most probable. Equivalently, for a half cylinder `G` of
circumference `L`, removing a set `S` of vertices of the last row does not increase the partition function:
`v^{|S|/2} Z(G ∖ S) ≤ Z(G)`, where `v` is the weight of a dimer across the cut.

* Numerics (exact, `L ≤ 7`, up to six rows): true for the square and triangular lattices with unit weights
  whenever `Z(G) ≠ 0`. It is **false for some weights**: square lattice, `v = 1`, weight `1/3` along the rows, `L = 6`: with
  one, three and five rows the largest `Z(G ∖ S)` is `13.5`, `2.21` and `1.04` times `Z(G)`, at `S` = the whole
  row. So a hypothesis on the weights or on the number of rows is needed.
* Idea for the square lattice, `L` even. Cut the cylinder by two opposite vertical lines through bond centres. The
  partition function is `Σ_A f(A) f(θA)` over the dimers across the lines, so Cauchy–Schwarz holds, and the
  chessboard estimate gives `Z(G ∖ S) ≤ Z(G)^{1-|S|/L} Z(G ∖ row)^{|S|/L}`. The last factor is at most `Z(G)`,
  because the row has a perfect matching. The triangular lattice, the case of the source, is not
  reflection positive in this way and needs another argument.

**2. arXiv:2505.18143v1 (line 735).** "We additionally observe that the fraction of fragments that remain completely frozen
appears to rapidly approach `1/3`"; the caption says "a finite value close to `1/3`".

* From the counting formula of the source: a fragment is a word in blocks of lengths 3 and 4, and it is frozen when the
  blocks fill the chain, so the limit is `1 - ρ⁻²` with `ρ⁴ = ρ + 1`, `ρ = 1.2207…`. This is `0.32896`, close to `1/3` but not
  equal to it. The same `ρ` is the growth rate `1.22` of the number of fragments, which the source reads off a plot.
* Idea: the number of words satisfies `f(n+4) = f(n+1) + f(n)`, and the number of fragments is the sum of `f` over every
  second length. This is short.

## Third search (25 December 2026)

**arXiv:1101.1621v4**, local independence of polygonal cells: chosen and proved, see
[`valence_bond_independence.md`](valence_bond_independence.md). The next candidate is **arXiv:2607.15813**, described in the same file.

## Fourth search (26 December 2026)

Quantum dimer and loop models, height representations and valence bond states. arXiv queries gave 267 further papers; the sources of 63
of them were searched for conjectures and for statements without proof, and the hits were read.

1. **arXiv:2305.07012v3**, local moves of the dimer-loop model (lines 668–670): chosen, true for all fluxes that are not extreme, false for some extreme ones; see
   [`dimer_loop_moves.md`](dimer_loop_moves.md).
2. arXiv:2404.18447v2, random quantum satisfiability with dimer coverings (`Conclusion.tex`, line 9): "Numerical observations seem to indicate that more is true, namely if the
   degree of variable nodes is less than `k`, the dimension of the zero-energy eigenspace is the same whether we sample only within product-form projectors or general
   projectors. Establishing this fact rigorously […] is an open problem." Precise and finite, but not a gauge theory.
3. arXiv:2206.06472v5 lists open problems on trimer covers of the triangular grid; they are enumeration problems.

In the other papers the word refers to phase diagrams, universality classes or conjectures of others.

## Fifth search (26 December 2026)

Quantum link models and `ℤ₂` and `U(1)` gauge theories in Rydberg arrays, cold atoms and superconducting qubits. 17 arXiv queries gave
301 further papers from 2019 on; the sources of 86 of them were searched for conjectures and statements without proof, and the hits were read.
Neither of the first two arXiv numbers occurs elsewhere in this repository.

**1. arXiv:2606.05719v1 (`main.tex`, line 564).** The periodic `ℤ₂` gauge theory with staggered matter on `N` sites (`N` even), restricted to
the subspace generated from the initial state of line 315 (Gauss law `g_n = (-1)^n`). The Lie algebra generated by the hopping term
and the mass term there ("family `E`") "is isomorphic to `(su(2))^{⊕ν}`, where `ν` increases by a unit for every four increment of `N_s`.
The dimension […] is therefore a multiple of three and scales linearly with `N_s`". This is read off computations for `N = 4, …, 12`; the source gives no argument.

* Status: no proof found in later papers. For the periodic transverse-field Ising chain the analogous statement, `n - 1` copies
  of `su(2)` and a centre of dimension two, is proved in arXiv:2405.00898v1 (abstract). The method for family `E` is of the same kind, so only the statement could be new.
* Computed here (`numerics/z2_ansatz_lie_algebra.py`, floating point), for `N = 4, 6, 8, 10, 12, 14`: subspace of dimension `3, 6, 9, 18, 27, 54` and Lie algebra of
  dimension `3, 6, 6, 9, 9, 12`. The values `27` and `9` at `N = 12` are those of the source. So `ν = ⌈N/4⌉`.
* Chosen. Proved in Lean for all even `N ≥ 4`, with `ν = ⌈N/4⌉`; exact computation for `N ≤ 16`: [`z2_ansatz_lie_algebra.md`](z2_ansatz_lie_algebra.md).

The families `A`, `B` and `C` of the source (line 548) are treated in the same record; the family `D` (line 562) is not.

**2. arXiv:2601.06010v1 (`main.tex`, lines 1520–1523).** Slow mixing of the three-dimensional `ℤ₂` gauge theory in the entire deconfined phase: "Proving
this is an open problem we leave for future studies." The source proves it in part of the phase by a convergent expansion. Analytic, and hard.

In the other papers the hits are phase diagrams, statements about dynamics, or remarks that are not finite statements.

## Sixth search (26 December 2026)

Dynamical Lie algebras, controllability, overparametrization and barren plateaus for variational circuits of lattice gauge theories. 20 arXiv queries gave 409
papers from 2019 on; the sources of 46 of them, chosen by title, were searched for conjectures and for statements read off numerical data. Families `A`, `B`, `C`, `E` of arXiv:2606.05719 are treated in
[`z2_ansatz_lie_algebra.md`](z2_ansatz_lie_algebra.md).

**1. arXiv:2507.19203v4 (`article.tex`, lines 395–415): settled for the open chain, for every `N`, in Lean; see [`z2_pauli_circuits.md`](z2_pauli_circuits.md).** Two circuits for the `ℤ₂` gauge theory with staggered matter: "GI", whose generators are Pauli strings of the terms of the Hamiltonian, and "ZZ". For the
one-dimensional theory "both GI and ZZ ansatz show exponential scaling" of the dimension of the Lie algebra (line 397), from fits to at most 11 qubits: `0.349 · 2^{1.50 n}` for GI and `0.547 · 2^{1.98 n}` for ZZ
(lines 409–410), compared with a polynomial fit. No formula and no proof is given. With `N` sites and `N - 1` links, `n = 2N - 1`, and the generators read off Figure "ansatz-circuits" (GI: `Z` on the sites, `X` on the links, `XZY` and `YZX`
on every bond; ZZ: `X, Y, Z` on the sites, `X` on the links, `ZZZ` on every bond):

* Computed here (exact, `numerics/z2_pauli_circuits.py`): GI has dimension `60, 504, 4080, 32736` for `N = 3, …, 6`, that is `2^{N-1} (4^{N-1} - 1)`, the dimension of `2^{N-1}` copies of `su(2^{N-1})`; for `N = 2` it is `12`. ZZ has dimension
  `36, 528, 8256` for `N = 2, 3, 4`, that is `2^{n-1} (2^n + 1)`, the dimension of `sp(2^{n-1})`. In terms of `n` the GI value is `2^{-3/2} 2^{1.5 n} - 2^{(n-1)/2}`, and `2^{-3/2} = 0.354`.
* The points in the plot of the source have these values as far as it can be read.
* Proved in Lean for all `N`: the explicit sets of Pauli strings, the Lie algebras as `sp(2^{n-1})` and as a sum of `su(2^{N-1})` over Gauss sectors, and these dimensions.
* Not new in principle: the Lie algebras generated by Pauli strings are classified by the graph of their anticommutation relations (arXiv:2408.00081v1, arXiv:2603.08373v1). The result is a consequence of that classification, evaluated for these circuits.

**2. arXiv:2610.07173v1 (`main.tex`, line 174): settled for every `N` and `k`, in Lean; see [`number_conserving_rotations.md`](number_conserving_rotations.md).** For the number-conserving rotations `XY - YX` on the bonds of a ring: "For all finite systems and sectors examined, adding a single NNN connection enlarges the DLA to the full special
orthogonal Lie algebra `so(D_{N,k})` within the fixed-excitation sector". Confirmed here in floating point for `(N, k) = (4,1), (4,2), (5,2), (6,2), (6,3)`; the open chain with one such bond already suffices. Idea, not checked in detail: comparing the
rotation on the bond `(1,3)` with the commutator of those on `(1,2)` and `(2,3)` gives the rotation multiplied by the occupation of site 2, and commutators then give the rotation conditioned on all other sites. It is a spin chain, not a gauge theory.

**3. arXiv:2505.18396v4 (`main.tex`, lines 508, 2767, 2779).** Conjectured decompositions for the `XX + YY` terms on all pairs of `n` sites. With the additional terms `Z_j` the statement appears to be contained in arXiv:2309.11051v3, which describes the group
generated by these gates (seen in a search summary only). Without them (line 2767) no proof was found, in a short search. Not a gauge theory.
