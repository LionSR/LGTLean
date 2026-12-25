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

1. *The lowest eigenvalue is zero.* There is a proof on paper, for every sector; see
   `seventh_casimir.md`.
2. *The spectrum is nondegenerate.* Open. It holds numerically (floating point, from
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
