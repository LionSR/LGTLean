# Candidates: weak coupling, lattice sums and positivity

Claims considered on 2026-12-25 after the torelon splitting (arXiv:2612.00849) was settled. The
search went through the abstracts of `hep-lat` with the words "conjecture", "we conjecture",
"numerical evidence", "reflection positivity" and "twisted boundary conditions", and the TeX sources
of about ten papers. It is not complete.

| Claim | Source | Remark |
|---|---|---|
| The sum of the staggered determinants over independent center rotations of all temporal links is positive for every `SU(3)` configuration and every `N_t`: "From numerical evidence we conjecture that the positivity persists on larger lattices" | Bloch, Bruckmann, arXiv:1508.03522; proved there for `N_t = 2` | **Chosen.** False: a configuration of center elements on the `4 × 2 × 2` lattice has a negative weight. See `center_subsets.md` |
| Classical `2N`-storage Runge–Kutta schemes of order `p` are commutator-free Lie group integrators of order `p` (used for the gradient flow) | Bazavov, arXiv:2007.04225, `sec_newconj` | Settled: proved at all orders in arXiv:2612.41414 of December 2026, which also cites three earlier attempts. An independent check here: the ordered-tree weights lie in the algebra of the classical ones up to order six |
| For every `N` there is a magnetic flux without tachyonic instabilities in 2+1 dimensions | Chamizo, González-Arroyo, arXiv:1610.07972 | Tied there to Zaremba's conjecture on continued fractions, open since 1971 |
| The maximal number of exact zero modes of a lattice Dirac operator is the sum of the Betti numbers | Yumoto, Misumi, arXiv:2301.09805 | The conditions on the operator are not precise; arXiv:2601.18576 proves it for graphs with commuting translations |
| Virial coefficients of lattice dimer models are positive | Butera, Pernici, arXiv:1502.06734 | Counting problem on graphs, not a gauge theory |
| Volume independence through the variables `x` and `θ̃` for 2+1-dimensional `SU(N)` theory on a twisted torus | arXiv:1807.03481 and references there | Not a statement about a finite object |
| Positivity of improved gauge actions with negative rectangle coefficients | several, for example hep-lat/0511016 | The loss of positivity at finite spacing is known; no precise open statement found |

A second search on the same day looked at sign problems, strong coupling and dual representations.

| Claim | Source | Remark |
|---|---|---|
| Three finite sums over winding numbers for the quark number density of one-dimensional `SU(3)` QCD, derived in three ranges of `μ`, "are identical over the complete `μ`-range", for every `N_f` | Bloch, Bruckmann, Wettig, arXiv:1307.1416, App. `app:nP`; verified there for `N_f = 1, 2` | **Chosen, proved.** See `winding_sums.md` |
| "the positivity of all diagrammatic weights even for `N_f > 3`" for strongly coupled scalar QCD after the integration over the links | Bruckmann, Wellnhofer, arXiv:1710.08243 | Open. Exact evaluation of small random networks gave only positive weights: baryon loops with two baryons at every site, about 65 000 networks of 4 to 6 sites for `N_f = 5` and 4 000 of 4 sites for `N_f = 6`; baryon loops with single meson lines, about 27 000 networks of 3 to 7 sites for `N_f = 4`. The networks were not required to fit on a hypercubic lattice. No proof |
| The dual representation of strong coupling QCD with abelian color fluxes "admits a fermion bag simulation" | arXiv:1712.07546 | Not a precise statement |
| Pure Yang–Mills theory "is sign problem free after contracting the tensor network"; dual weights `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0` | arXiv:1911.08389, line 647; arXiv:1811.02817, equation `final_form` | False: proved in Lean for `W(n, n̄)`, all `SU(N)`, `d ≥ 4`; the terms with fixed `λ` are negative for `d = 3` too (paper argument). See `dual_yang_mills_weights.md` |
