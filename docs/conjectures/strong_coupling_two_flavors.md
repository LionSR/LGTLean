# The sign of the weights in two-flavor strong coupling lattice QCD

**Status: refuted for the model of the site states that is derived here on paper from the lattice action.** Proved in Lean for that model, for `SU(3)`
and two flavors in the chiral limit: configurations of pion exchanges with negative weight exist at nonzero baryon
number, in every basis of the hadron states, and also after the sum over the baryon numbers of all sites.

## The claim

P. Pattanaik and W. Unger. Line numbers refer to the TeX sources on arXiv.

- arXiv:2212.11328, abstract, lines 44–46: "We have extended this formalism to two flavors, and after a resummation,
  there is no sign problem both for non-zero baryon and isospin chemical potential." Line 477: "The simulations are
  sign-problem free."
- arXiv:2112.11875, line 164: "We will argue that in the strong coupling limit, the Nf=2 formulation remains sign
  problem-free." Line 526: "Some matrix elements are negative, but in the combination of a closed charged meson loop
  the total weight remains positive."

The argument given is the diagonalization of the static lines and examples of matrix elements.

## What is proved in Lean

| Statement | Declaration in `LGTLean/StrongCoupling/` |
|---|---|
| Fermion modes with the canonical anticommutation relations | `annihilate_mul_create`, `create_mul_create`, `annihilate_mul_annihilate` |
| The hadron states of a site with `k` quarks of each color, as color singlets | `hadronStates` |
| The pion operators `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}`, which act on them | `pion`, `pion_mem`, `pionOn` |
| Traces of products of pion operators as finite integer sums | `trace_pionProduct` |
| Two sites, baryon numbers `1` and `0`, four exchanges: weight `-160/9` | `weight_exchanges` |
| In every basis of the hadron states a sequence of intermediate states has a negative weight | `exists_path_neg` |
| The sum over the baryon numbers of both sites is negative for `10/9 ≤ exp(μ_B/T) ≤ 39` | `summedWeight_neg` |
| Three sites, eight exchanges, `μ_B = 0`, summed over all baryon numbers: `-368/729` | `summedWeight_chain` |

No declaration uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`. In the first example the traces for
the baryon numbers `-2, …, 2` are `0, 1, -40, 36, 0` at one site and `0, 36, -40, 1, 0` at the other, and
`36 · (-40) / 3⁴ = -160/9`. A positive factor `1/2` for every exchange, from the prefactor of the Hamiltonian, is left
out.

`exists_path_neg` answers the possibility that another basis or another resummation of the hadron states removes the
sign. The trace is the sum over all intermediate states, and it is negative.

## What is shown on paper

The passage from the lattice path integral to the model: the static staggered line has two modes for every flavor and
color, the static gauge field projects on color singlets, and the pion exchange is `(1/3) ∑ E_{ab}(x) E_{ba}(y)`. See
`docs/paper-gaps/strong_coupling_two_flavors.tex`. It is supported by three checks.

- The dimensions `1, 20, 50, 20, 1` for the baryon numbers `-2, …, 2` add up to the 92 states of the source, with its
  numbers in each sector, and the matrix elements for a single pion charge are its `1, 2/√3, 1`.
- The integral over the gauge field and the quark fields of one site, with eight time slices and insertions of
  `χ̄_f χ_g(t)`, evaluated numerically, agrees with the traces in the sectors `B = -1, 0, 1`.
- A second derivation and program, written independently in another session, gave the same model and the same traces.

### Comparison with the matrix elements printed in the source

Between nondegenerate normalized states the modulus of a matrix element does not depend on the basis. In the model
`J = E/√3`:

| Matrix element | Model | Source |
|---|---|---|
| `⟨π_i \| J_i⁺ \| 0⟩`, `⟨2π_i \| J_i⁺ \| π_i⟩`, `⟨3π_i \| J_i⁺ \| 2π_i⟩` | `1, 2/√3, 1` | `1, 2/√3, 1` |
| between `U, π⁻` and `U, 2π⁻` | `√6/3` | `√6/3` (arXiv:2112.11875; the operator is labelled `π⁺` there) |
| `⟨U, π⁻ \| J⁺ \| U⟩` and the other pairs that share a quark label | `√6/3` | `1` (arXiv:2212.11328) |
| any element for `B = ±1` | squares `1/3, 2/3, 1, 4/3` | examples `2/√5` and `-√3/6`, squares `4/5` and `1/12` |

So the last two rows do not agree. For `B = ±1` the 20 states of the model all have different quark contents, and the
printed values cannot occur between normalized states. The source does not state the normalization of its states and
prints only the raising operators, so a different normalization is not excluded. It also states
`[J_i⁺, J_j⁻] = 0` for `i ≠ j`, which does not hold in the model. The single-site path integral, evaluated numerically,
agrees with the model, also for the sequences `U⁺ π⁻⁺ π⁻⁻ U⁻` and `U⁺ π⁻⁺ U⁻ π⁻⁻` for `SU(3)`.

Therefore the theorems are statements about the model derived here from the lattice action. They are not statements
about the matrices used in the simulations of the source, which are not printed in full.

## How large the effect is

The table gives the average sign `∑ w / ∑ |w|` over all configurations of exchanges, from a complete enumeration up to
order `β⁸` for two sites and `β⁶` for a square of four sites, with `β = 1/𝒯` in the units of the source. "Fixed `B`"
takes the absolute value for fixed baryon numbers of the sites, "summed" after the sum over them. The last column is
the share of the highest order in `∑ |w|`.

| Sites | `β` | `μ_B/T` | Fixed `B` | Summed | Highest order |
|---|---|---|---|---|---|
| 2 | 1 | 0 | 0.99913 | 1 | < 0.0001 |
| 2 | 1 | 2 | 0.99954 | 0.99990 | < 0.0001 |
| 2 | 2 | 0 | 0.98914 | 1 | 0.005 |
| 2 | 2 | 1 | 0.98911 | 0.99884 | 0.004 |
| 4 | 0.5 | 0 | 0.99976 | 1 | 0.0009 |
| 4 | 1 | 0 | 0.99658 | 1 | 0.03 |
| 4 | 1 | 1 | 0.99670 | 0.99960 | 0.03 |

So the sign problem is mild on these lattices. Up to the enumerated orders the summed weights are nonnegative at
`μ_B = 0`; the first example found there has eight exchanges on three sites. How the average sign depends on the volume
was not studied, and nothing is claimed about the results of the simulations in the source. What fails is the absence
of negative weights.

## Without baryons

If every site has baryon number zero, no negative weight was found in about 350 000 random sequences for `SU(3)` and
240 000 for `SU(2)`. A proof idea is described in `positivity_claims.md`; the question is open.

## Prior work

The conventional dimer form with two flavors is known to have a severe sign problem, also without baryons (cited in
arXiv:1211.7322). Searches in December 2026 found no statement that the continuous time form has negative weights;
they were not exhaustive.
