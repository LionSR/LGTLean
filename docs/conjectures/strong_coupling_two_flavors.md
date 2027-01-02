# The sign of the weights in two-flavor strong coupling lattice QCD

**Status: refuted for the model of the site states that is derived here on paper from the lattice action.** Proved in Lean for that model, for `SU(3)`
and two flavors in the chiral limit: configurations of pion exchanges with negative weight exist at nonzero baryon
number, in every basis of the hadron states, and also after the sum over the baryon numbers of all sites. The sign of
every weight is known: without baryons all weights are nonnegative, and a baryon contributes a sign `-1` for every
exchange of one of the four pions that acts at its site.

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

| Statement | Declaration in `LGTLean/Models/StrongCouplingQCD/` |
|---|---|
| Fermion modes with the canonical anticommutation relations | `annihilate_mul_create`, `create_mul_create`, `annihilate_mul_annihilate` |
| The hadron states of a site with `k` quarks of each color, as color singlets | `hadronStates` |
| The pion operators `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}`, which act on them | `pion`, `pion_mem`, `pionOn` |
| Traces of products of pion operators as finite integer sums | `trace_pionProduct` |
| Two sites, baryon numbers `1` and `0`, four exchanges: weight `-160/9` | `weight_exchanges` |
| In every basis of the hadron states a sequence of intermediate states has a negative weight | `exists_path_neg` |
| The sum over the baryon numbers of both sites is negative for `10/9 ≤ exp(μ_B/T) ≤ 39` | `summedWeight_neg` |
| Three sites, eight exchanges, `μ_B = 0`, summed over all baryon numbers: `-368/729` | `summedWeight_chain` |
| A basis with nonnegative matrix elements for every baryon number, up to a sign of the operators | `PositiveTable.exists_nonneg_basis` |
| `(-1)^n` times the weight is nonnegative, for all sites, baryon numbers and exchanges | `sign_mul_weight_nonneg` |
| All weights are nonnegative if every site has baryon number zero | `weight_nonneg_of_neutral` |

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

## The sign of every weight

Let `n` count, over the sites with nonzero baryon number, the exchanges of the pion with the labels `u, d'` that act at
the site. Then `(-1)^n w ≥ 0` for every configuration on any finite set of sites, for fixed baryon numbers of the sites.
So the claim of the source is true for this model without baryons, and with baryons the sign is explicit.

*Proof.* At baryon number zero every color carries a pair of the four labels, and the hadron states are the polynomials
of degree `N_c` in the six pairs modulo one quadratic relation (the coordinate ring of the Grassmannian of planes in
`ℂ⁴`). After reversing the sign of `E_{ud'}` and `E_{d'u}` the relation reads `p₀ p₁ = z₁₁ z₂₂ + z₁₂ z₂₁`, and the operators act
on the six variables with nonnegative coefficients. The monomials without `p₀ p₁` are a basis, and rewriting `p₀ p₁` keeps
all coefficients nonnegative. For the baryon numbers `±1` the monomials in the four labels are such a basis without a
change of sign. An exchange acts at two sites, so the two changes of sign cancel if both have baryon number zero.

This argument is for every number of colors. The proof in Lean is for `SU(3)`, with the basis and the 216 relations as tables
that the kernel checks. The choice of the pair `u, d'` is a convention; any other of the four pions gives an equivalent
rule. For three flavors there is no
such rule, see the next section.

## Three flavors: no such rule

The model of a site is carried over: six flavor labels `u, d, s, u', d', s'`, 18 modes, `B = k - 3`, dimensions
`1, 56, 490, 980, 490, 56, 1`. The comparison with the path integral of a site was made for two flavors only.

**Lean, sum over all hadron states** (`LGTLean/Models/StrongCouplingQCD/ThreeFlavorsPlaquette.lean`).

| Statement | Declaration |
|---|---|
| Four sites on a square, all with `B = 0`, and 36 exchanges between neighbors have the weight `-2²⁴/3¹⁷` | `weight₃_plaquette` |
| For `B = -1, 0, 1` no signs of the pion operators make all traces over a site nonnegative | `exists_neg_of_signs` |

A weight is a product of traces and does not depend on a basis. The second statement is about signs of the operators
only and says nothing about other bases, which the first one covers.

*Proof.* At `B = 0` a site has nine quarks. Nine operators that move a quark from an unprimed to a primed label annihilate
every state except the one with all unprimed labels filled, so a product that contains them has rank one
(`trace_pionProduct₃`). The amplitude to the state with all primed labels filled is, up to a positive factor, the
coefficient of a monomial in `det(x)³` with a `3 × 3` matrix `x` of variables. The products of the three positive and of the
three negative terms of a `3 × 3` determinant are equal, so no signs of the variables make all terms positive. For
`2 × 2` this is possible, in agreement with the rule for two flavors.

**Lean, fixed strange content** (`LGTLean/Models/StrongCouplingQCD/ThreeFlavors.lean`). Two sites, both with baryon number zero, and
four exchanges of light pions have the weight `-160/9` (`strangeWeight_exchanges`), if the numbers of quarks with the labels
`s, s'` are `(0, 0)` at the first and `(3, 0)` at the second site. They are conserved, and the weight is not summed over them.
The same product of four operators has the trace `36` or `-40` for the two contents (`trace_lightPionProduct_sign`): a
filled or empty label is a color singlet, so the light quarks alone form a two-flavor site with a baryon number that need
not be zero.

**Exact computation, not in Lean: shorter examples.** The word
`E_{ia'} E_{jb'} E_{a'j} E_{b'i}` has the traces `10, -161, -588, -161, 10` for `k = 1, …, 5`. By flavor symmetry this holds for all
nine four-cycles of the graph `K_{3,3}` of the labels. If signs of the operators made all traces nonnegative, `E_{ab}` and
`E_{ba}` would have the same sign, and the product around every four-cycle would be `-1`. But the three four-cycles of
`K_{2,3}` contain every edge twice, so their product is `+1`. Hence no such signs exist for `|B| ≤ 1`.

At `B = 0` two sites always have a nonnegative weight after this sum: by duality the two traces are equal. Three
sites with `B = 0` can have a negative one. With the labels `0, 1, 2 | 3, 4, 5` let the operators at the middle site be
`E_{03}, E_{51}, E_{15}, E_{31}, E_{14}, E_{40}`, the exchanges 2, 3 with one neighbor and the others with another. The traces are
`302`, `1134` and `-21`, so the weight is `-302 · 1134 · 21 / 3⁶`, about `-9865`.

The sum over the baryon numbers at `μ_B = 0` does not remove the sign: for `E_{03}, E_{31}, E_{14}, E_{40}, E_{05}, E_{50}` at the
middle site, the last two with one neighbor and the others with another, the sums of the traces over `k` are `-86`,
`2214` and `217`.

The traces were computed with the matrices of `SU(6)` and, independently, in integers by projecting the Fock space on the
color singlets. The size of the average sign was not studied.

## Prior work

The conventional dimer form with two flavors is known to have a severe sign problem, also without baryons (cited in
arXiv:1211.7322). Searches in December 2026 found no statement that the continuous time form has negative weights;
they were not exhaustive.

**The sign rule.** No source for it was found. It contradicts the sentence of arXiv:2112.11875, line 526, that in a closed
charged meson loop "the total weight remains positive", only when baryons are present; without baryons it confirms it.
W. Unger, PoS LATTICE2023 176, repeats that there is no sign problem at nonzero baryon and isospin density.

**More than two flavors.** No source was found that states positivity for a specific three-flavor weight, but
arXiv:2112.11875 claims it by implication. Its abstract, line 22, says that the generalizations, among them "the flavor
dependence", allow investigations "that are sign problem-free". Line 364: "Only the non-trivial contribution … and its
generalizations for N_f > 2 induce minus signs. Those link states can be resummed and diagonalized". Line 371: "All states …
for N_f = 2, 3 contribute with a weight 1, although some dimer-based link weights are negative." The explicit statement in
line 164, "remains sign problem-free", is for `N_f = 2` only. Line 371 is about static states, which is consistent with the
model; the conclusion that no signs remain fails for three flavors. arXiv:2212.11328, line 216, gives `d = 2074` hadron states
for `N_f = 3`, which is the sum of the dimensions above.

**The site states.** B. Bringoltz and B. Svetitsky, hep-lat/0211018, treat the Hamiltonian theory at strong coupling. Their site
states are color singlets in the representation with `N_c` columns and a number of rows fixed by the baryon number, as
here.

**The commutators.** arXiv:2212.11328, arXiv:2406.18721 and PoS LATTICE2023 176, equation (4), print
`[J_i⁺, J_j⁻] = 0` for `i ≠ j`. This fails for the operators here. If the raising operators also commute among themselves, it
would give four independent spins `3/2`, and from the vacuum a space of dimension `4⁴ = 256`, more than the 50 states with
`B = 0`. arXiv:2406.18721, line 227 of its section on results, says that the structure of the two-flavor
representations "still has to be determined".
