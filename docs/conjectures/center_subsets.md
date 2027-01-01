# Positivity of center subsets

Source: J. Bloch and F. Bruckmann, *Positivity of center subsets for QCD*, arXiv:1508.03522. The
labels below are those of its TeX source (version 2).

## The claim

> The positivity of the subset weights – shown for 0+1 dimensions in an earlier study – extends to
> larger lattices: for two sites in the temporal direction and arbitrary spatial extent we give a
> proof of the positivity by decomposing the subset weight in positive summands. From numerical
> evidence we conjecture that the positivity persists on larger lattices

and in the conclusions: "Open issues are the conjecture about the subset positivity for `N_t ≥ 4`
lattices, which still needs to be demonstrated".

The weight of a configuration `(U₀, U)` of `SU(3)` links at strong coupling is `det D`, with the
staggered Dirac operator `D` at the chemical potential `μ` (equation `eq:Dirac_op`). The weight of its
center subset is the average of the `3^V` determinants obtained by multiplying every temporal link by
an independent element of `ℤ_3` (equation `eq:QCD_subsets_partition`). The source checks two-dimensional
lattices in simulations, and 200 random configurations each on `2³`, `4 × 2²` and `2⁴`.

## Result

The conjecture is false (`LGT.CenterSubsets.not_centerSubsetPositivity`). On the `4 × 2 × 2` lattice
at `m = 0` there is a configuration of center elements with the weight, for `X = e^{12 μ}`,

`σ(μ) = X⁴ + X⁻⁴ - 649 (X³ + X⁻³) - 512 (X² + X⁻²) + 27137 (X + X⁻¹) + 2579983`

(`subsetWeight_eq`). At `e^μ = 3/2` it is negative (`exists_subsetWeight_neg`). By continuity the
weight is negative on a nonempty open set of configurations (`isOpen_nonempty_subsetWeight_neg`).

The counterexample extends to every lattice `N_t × 2^d` with even `N_t ≥ 4` and `d ≥ 2` spatial
directions of extent two (`AllLattices.lean`). With the links above on the first four time slices of one
plane and all other links `1`, the weight at `m = 0` is (`subsetWeight_planeLink`)

`σ(ν) · ((20 + e^{12ν} + e^{-12ν})⁴)^{2^{d-2} - 1}`,  `ν = N_t μ / 4`,

with the polynomial `σ` above. For each of these lattices there are links and a `μ > 0` such that the
weight is negative for all sufficiently small masses, including zero
(`exists_subsetWeight_neg_of_even`).

The proof of the source for `N_t = 2` is not affected, so for spatial extents two and `d ≥ 2` the
question is settled: positive for `N_t = 2`, not always positive for even `N_t ≥ 4`.

## The configuration

Coordinates start at zero, `ω = e^{2πi/3}`. All temporal links are `1`. All spatial links are `1`
except, with sites `(t, x₁, x₂)`,

- direction 1: `ω²` at `(0,0,0)` and `(0,1,0)`, `ω` at `(2,1,1)`;
- direction 2: `ω²` at `(1,1,0)` and `(3,0,1)`.

On a direction of extent two a site has the same neighbor in front and behind, and the hopping between
two neighbors is `±(U - V†)` with two independent links. It vanishes for `V = U†`. Four hoppings of
modulus `√3` remain, one on each time slice; they lead around the square of the four spatial sites.

## Derivation by hand

The Lean proof evaluates the sum in the kernel. The following computation gives the same result.

1. All links are multiples of the identity, so `det D = (det D₁)³` with a `16 × 16` matrix `D₁`. The
   hopping changes the parity of a site, so `det D₁ = f(μ) g(μ)`, and `g(μ)` is `f(-μ)` conjugated.
2. In `f` either each spatial site has one of its two coverings of the time circle by temporal hoppings,
   or all four spatial hoppings are used once. With `Y = e^{4μ}` and up to a monomial that cancels
   between `f` and `g`,

   `f = ∏_{s=1}^{4} (1 + Y p_s) - 9 Y θ`,

   where the Polyakov loops `p_s` and the phase `θ` run independently through `ℤ_3`, up to a constant
   phase of `θ` with cube one.
3. Write `A` for the product. The average of `f³ g³` over `θ` is

   `⟨(A³ - 729 Y³)(Ā³ - 729 Y⁻³)⟩ + 729 ⟨A² Ā²⟩ + 59049 ⟨A Ā⟩`,

   and the averages over the `p_s` factorize. With `X = Y³`:

   `σ = (20 + X + X⁻¹)⁴ - 729 (1 + X)⁴ (X⁻¹ + X⁻³) + 729² + 729 · 6⁴ + 59049 · 2⁴`.

For a longer time extent, two adjacent time slices without spatial hopping are eliminated by a Schur
complement, which multiplies three consecutive temporal links into one. This leaves four slices with the
total `N_t μ`. On further directions of extent two the hopping with links `1` cancels, so the planes
decouple. A plane without spatial hopping has the weight `(20 + X + X⁻¹)⁴ > 0`.

The negative term is the interference of the spiral with the straight Polyakov loops. Its sign depends
on the phase of the four spatial hoppings.

## Two dimensions, spatial extent two: positive (paper argument)

This is not formalized. **Claim.** On the lattice `N_t × 2` with even `N_t` and `m = 0`, for all `SU(3)`
links, with `x = 2 cosh (3 N_t μ)`,

`σ(μ) = (x + Re a)² + (Im a)² + 2 (|tr P₁|² + |tr P₂|²) x + r`,  `r ≥ 0`,

where `P₁, P₂` are the two straight Polyakov loops and `a` is defined below. So `σ(μ) ≥ 0`: the
conjecture holds here, up to the question whether the weight can vanish.

*Proof.* The matrix `D` has two blocks, and `σ` is the average over the center of
`f(μ) · conj f(-μ)`, where `f` is the determinant of the block from even to odd sites.

1. Expand `f` in the number of quarks `n_ℓ ∈ {0, …, 3}` on every temporal link `ℓ`. The average over the
   center pairs the terms with occupations `n`, `n'` for which `n_ℓ ≡ n'_ℓ` modulo 3 on every link.
2. Quarks leave even sites and enter odd sites, three at each. With two columns, one of the two links
   between adjacent time slices is traversed upward and the other downward. If `n₁(t), n₂(t)` are the
   numbers on the links above the slice `t` and `h_t` is the number of quarks on the spatial link, then
   `n₁(t-1) + n₁(t) = 3 - h_t = n₂(t-1) + n₂(t)`. So the flux `F = n_up - n_down` does not depend on `t`,
   and `f = ∑_{F=-3}^{3} e^{N_t μ F} c_F`. Paired terms have `F ≡ F'` modulo 3.
3. For `F = ±3` there is one occupation each, with only temporal links, and `c_{±3} = 1` up to a common
   phase of modulus one, because of the antiperiodic boundary conditions. So the pair `(3, -3)` gives
   `2 cosh (6 N_t μ) = x² - 2`, and the pairs `(0, -3)` and `(3, 0)` give `2 x Re a`, where `a` is the
   part of `c_0` with all `n_ℓ ∈ {0, 3}`.
4. Pairs `(1, -2)` and `(2, -1)`. For `F = -2` the numbers `(n_up, n_down)` between two slices are `(0, 2)`
   or `(1, 3)`, and the paired ones with `F = 1` are `(3, 2)` and `(1, 0)`. The site condition for both
   members allows neither two equal types in succession nor a spatial hopping. Hence one column has the
   numbers `1, 2, 1, 2, …` in both members, and the other is filled with triples, downward in one member
   and upward in the other. The product is `|tr P_s|²` for the column `s` with the single quark. The two
   pairs and the two columns give `2 (|tr P₁|² + |tr P₂|²) x`.
5. The terms with `F = F'` give `2 + ∑_{|F| ≤ 2} ⟨|c_F|²⟩ ≥ 2 + |a|²`. The sum is the claim.

For larger spatial extents step 4 fails, since a baryon can change the column between two members of a
pair. In the counterexample above this happens with a hopping of modulus `√3`.

*Numerical check* with random links, some with large hoppings: at `N_t = 4, 6` the exact weight has the
form `x² + K₁ x + K₀`, and `((K₁ - β)/2)² ≤ K₀` with `β = 2 (|tr P₁|² + |tr P₂|²)` in all of 12 configurations.
For `4 × 2` and hoppings `U - ωU` the number `(K₁ - β)/2` came out as the integer `839`, as it must.

## Declarations

All in `LGTLean/Models/CenterSubsets/`, namespace `LGT.CenterSubsets`.

| File | Content |
|------|---------|
| `Defs.lean` | `dirac`, `subsetWeight`, `CenterSubsetPositivity`: the definitions for every lattice |
| `PhasePolynomial.lean` | Laurent polynomials in the center phases, determinants, the average over the center |
| `Counterexample.lean` | `subsetWeight_eq`, `exists_subsetWeight_neg`, `not_centerSubsetPositivity` |
| `FreeWeight.lean` | `sum_det_scalarDirac_zero`: the weight without spatial hopping |
| `TimeSlices.lean` | `det_chainMat`: elimination of time slices without spatial hopping |
| `AllLattices.lean` | `subsetWeight_planeLink`, `exists_subsetWeight_neg_of_even`: all `N_t × 2^d` |
| `Neighborhood.lean` | `continuous_subsetWeight`, `isOpen_nonempty_subsetWeight_neg` |

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Numerical observations (floating point, not proved)

- The sum of all `3^16` determinants, computed directly at `μ = 0.34`, agrees with the formula
  (`-1.196 · 10⁸`).
- For this configuration the weight is negative for about `0.234 < |μ| < 0.540`.
- *Frequency.* Links drawn from the Haar measure, `m = 0`. This is the strong coupling measure without the
  determinant, not the ensemble weighted with it. The weight of every subset was computed exactly; the
  center sum reduces to `3^13` determinants by gauge transformations in the center.

  | Lattice | `μ` | configurations | negative weights | fraction, 95 % bound | average sign of the subset weight | average sign of `Re det`, no subsets | phase-quenched `⟨det⟩/⟨\|det\|⟩` |
  |---|---|---|---|---|---|---|---|
  | `4 × 2 × 2` | 0.24 | 1359 | 0 | `2.2 · 10⁻³` | 1 | `0.702 ± 0.012` | `0.484 ± 0.006` |
  | `4 × 2 × 2` | 0.34 | 3649 | 0 | `8.2 · 10⁻⁴` | 1 | `0.266 ± 0.004` | `0.176 ± 0.002` |
  | `4 × 2 × 2` | 0.5 | 1421 | 0 | `2.1 · 10⁻³` | 1 | `0.0442 ± 0.0006` | `0.0283 ± 0.0003` |
  | `4 × 4` | 0.34 | 1277 | 0 | `2.3 · 10⁻³` | 1 | `0.4748 ± 0.0007` | `0.3156 ± 0.0003` |

  The bound is `3 / n` for no event in `n` samples. The average sign is `⟨Re σ⟩ / ⟨|Re σ|⟩` in the sample; the
  column for `Re det` uses 560 to 1127 of the configurations, all center images included; errors are from a
  jackknife with 50 blocks. So on these lattices the subsets remove the sign problem for all practical
  purposes, and negative weights are rare. The rate itself is not known.
- *Size of the negative region.* Every link of the counterexample multiplied by `exp(iε ∑_a g_a λ_a / 2)` with
  independent normal `g_a`, at `μ = 0.34`: negative in all of 5 samples each for `ε = 0.02, 0.05, 0.1, 0.15,
  0.2, 0.3`, in 5 of 6 for `ε = 0.5`, in none of 6 for `ε = 0.7, 0.9, 1.1`. The weight has modulus about `10⁸`
  or less there, against a Haar mean near `10¹⁰`. No bound on the share of the partition function was computed.
- For a general configuration the weight is not exactly real; the imaginary part was at most 2.2 % of the real
  part in these samples. It cancels exactly between `U` and the complex conjugate links: the determinant
  has real coefficients in the links, and conjugation maps center subsets to center subsets.
  `CenterSubsetPositivity` is a statement on the real part.
- Other configurations of diagonal links on the same lattice have a relatively more negative weight.
- One spatial direction of extent two, `m = 0`: no negative weight was found. The search minimized the
  ratio of the weight to the sum of the moduli of its terms, over `0 ≤ μ < 3`, by random changes of
  diagonal links; the numbers count evaluated configurations.

  | Lattice | center-type links | general diagonal links | smallest ratio |
  |---|---|---|---|
  | `4 × 2` | about 155 000 | about 168 000 | 0.064 |
  | `6 × 2` | about 149 000 | about 316 000 | 0.049 |
  | `8 × 2` | about 44 000 | about 345 000 | 0.049 |

  This agrees with the argument above.
- `4 × 4` lattice, `m = 0`, diagonal links: about 2 000 configurations, partly minimized for the weight and
  for single coefficients of its expansion in `e^{12 μ}`. No negative weight. Single coefficients can be
  negative, but the weight was at least `0.98` times the weight without spatial hopping,
  `(20 + X + X⁻¹)⁴`. Here a triple of quarks on a spatial link has the fixed amplitude `± det U = ± 1`,
  so the mechanism of the counterexample cannot be amplified.

## Not settled

- Two-dimensional lattices with `N_t ≥ 4` and spatial extent at least four.
- Lattices with `N_t ≥ 4` and a spatial extent of at least four. There the hopping between two neighbors
  is a single link and cannot be switched off, so the construction does not apply.
- How often negative weights occur in the ensemble, beyond the bound above, in particular on larger
  lattices.

A search in December 2026 found no published proof or refutation. The journal lists a publisher's
note to the source (Phys. Rev. D 93, 039907), which was not read. The text used here is version 2 on
arXiv, marked there "as published".
