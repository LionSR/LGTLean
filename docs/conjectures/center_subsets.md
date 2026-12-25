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

The proof of the source for `N_t = 2` is not affected.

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

The negative term is the interference of the spiral with the straight Polyakov loops. Its sign depends
on the phase of the four spatial hoppings.

## Declarations

All in `LGTLean/CenterSubsets/`, namespace `LGT.CenterSubsets`.

| File | Content |
|------|---------|
| `Defs.lean` | `dirac`, `subsetWeight`, `CenterSubsetPositivity`: the definitions for every lattice |
| `PhasePolynomial.lean` | Laurent polynomials in the center phases, determinants, the average over the center |
| `Counterexample.lean` | `subsetWeight_eq`, `exists_subsetWeight_neg`, `not_centerSubsetPositivity` |
| `Neighborhood.lean` | `continuous_subsetWeight`, `isOpen_nonempty_subsetWeight_neg` |

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Numerical observations (floating point, not proved)

- The sum of all `3^16` determinants, computed directly at `μ = 0.34`, agrees with the formula
  (`-1.196 · 10⁸`).
- For this configuration the weight is negative for about `0.234 < |μ| < 0.540`.
- Other configurations of diagonal links on the same lattice have a relatively more negative weight.
- With one spatial direction of extent two (`N_t = 4, 6, 8`, diagonal links; for `N_t = 4` also a few
  minimizations over general links) no negative weight was found. The conjecture may be true there.
  Two-dimensional lattices of larger spatial extent were not examined.

## Not settled

- Two-dimensional lattices with `N_t ≥ 4`.
- How often negative weights occur in the ensemble, that is, whether they matter in simulations.

A search in December 2026 found no published proof or refutation. The journal lists a publisher's
note to the source (Phys. Rev. D 93, 039907), which was not read. The text used here is version 2 on
arXiv, marked there "as published".
