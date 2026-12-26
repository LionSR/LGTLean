# The string of the `SU(N)` chain breaks and forms again

Status: **proved in Lean** for `SU(N)`, every `N ≥ 2`, in the setting of [`sun_string_breaking.md`](sun_string_breaking.md): one flavour of staggered fermions, an open chain with an odd number `k = 2m + 1 ≥ 3` of links between two static charges, one order of the staggered masses, no cutoff of the electric field. `LGT.FermionChain.exists_string_oscillation` and `LGT.FermionChain.exists_string_rabi` (`LGTLean/Examples/SUNStringOscillation.lean`). Section 4 contains numbers, which are no proof.

## 1. What is proved

`S` is the bare string, `B` the broken string, `Ψ` any solution of the Schrödinger equation in the gauge-invariant states of the sector with `Ψ(0) = S`. `C_F = (N² - 1)/(2N)`, `0 < θ₀ ≤ |ε_e| ≤ θ`, `N θ ≤ a C_F/20`, `θ₁ = θ₀/√N`, `x = N θ/(a C_F)`.

1. **At the resonance.** There are `M` with `|2M - k a C_F| ≤ 40 x² a C_F` and `Ω` such that for every time `τ`

   `| |⟨B, Ψ(τ)⟩|² - sin²(Ωτ) | ≤ 288 x²`, `| |⟨S, Ψ(τ)⟩|² - cos²(Ωτ) | ≤ 576 x²`,

   and `θ₁ (θ₁/(5M))^{k-1}/(2k) ≤ Ω ≤ M (7 N θ/M)^k`.
2. **Near the resonance.** For every `M` with `|2M - k a C_F| ≤ a C_F/4` there are `Ω ≥ 0` and `δ` with `|δ - (2M - k a C_F)| ≤ 108 x² a C_F` such that for every time

   `| |⟨B, Ψ(τ)⟩|² - Ω²/(Ω² + δ²/4) sin²(√(Ω² + δ²/4) τ) | ≤ 288 x²`,

   and the probability of `S` is one minus the same expression up to `576 x²`. Here nothing is proved on the size of `Ω`.

The errors depend neither on the time nor on the length.

**How sharp is the time?** By 1 the string cannot break before a time of the order `1/Ω`: `|⟨B, Ψ(τ)⟩|² ≤ (Ωτ)² + 288 x²`. The two bounds of `Ω` differ by a factor of about `(35 N^{3/2} θ/θ₀)^k`. So for fixed `N` and `θ/θ₀` the time in which the bare string breaks is `(M/θ)^k` up to a factor `C^k`, from both sides, for the same state and the same observable, and also in its dependence on the length. With `k ≈ 2M/(a C_F)` it is `exp((2M/(a C_F)) (log(M/θ) + O(1)))`.

## 2. The proof

*Two eigenvectors.* Let `φ`, `φ'` be the two lowest eigenvectors, `E ≤ E'` their energies. The amplitude between two sites is that of these two vectors, up to the weights of the sites outside them (`LGT.TwoLevel.norm_exp_sub_le`). The rest evolves by a unitary matrix, so the time does not enter the error.

*The weights outside.* `E + E'` is at most the sum of the two diagonal elements, since `S` and `B` are not coupled directly. It is at least this sum plus the gap `g` times the weights outside minus twice the constant `κ` of the form bound. So the weights outside are at most `2κ/g`, of the second order, whatever the detuning is (`LGT.TwoLevel.IsTwoLevel.outside_le`). The same inequalities show that the detuning `(E' - E)(φ_S² - φ_B²)/(φ_S² + φ_B²)` is the difference of the diagonal elements up to `6κ`.

*The lower bound of `Ω`* is that of `string_resonance.md`: at the resonance `Ω = (E' - E)/2`.

*The upper bound of `Ω`* is that for one colour, [`string_resonance.md`](string_resonance.md), section 3a, with the following changes.

* *Fibres.* The chains of diagrams are grouped by their numbers of quarks at the sites. In a fibre only the norm of the state is compared (`LGT.TwoLevel.splitting_le_of_fibres`): the trial state is in each fibre a multiple of the ground state. The bound `f` depends on the numbers only, and a hop enters by the norm of its block between two fibres, which is at most `N`. No element of a hop between two diagrams is needed.
* *The energy.* With `q_v` quarks at the site `v`, `f` is a sum over all perfect matchings of the quarks at the even with those at the odd sites, where several quarks at one site are counted as different (`LGT.StripString.amplitude`). The diagram left of a link can only be trivial if the quarks to its left do not balance: otherwise it has one box up to full columns. So a pair of any matching crosses the link, and the energy is at least the sum of `2M - a C_F d` over the pairs, `d` the distance (`LGT.StripString.energy_ge_matching`).
* *The broken string* is not alone in its fibre for `N ≥ 3`: after the first site there are diagrams other than the full columns with the same number of boxes. The chains with these diagrams have flux on all `k` links (`LGT.StripString.electric_ge_of_quarksAt`). They are separated from the broken string, and each part gets half of the bound.
* *More hops.* A second pair can be created at the sites of a pair. This gives terms of the order `θ²/(a C_F)²` (`LGT.ArcWeight.IsNear.sum_shift_all_le`).

## 3. A weaker bound with less structure

`LGT.StringBreaking.IsModel.exists_oscillation` gives `Ω ≤ 2 a C_F (6x/(1 - 12x))^k` from the form bound of the hops alone, by the decay of the ground state between the two ends (`LGT.TwoLevel.splitting_le`). It has `a C_F` in the place of `M`: many separate pairs add up in the norm of `ℓ²`, and the estimate cannot see that they are independent. The bound `LGT.FiniteGroupFermion.overlap_sq_le` for one colour holds for `M ≥ 240 J` and is `e^{-M/(400J)}`, without a power of the hopping.

## 4. Numbers (no proof)

The matrix of the chains of Young diagrams of section 3 of `sun_string_breaking.md`, all amplitudes equal to `θ`, energies in units of `a C_F`. The mass of the resonance and `Ω` were computed with the Schur complement on `S` and `B`; where `Ω/(a C_F) > 10⁻¹²`, `Ω` was compared with the two lowest eigenvalues of the full matrix, with an agreement of three digits, and the errors of 1 were computed at 20001 times up to `2π/Ω`. The period of the probabilities is `π/Ω`.

| `N` | `k` | states | `x` | `2M/(a C_F) - k` | period in units of `1/θ` | bounds from 1 | error of `sin²`, `cos²` |
|---|---|---|---|---|---|---|---|
| 2 | 3 | 35 | 1/20 | `-4.5·10⁻⁴` | `2.84·10⁴` | `4.1`, `4.8·10⁶` | 0.0005, 0.0014 |
| 2 | 3 | 35 | 1/40 | `-1.1·10⁻⁴` | `1.14·10⁵` | `16.5`, `1.9·10⁷` | 0.0001, 0.0004 |
| 3 | 3 | 114 | 1/20 | `-1.7·10⁻⁴` | `7.84·10⁴` | `2.7`, `2.0·10⁷` | 0.0003, 0.0007 |
| 3 | 3 | 114 | 1/40 | `-4.3·10⁻⁵` | `3.13·10⁵` | `11.0`, `7.9·10⁷` | 0.0001, 0.0002 |
| 2 | 5 | 364 | 1/20 | `-2.6·10⁻⁴` | `7.28·10⁸` | `5.8·10²`, `1.1·10¹³` | 0.0003, 0.0008 |
| 2 | 5 | 364 | 1/40 | `-6.5·10⁻⁵` | `1.17·10¹⁰` | `9.3·10³`, `1.8·10¹⁴` | 0.0006, 0.0007 |
| 3 | 5 | 2940 | 1/20 | `-1.1·10⁻⁴` | `4.51·10⁹` | `3.9·10²`, `1.6·10¹⁴` | 0.0004, 0.0005 |
| 3 | 5 | 2940 | 1/40 | `-2.6·10⁻⁵` | `7.22·10¹⁰` | `6.2·10³`, `2.5·10¹⁵` | not computed |
| 2 | 7 | 4116 | 1/20 | `-1.8·10⁻⁴` | `4.19·10¹³` | `2.2·10⁵`, `5.9·10¹⁹` | not computed |

* The proved bounds are far from the numbers, by a factor `10²` to `10⁶` for the long time and more for the short one. The lower bound of the period says little for `k = 3` and `x = 1/20`.
* `(Ω/θ)^{1/(k-1)} M/θ` is `0.63`, `0.81`, `0.91` for `SU(2)` and `k = 3, 5, 7`, and `0.57`, `0.77` for `SU(3)` and `k = 3, 5`. This agrees with 1.
* **For an experiment**: the oscillation is slow. With `x = 1/20`, for `SU(2)` and three links, one period takes about `3·10⁴/θ`, and for five links about `7·10⁸/θ`. The mass has to be tuned to the resonance with an accuracy of the order of `Ω`, that is `10⁻⁴ θ` and `10⁻⁹ θ`. Larger hoppings than those of the theorem make it faster by the power `k - 1`; there the theorem says nothing.

## 5. Not covered

All limits of `sun_string_breaking.md`: one flavour, one dimension, `k` odd, one order of the staggered masses for `N ≥ 3`, no masses with `2M < (k - 1/4) a C_F`, the mass of the resonance only in a window. In addition: the size of `Ω` away from the resonance, and the best constants. The dependence of the constants on `N` is not sharp: the norm `N` of a hop is used above and an element `1/√N` below. The literature was not searched for these statements, and no priority is claimed.
