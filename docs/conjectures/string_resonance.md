# At resonance the string breaks, at a time that is exponential in the mass

Status: **proved in Lean** for a finite gauge group with one colour of staggered fermions on an open chain with an odd number of links. `LGT.FiniteGroupFermion.exists_string_breaking` and
`LGT.FiniteGroupFermion.overlap_sq_le` (`LGTLean/Examples/StringResonance.lean`).

## 1. The question

All other theorems on strings bound the lifetime from below (`string_lifetime_chain.md`, `bare_string_quench.md`). Does the string break at all, and is the exponential law of the lifetime optimal?

## 2. What is proved

An open chain with `L ≥ 3` links, `L` odd, `H = a Σ_e (1 - Π_e) + M Σ_v n_v + Σ_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`, `0 < θ₀ ≤ |t_e| ≤ θ`. Bare string `S`: no quarks, flux on all links, energy `L a`. Broken string `B`: a quark at each end, no flux, energy `2M`.

1. For `θ ≤ a/20`, whatever `L` is, there are `M` with `|2M - L a| ≤ 40 θ²/a` and `τ` with `0 < τ ≤ π L / (θ₀ (θ₀/(5M))^{L-1})` such that `|⟨B, e^{-iτH} S⟩| ≥ 1 - 228 (θ/a)²`.
2. For `0 < Δ ≤ a/4` and `2M ≥ L a + Δ` or `L a - a/4 ≤ 2M ≤ L a - Δ`, and every `τ`, `|⟨S, e^{-iτH} S⟩| ≥ 1 - 72 θ²/(aΔ)` (`LGT.FiniteGroupFermion.string_survival_ge`), for every odd `L ≥ 3`. So near `2M = L a` the string breaks at the resonance only, up to a window of the order `θ²/a`.
3. For `M ≥ 240 J`, `J = 2e²(a + 2 max|t_e|)`, and every `τ`, the probability `p(τ) = |⟨B, e^{-iτH} S⟩|²` satisfies `L p(τ) ≤ ((L+1)/a) ((4π + 192π²)(4e² max|t_e|)²/M + 32 J (1 + 3J|τ|) e^{-M/(400J)})`.

With `L ≈ 2M/a` the upper bound in 1 is about `exp((2M/a) log(5M/θ₀))`, and 3 gives a lower bound of the order `e^{M/(400J)}/J`. **So at resonance the time of the breaking is exponential in `M/a`**, up to a logarithm of `M/θ` and the constants in the exponents.
3 is not empty only for `M ≥ 240 J`, that is for `L` of some thousands; 1 holds from `L = 3` on.

4. **For all times, and with the logarithm** (`LGT.FiniteGroupFermion.exists_string_oscillation`, `LGTLean/Examples/StringOscillation.lean`). For `θ ≤ a/20` and every odd `L ≥ 3` there are `M` with `|2M - L a| ≤ 40 θ²/a` and `Ω` with

   `θ₀ (θ₀/(5M))^{L-1}/(2L) ≤ Ω ≤ M (7θ/M)^L`

   such that for every `τ`: `| |⟨B, e^{-iτH} S⟩|² - sin²(Ωτ) | ≤ 288 (θ/a)²` and `| |⟨S, e^{-iτH} S⟩|² - cos²(Ωτ) | ≤ 576 (θ/a)²`.

So for `θ₀` and `θ` of the same order the time `1/Ω` in which the bare string breaks is `(M/θ)^L`, up to a factor `C^L`. **The logarithm belongs to the exponent**: with `L ≈ 2M/a` the time is `exp((2M/a)(log(M/θ) + O(1)))`. This holds from `L = 3` on, for the same Hamiltonian, the same state and the same observable, and it replaces 3 as the lower bound of the time.

## 3. The proof of 1

*The other energies.* On the chain the Gauss law fixes the flux of a link by the charge `q_e = Σ_{v ≤ e} (-1)^v d_v` to its left, `d_v = 1` for a quark at `v`. The total charge vanishes, so there is no state with one quark. With two quarks some link has `q_e = 0`, that is flux, unless they are at the two ends.
With three or more quarks the mass is at least `3M ≈ 3La/2`. So near `2M = L a` all states other than `S` and `B` are higher by `a/2`. This holds for every value of the energies of the links with other charges, as long as they are not negative.

*The hops as a form.* A hop only creates or annihilates a pair of neighbours. With `2|αβ| ≤ η|α|² + |β|²/η` and `η = 8θ/M` the hops are bounded by `M/8` for each pair of neighbours plus the constant `8Lθ²/M ≈ 16θ²/a`. **The constant does not grow with `L`**, since `L/M ≈ 2/a`. This replaces the condition
`θ ≪ a/L` that a bound by the norm of the hops would need.

*The mass at the resonance.* All elements outside the diagonal are `≤ 0` after a change of phases, since a hop has no sign on an open chain. So there is a nonnegative ground state `φ`. For `2M = La - δ` its weight at `B` is the larger one and for `2M = La + δ` the one at `S`, `δ = 40θ²/a`. By compactness and connectedness there is `M` between them
with `φ(S) = φ(B)`. No uniqueness is used: if there are two ground states, a combination of them has equal weights.

*The splitting.* Let `φ'` be the next eigenvector, with the energy `E'`. Then `E' ≤ (La + 2M)/2` by the trial state `S - B`, which is orthogonal to `φ`. Both `φ` and `φ'` have a weight of at most `q = 76(θ/a)²` outside `S`, `B`, so `φ'(S) ≈ -φ'(B)`. The identity
`2(E' - E) = Σ_{x,y} (-H_xy) φ_x φ_y (φ'_x/φ_x - φ'_y/φ_y)²`, restricted to a path of `L` steps from `S` to `B`, and `φ_y ≥ (θ₀/R) φ_x` for neighbours on the path with `R = 5M`, give `E' - E ≥ θ₀ (θ₀/R)^{L-1}/L`. On the path there are never more than four quarks.

*The time.* At `τ = π/(E' - E)` the phases of `φ` and `φ'` are opposite, and the amplitude is at least `2φ(S)² - 1 + (φ'(S) - φ'(B))²/2 ≥ 1 - 3q`. ∎

*Away from the resonance* (2). For `2M ≥ L a + Δ` the string has the lowest energy, and the form bound gives the ground state the weight `≥ 1 - 18θ²/(aΔ)` at `S`. For `2M ≤ L a - Δ` the ground state is close to `B`, and the next eigenvector to `S`. A state with the weight `x²` in an eigenvector returns with an amplitude `≥ 2x² - 1` at every time.

No perturbation theory of the order `L` is needed, and no bound of a third level.

## 3a. The proof of the upper bound in 4

*The supersolution.* Let `f ≥ 0` be a function of the configurations with `f(S) = 1` and `((H - E) f)(x) ≥ 0` for `x ≠ S, B`. Then `(E' - E)(1 - f(B)) ≤ 2 Σ_x h(B,x) f(x)` (`LGT.TwoLevel.splitting_le_of_supersolution`). The trial state is the minimum of `f` and `φ/φ(S)`; the operator is not inverted.

*The function.* For a configuration `x` with quarks at the even sites `E` and the odd sites `O`,

`f(x) = Σ_π Π_{(i,j) ∈ π} u(|i - j|)`,

the sum over all perfect matchings `π` of `E` and `O`, that is the permanent of a block of the matrix `u(|i - j|)`. The weight of a pair is `u(2s+1) = 4 (θ/2M)^{2s+1} 10^s C_s Π_{1≤j≤s} 2M/(2M - a(2j+1))`, `C_s` the Catalan number (`LGT.ArcWeight.weight`).

*The energy.* The links with flux missing are covered by the pairs of any matching. So the energy above `E` is at least the sum of `2M - a|i - j|` over the pairs of any matching (`LGT.PairChain.energy_ge_matching`).

*The hops.* The annihilation of two neighbours gives `u(1)⁻¹` for a matching that contains the pair. By the expansion of the permanent, the creation of two neighbours either adds the pair, or replaces one pair by two (`LGT.matchingSum_insert`). So the inequality reduces to one for a single pair (`LGT.ArcWeight.IsNear.sum_shift_le`). Its main part is `θ Σ_{s+t=n-1} u(2s+1) u(2t+1) ≤ (2/5)(2M - a(2n+1)) u(2n+1)`, for which the recursion of the Catalan numbers is made. All other terms are smaller by `θ²/a²`.

*The result.* `Ω ≤ 2M f(B) = 2M u(L)`. The product of the energies is that of a factorial, `Π_j 2M/(2M - a(2j+1)) ≤ (7/4) (4.9)^{(L-1)/2}` by `x^n/n! ≤ e^x`. ∎

The many orders of the hops and the separate pairs are contained in the permanent. No order of perturbation theory is singled out, and there is no remainder.

*Test, before the proof:* the inequality for `f` was computed for all configurations with `L = 3, 5, 7, 9`, `θ/a = 1/20, 1/100` and `2M = L a ± a/10`. The hops needed at most `0.48` of the energy.

## 3b. Numbers (no proof)

Equal amplitudes `θ = a/20`, all other fluxes with the energy `a`; `Ω` from the Schur complement on `S` and `B`, period `π/Ω`:

| `L` | states | period in units of `1/θ` | bounds from 4 | `(Ω/θ)^{1/(L-1)} M/θ` |
|---|---|---|---|---|
| 3 | 6 | `5.0·10³` | `8.2`, `4.2·10⁵` | 0.75 |
| 5 | 20 | `3.2·10⁷` | `1.2·10³`, `1.2·10¹¹` | 0.88 |
| 7 | 70 | `4.6·10¹¹` | `4.5·10⁵`, `8.1·10¹⁶` | 0.96 |
| 9 | 252 | `1.2·10¹⁶` | `3.4·10⁸`, `9.5·10²²` | 1.02 |
| 11 | 924 | `4.7·10²⁰` | `4.1·10¹¹`, `1.8·10²⁹` | 1.06 |

The last column stays of the order one, as 4 says. By 4 it is between `1/5` and `7`, up to factors that tend to one.

## 4. Literature

A short search, no claim of completeness and none of priority. Three recent numerical papers on the dynamics of string breaking were read in part (the main text, not all of the supplements): arXiv:2507.01950 on `ℤ₂` in two space dimensions, arXiv:2509.08868 on `SU(2)` in two space
dimensions, and arXiv:2504.13760 on a `ℤ₂` chain. The first states resonances for segments of `d` links and estimates by perturbation theory a time that is proportional to the inverse of the hopping amplitude to the power `d`, as in the bound in 1. No bound was found in them.

## 5. Not covered

- Masses with `2M < (L - 1/4) a`. There the string can break in its interior, with resonances at `2M = (L - 2j) a` in the energies without hopping.
- Strings longer than `2M/a`: breaks at many places are possible.
- The upper bound of 4 for more colours.
- `SU(N)`, by the method of this note. For `SU(2)` without a cutoff see [`su2_string_breaking.md`](su2_string_breaking.md), for every `N` and one order of the masses [`sun_string_breaking.md`](sun_string_breaking.md). The part on the chain of pairs (`LGT.PairChain.exists_breaking`) allows different energies of the fluxes, at most `a`.
- The constants: the bounds of 4 differ by a factor of about `35^L` for `θ₀ = θ`.
