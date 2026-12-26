# The pressure of heavy dense QCD beyond baryon onset at large `N_c`

Record of 2026-12-26.

## What is proved in Lean

`LGTLean/HeavyDense/`, for `SU(N_c)` with `N_c ≥ 2`, `N_f` flavors, `β = 0`, on periodic lattices with `N_τ L³` sites, `L ≥ 3`,
antiperiodic in time:

| Statement | Declaration |
|---|---|
| `det D / (2κ e^{μ})^{2 N_c N_τ L³} → ∏_t det(1 - κ A_t)²` for `μ → ∞`, all links | `tendsto_det_wilson` |
| `a⁴p - 2 N_f N_c (ln 2κ + μ) → L⁻³ ln ∫ det(1 - κ A)^{2N_f} dU` for `μ → ∞`, fixed `N_c`, small `κ` | `tendsto_pressure` |
| This limit is `-6 N_f N_c κ² - 33 N_f N_c κ⁴ + O(κ⁵)` | `log_hoppingIntegral_cubic` |

So for `N_f = 2` the exact coefficient of `κ⁴` is `-66 N_c`, and the printed `+198 N_c` disagrees with it. Not in Lean: that the
limit `N_c → ∞` at fixed `h₁ > 1`, which the source takes, gives the same (finding 2), and the statement to all orders
(finding 3).

## The claim

O. Philipsen, J. Scheunert, arXiv:1908.03136, lines 894–899: "The most intriguing result of this section is the
N_c-scaling of the pressure beyond baryon onset, p ∼ N_c. … Stability of this finding through three orders suggests it to
hold to any order in the hopping expansion, and thus for all current quark masses." The same in arXiv:1912.01724, lines
478–483 ("this suggests to hold to all orders in the hopping expansion, and then would be a genuine effect beyond
saturation"), and in arXiv:2011.00504, line 403. The setting is lattice QCD with `N_f` flavors of Wilson quarks at strong
coupling, `β = 0`, with `h₁ = (2κ e^{aμ})^{N_τ} > 1` and `N_c → ∞`. The table in line 883 gives for `N_f = 2`
`a⁴p ∼ (4 ln h₁ / N_τ) N_c`, `-12 κ² N_c`, `+198 κ⁴ N_c`.

## Findings

**1. The highest power of the fugacity, exactly.** Let `D` be the Wilson matrix for one flavor on a lattice with `V` spatial
sites. Then `det D` has the term of highest degree in `e^{aμ}`

`(2κ e^{aμ})^{2 N_c V N_τ} ∏_t det(1 - κ A_t)²`,   `A_t = ∑_i (U_i + U_i†)` on the time slice `t`.

*Proof.* The forward hopping `κ e^{aμ} (1 - γ₀) U₀` maps the spin subspace `γ₀ = -1` onto itself with determinant
`(2κ e^{aμ})^{2 N_c V N_τ}`, up to the boundary sign, and vanishes on `γ₀ = 1`. The rest is the block of `D` on `γ₀ = 1`, at
order zero in `e^{-aμ}`. There `(1 ∓ γ_i)` is the identity, since `γ_i` exchanges the two subspaces. Checked numerically
for random `SU(2)` and `SU(3)` links on three lattices, to relative accuracy `10⁻⁹` or better at large `μ`.

**2. The pressure for `h₁ > 1`, `N_c → ∞`.** Lower powers of the fugacity are suppressed by `h₁^{-N_c}` at every order in `κ`.
So, up to these terms, at `β = 0`
`a⁴ p = (2 N_f N_c / N_τ) ln h₁ + (1/V) ln ∫ dU det(1 - κ A)^{2 N_f}`, with the integral over the links of one time slice.

**3. The claim holds to all orders.** The coefficient of `κⁿ` in the last term is `-(2 N_f / n) c_n N_c + O(1)`. Here `c_n`
is the number of closed walks of length `n` from a vertex of the tree with six edges at every vertex, `c₂ = 6`, `c₄ = 66`,
`c₆ = 876`; odd `n` give zero. This uses the known large `N_c` behavior of connected moments of traces of independent
Haar unitaries: the mean of `Tr Aⁿ` is `c_n N_c V + O(1/N_c)`, and connected correlations of `k` traces are `O(N_c^{2-k})`. It
is a proof on paper that relies on this theorem.

**4. The printed coefficient at `κ⁴`.** For every `N_c ≥ 2` the coefficient is exactly `-33 N_f N_c` on a large lattice, for `N_f = 2` `-66 N_c`, and not
`+198 N_c`. The coefficient at `κ²`, `-6 N_f N_c = -12 N_c`, agrees with the table. The free energy printed in the source
(lines 621–649) gives at saturation terms proportional to `N_τ N_c²`, which cannot be right. With the sign of the term
with `N_τ (N_τ - 1)` reversed these cancel, and what remains is `-33 N_f N_c + 12 N_f N_c`; the last part comes from the term
`12 N_f κ⁴ N_τ (z₁₁/z₀)³ / N_c²`. So this formula has at least two misprints or errors at saturation. A guess, no more: `-66 N_c = -198`
at `N_c = 3`, which may be the origin of the number.

**5. Interpretation.** All corrections in this regime are independent of `μ` and of the temperature. They are the
contribution of the spin components `γ₀ = 1` in front of a completely filled lattice. So the scaling `p ∼ N_c` at strong
coupling is a property of the saturated state at every order, while the source describes the corrections as "a genuine
effect beyond saturation".

A search in December 2026 found no proof of the claim and no correction of the table; it was not exhaustive.
