# Stark gauge protection

Lang, Hauke, Knolle, Grusdt and Halimeh, arXiv:2203.01338v3, protect the `ℤ₂` gauge theory by
`V Σ_j j (W_j - 1)` with the pseudogenerators `W_j = τˣ_{j-1,j} τˣ_{j,j+1} + 2 n_j`, for initial states
that are superpositions of many gauge sectors. For large `V` they describe the dynamics by
`Σ_w P_w (H₀ + λ H₁) P_w` (`eq:HQZE`), which conserves every `W_j`. Question: are the `W_j` conserved for
indefinite times if `V` is large?

**Summary.** No. The emergent local symmetry `W_j` is not conserved for indefinite times under the
Stark protection, however large `V` is, also not from the source's initial state at `L = 4`. The
target sector `G_j = 1` is not affected, and the localization itself survives numerically.

Other weights are better. With the bounded periodic weights `1, -2, 3, 1, -2, 3, …` every sector is
protected for times that are small against `V²`, for every length. On a ring no periodic weights
conserve the sectors that are not invariant under the period for truly indefinite times, under a
condition on the levels.

The source claims stabilization for the times that its numerics reach, not for indefinite times, and
measures the localization by the imbalance of the bosons. No statement of the source is
contradicted, and there is no paper-gap note.

## Proved in Lean

`LGTLean/Models/Z2Stark/`. The *leaving probability* is `Σ_w ‖(1 - P_w) e^{-itH} P_w ψ‖²`: the
probability that measurements of all the `W_j` at the times `0` and `t` give different results. The
Hamiltonian, the error (with its terms without coefficient) and the weights are those of the source,
with arbitrary parameters. In both theorems there are `s, a > 0` such that for all large `V` the
leaving probability is at least `a` between the times `s V / 2` and `s V`, and its mean over
`[0, s V]` is at least `a / 2`.

- **Ring with `L = 4`, two bosons, the initial state `ψ₀^z` of the source**
  (`exists_le_leaving_domainWall`), if `λ ≠ 0`, `h ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₃ ≠ 0` and
  `α₁ + α₂ ≠ -2`. The parameters of the source satisfy this. The sectors `W = (1, 3, -1, 1)` and
  `(3, -1, 1, 1)` contain pairs of configurations on which the part that commutes with the protection
  acts by one and the same `2 × 2` matrix. The coupling is `-λ² α₃ (1 + (α₁ + α₂) / 2) / (2 V)` between
  one configuration of each pair (`second_confC_confB`).
- **Every `L ≥ 6`, ring and open chain, a product state with two bosons**
  (`exists_le_leaving_twoBosons`), if `λ ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₄ ≠ 0` and `α₁ + α₂ ≠ 2`. The bosons are
  at the sites `2` and `6` and `W = (-1, 3, -1, 1, 1, 3, 1, …)`. In the sector
  `W = (1, -1, 1, 1, 1, 3, 1, …)` a boson moves on the sites `3, 4, 5`, and the state of middle energy has
  exactly the energy of the product state.
- The second theorem holds for all weights with `c_j ≠ 0`, `c_j ≠ ± c_{j+1}` and `c₁ + c₃ = 2 c₂`, and
  every set of bonds that contains the first four (`exists_le_leaving_of_linear`).
- General lemma: a resonance of second order gives a transition probability that does not depend on `V`
  at times of order `V`, also for initial states that are not eigenvectors
  (`ManyBody.exists_le_norm_resonant_transition`).

**Mechanism.** The change `(2, -4, 2)` of the `W_j` on three neighbouring sites costs no protection
energy, at any position, because the weights are linear. A pair of violations `W_j = 3`, `W_{j+1} = -1`
has the energy `-2 V` everywhere, and moves by one site in second order in `λ`. A larger slope of the
weights does not change this.

**The constant can be small.** It depends on `L` and the parameters.

### Weights without resonances of second order

- **The condition is local** (`IsNonresonant`, `localChanges`): two terms on neighbouring bonds can
  change three neighbouring `W_j` by `42` vectors, `21` up to sign, and none of them may have the cost
  zero. Two terms on disjoint bonds may have opposite costs: the two orders in which they act
  cancel (`second_apply_eq_zero`).
- **Upper bound** (`exists_leaving_le`): for such weights, `L ≥ 3`, all parameters and all states, the
  leaving probability is at most `C (1 / V + |t| / V²)²` for all times and all `V ≥ V₀`. So it is of the
  order `1 / V²` for times of the order `V`, where the weights `j` fail, and small for all times small
  against `V²`. `C` depends on `L`. The proof does not give `C / V²` up to times of the order `V²`.
- **The weights `j² + 1`** satisfy the condition for every `L ≥ 3`, ring and open chain
  (`isNonresonant_quadraticWeight`). They grow as `L²`.
- **The weights `1, -2, 3` with the period three** satisfy it on rings with `3 ∣ L` and on every open
  chain (`isNonresonant_periodicWeight`, `exists_leaving_le_periodicWeight`). The strength of the
  protection does not grow with `L`. A period of one or two sites is not enough, because of the
  change `(2, 0, -2)`.

### A limit for periodic weights

On the ring with `L` even let `c_{j + L/2} = c_j`. The translation by `L/2` sites commutes with the full
Hamiltonian for all `V` and `λ`. If the eigenvalues `w` are not invariant under it, then the mean over
`[0, T]` of the probability of the sector `w` is at most `1/2 + C / T`, for every state
(`exists_mean_sectorProb_le`). **Condition**: `P_w` has no matrix element between an even and an odd
eigenvector with one energy. It is not proved for any example. On paper: at fixed other parameters it
holds for all `V` except finitely many if the even and the odd levels at one number of bosons are
disjoint for one `V`, because the resultant of the two characteristic polynomials is a polynomial in
`V`. The theorem gives no time scale; the time may be very long, also exponentially long in the period.
Sectors invariant under the translation, such as the target sector, are not affected.

## Numerical only

`scripts/stark_protection.py`, exact diagonalization, `J = 1`, `λ = 0.5`, `h = 0.54` and the coefficients
of the source.

- Mean of the leaving probability over all times:

  | state | weights | `V = 10` | `30` | `100` | `300` |
  |---|---|---|---|---|---|
  | `ψ₀^z`, `L = 4` ring | `j` | 0.091 | 0.058 | 0.045 | 0.043 |
  | `ψ₀^z`, `L = 4` ring | `j² + 1` | 5e-4 | 1e-4 | < 1e-4 | < 1e-4 |
  | product state above, `L = 6` ring | `j` | 0.013 | 2e-3 | 8e-4 | 8e-4 |

  For the product state of the theorem the limit is small, since diagonal terms of second order
  separate the two energies. For the worst product state at `L = 6`, two bosons, it is `0.64`.
- `ψ₀^z` at `L = 4`, `V = 10`: the leaving probability is `0.02` at `t = 100` and `0.10` at `t = 1000`.
- Target sector `G_j = 1`: the violation is of the order `1 / V²` for `L = 3, 4`.
- The localization: from `ψ₀^z` at `L = 4` the imbalance at infinite time is `0.34`-`0.37` instead of
  `0.40`, against `0.07` without errors and protection.

- Largest leaving probability of a product state, ring with `L = 6`, `V = 100`, at three times:

  | weights | bosons | `t = V` | `t = V²` | `t = V³` |
  |---|---|---|---|---|
  | `j` | 2 | 5e-3 | 0.93 | 0.89 |
  | `j²` | 2 | 6e-5 | 2e-2 | 5e-3 |
  | `j² + 1` | 2 | 2e-5 | 2e-5 | 2e-5 |
  | `1, -2, 3` | 2 | 2e-4 | 2e-4 | 7e-3 |
  | `j` | 3 | 3e-3 | 0.55 | 0.61 |
  | `j² + 1` | 3 | 2e-5 | 2e-5 | 2e-5 |
  | `1, -2, 3` | 3 | 2e-4 | 9e-4 | 0.78 |

  The weights `j²` have one resonance, `(2, 4, -2)` on the first three sites. The periodic weights
  protect longer than proved here, and fail at times of the order `V³`, in agreement with the limit
  for periodic weights.
- Weights `1, -2, 3`, `L = 6`, `V = 1`: the even and the odd levels are disjoint for one, two and three
  bosons, with distances of `3e-6` to `9e-6`. For large `V` they are closer than the rounding errors.

## Remarks

**Earlier sequences.** arXiv:2110.08041v1 (`LPGthermodynamic.tex`, Appendix on the sequence `c_j`)
uses the periodic sequence `(-1, 3, -7, 17) / 17` and states that it suppresses the processes up to
second order. This holds from the target sector. From other sectors the change `(2, -4, -2)` costs
`-2 - 12 + 14 = 0`, so that for superpositions of sectors the sequence `1, -2, 3` is better, and it is
shorter. So the idea of a periodic sequence without processes of second order is theirs; the
condition for all sectors, the period three and the proof were not found in the literature. Three
web searches and a keyword search in the sources of 17 papers show no quadratic or other nonlinear polynomial weights
(December 2026).

**The `U(1)` ring with four sites.** On paper: `Q = Σ_j (-1)^j n_j` is conserved, and the reflection that
exchanges the sites `1, 2` and the sites `3, 4` changes the protection `V Σ_j j (-1)^j G_j` by a multiple of
`Q`. At `Q = 0` it commutes with the full Hamiltonian for every `V`. So a state in a gauge sector that
the reflection moves is found there with probability at most `1/2` on average over infinite time,
if there are no coincidences of levels. The time is about `5·10⁶ / J` at `V = 10`, `λ = 0.5`, and
grows as `V³ / λ²`. This is far beyond the times of the source and does not contradict it. The
initial state of the source is invariant under the reflection. Numerical details are in
`docs/conjectures/dynamics_candidates.md`.

## Open

- Bounds for the leaving probability that are uniform in `L`, from below for the weights `j` and from
  above for the weights `1, -2, 3`.
- Longer periods and longer times: a period of `p` sites should allow times of a power of `V` that
  grows with `p`.
- The condition on the levels in the limit for periodic weights.
- The effect of the moving violations on the localization at large `L` and long times.
- The initial state of the source for `L = 8`.
