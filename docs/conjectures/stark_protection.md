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
condition on the levels. But for every power `k` there are bounded periodic weights that protect every
`W_j` for times that are small against `V^k`, uniformly in the length.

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

### Times of any power of `V`, uniformly in the length

- **Statement** (`exists_norm_flow_siteProj_sub_le`): for `k ≥ 1` and `q ≥ 2` take `c_j = 5^{j mod P}`
  with a period `P ≥ q k + 1`, on a ring with `P ∣ L` or on an open chain. For all `V ≥ V₀`, all `j`
  and `t`, the projections onto the values of `W_j` change by at most
  `C (V^{1/q} / V + |t| / V^k)` in norm. `C` and `V₀` depend on `k`, `q` and the parameters, not on `L`.
  The leaving probability is at most `L` times the square (`exists_leaving_le_powerWeight`).
- **Why**: two values of a `W_j` differ by at most `4`, so that powers of `5` separate all values of the
  `W_j` on every interval with at most `P` sites. The effective Hamiltonian of the local transformation
  has terms on intervals, and those on at most `P` sites conserve every `W_j`.
- **General form** (`LGT.IsGaussFamily.exists_power_protection`): for any commuting local charges with
  integer values, terms on two sites, and integer coefficients that separate the charges on the
  connected regions with at most `q k + 1` sites, in any dimension. It follows from the theorem on the
  linear protection that the library already had (`LGTLean/Reduction/GaussPenaltyLattice.lean`), with
  a decay rate that grows as `(ln V) / q`.
- **Price**: the first term is `V^{-(1 - 1/q)}`, not `1 / V`, and the weights go up to `5^{P - 1}`, for
  `k = q = 2` up to `625`. The weights `1, -2, 3` are much smaller for `k = 2`, but their constant depends
  on `L`.

- **Range against time** (`LGT.IsGaussFamily.exists_exponential_protection`): coefficients that
  separate the charges on the regions with at most `R` sites protect up to `C (1 / V + |t| e^{-R})` for
  `V ≥ a (R + 1)`, with `C` and `a` independent of `R` and `L`. So a period of the order `ln V` is enough
  for a power of `V`, and a period proportional to `V` gives times exponential in `V`. Proof: the
  linear protection with the fixed decay rate `κ' = 1` and `n = ⌊(R + 1) / ln 2⌋` steps.

### The quantum link models, in one and more dimensions

- **The model of arXiv:2104.07040, every link spin `S = n / 2`** (`QuantumLink.SpinS.exists_power_protection`):
  Hamiltonian, error and generators of the source on a ring. With `c_j = (2 n + 2)^{j mod P}`,
  `P ≥ q k + 1`, `P ∣ L`, every `G_j` changes by at most `C (V^{1/q} / V + |t| / V^k)`, and the gauge violation
  `L⁻¹ Σ_j ⟨G_j²⟩` of every gauge-invariant state is at most the square, `C` independent of `L`. For the
  sequence `(-1)^{j+1}` of the source this is false on six sites for `S = 1/2`
  (`docs/conjectures/noncompliant_protection.md`).
- **Any lattice, with fermions and an arbitrary local gauge-breaking error**
  (`TruncatedU1.exists_power_protection`): coefficients `1 ≤ c_v ≤ (2 g f + 2)^{N - 1}`, with `N` the size of
  the balls of radius `R - 1` of the lattice, of the order `(q k)^d` in `d` dimensions. The abstract form
  for a graph is `LGT.IsGaussFamily.exists_power_protection_of_graph`.

### The same for the model of arXiv:2108.02203

The two statements side by side, for the open chain and the error of that source and a start in the
target sector `G_j = 1`:

| weights | violation | where |
|---|---|---|
| `(6 (-1)^j + 5) / 11`, the sequence of the source | at least `c > 0` for `s V / 2 ≤ t ≤ s V`, for some states, every `L ≥ 3`, every even `N` with `2 ≤ N < L` | `Z2Pseudogenerator.exists_le_violation` |
| `1, -2, 3`, period three | at most `C (1 / V + \|t\| / V²)²`, every state, every `L ≥ 3`, every `N` | `Z2Pseudogenerator.exists_violation_le_periodicWeight` |
| `5^{j mod P}`, `P ≥ q k + 1` | at most `2 (C (V^{1/q} / V + \|t\| / V^k))²`, every state, `C` independent of `L` | `Z2Pseudogenerator.exists_violation_le_powerWeight` |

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

`scripts/numerics/stark_protection.py`, exact diagonalization, `J = 1`, `λ = 0.5`, `h = 0.54` and the coefficients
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
- **An independent test of the hierarchy.** Computed by the parent session with its own program, not
  by the script of this repository: exact diagonalization of the ring, the largest leaving
  probability of a product state at the times `V²`, `V³`, `V⁴`; `V` multiplies the smallest weight.

  | ring | weights | `V` | `t = V²` | `t = V³` | `t = V⁴` |
  |---|---|---|---|---|---|
  | `L = 5`, `N = 1, 2, 3` | `5^j` | 10 | 4e-3 to 7e-3 | same | same |
  | `L = 5`, `N = 1, 2, 3` | `5^j` | 30 | 4e-4 to 9e-4 | same | same |
  | `L = 5`, `N = 1, 2, 3` | `5^j` | 100 | 4e-5 to 6e-5 | same | same |
  | `L = 6`, `N = 3` | `5^{j mod 6}` | | as for `L = 5` | same | same |
  | `L = 6`, `N = 3` | `5^{j mod 3}` | 30 | 8e-4 | 1.5e-3 | 0.53 |
  | `L = 6`, `N = 3` | `5^{j mod 3}` | 100 | 7e-5 | 1.3e-2 | 1.0 |
  | `L = 6`, `N = 3` | `1, -2, 3` | 100 | 9e-4 | 0.78 | 1.0 |

  A longer period protects for a higher power of `V`, and a short one fails later.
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
- The first term `1 / V` in place of `V^{1/q} / V` for the times of order `V^k`, and the smallest
  weights for each `k`.
- The condition on the levels in the limit for periodic weights, for any example. It was not
  attempted in Lean.
- The effect of the moving violations on the localization at large `L` and long times.
- The initial state of the source for `L = 8`.
