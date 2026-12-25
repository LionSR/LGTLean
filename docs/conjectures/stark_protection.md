# Stark gauge protection

Lang, Hauke, Knolle, Grusdt and Halimeh, arXiv:2203.01338v3, protect the `ℤ₂` gauge theory by
`V Σ_j j (W_j - 1)` with the pseudogenerators `W_j = τˣ_{j-1,j} τˣ_{j,j+1} + 2 n_j`, for initial states
that are superpositions of many gauge sectors. For large `V` they describe the dynamics by
`Σ_w P_w (H₀ + λ H₁) P_w` (`eq:HQZE`), which conserves every `W_j`. Question: are the `W_j` conserved for
indefinite times if `V` is large?

**Summary.** No. The emergent local symmetry `W_j` is not conserved for indefinite times under the
Stark protection, however large `V` is, also not from the source's initial state at `L = 4`. The
target sector `G_j = 1` is not affected, and the localization itself survives numerically.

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

## Remarks

**Weights without this resonance.** Two terms on one bond or on neighbouring bonds can change the
`W_j` at no cost only by `±(2, -4, 2)` for the weights `j` (and by `±(4, 2, 0, -2)` on the ring with
`L = 4`), and for the weights `j²` only by `±(2, 4, -2)` on the first three sites. For the weights `j² + 1`
there is no such change. This was enumerated for `L = 4` and `6`, and with the possible changes on three
sites for all positions and lengths up to `20000`. Two terms of opposite cost on disjoint bonds
commute, and their contributions to the second order cancel. So with the weights `j² + 1` nothing
leaves a sector in second order. Higher orders are not excluded, and the weights grow as `L²`.

**The `U(1)` ring with four sites.** On paper: `Q = Σ_j (-1)^j n_j` is conserved, and the reflection that
exchanges the sites `1, 2` and the sites `3, 4` changes the protection `V Σ_j j (-1)^j G_j` by a multiple of
`Q`. At `Q = 0` it commutes with the full Hamiltonian for every `V`. So a state in a gauge sector that
the reflection moves is found there with probability at most `1/2` on average over infinite time,
if there are no coincidences of levels. The time is about `5·10⁶ / J` at `V = 10`, `λ = 0.5`, and
grows as `V³ / λ²`. This is far beyond the times of the source and does not contradict it. The
initial state of the source is invariant under the reflection. Numerical details are in
`docs/conjectures/dynamics_candidates.md`.

## Open

- A lower bound for the leaving probability that is uniform in `L`.
- The effect of the moving violations on the localization at large `L` and long times.
- The initial state of the source for `L = 8`.
