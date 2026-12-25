# Candidates: real-time dynamics and error robustness

A search of about half an hour on 2026-12-25: three web searches and the TeX sources of 17 papers,
read by keyword, not in full. No arXiv number below occurred on another branch, except
2111.02427, which is cited in `noncompliant_protection.md`.

| Source | Claim supported by numerics or by a formal expansion | Remark |
|---|---|---|
| Halimeh, Hauke, arXiv:2004.07248 and arXiv:2004.07254 | **Chosen.** Staircase prethermalization in the `ℤ₂` theory: after a gauge-breaking error of strength `λ` the violation has plateaus at times `λ^{-s}`, `s ≤ L/2`; the last, at `λ^{-L/2}`, is full violation; "the maximal violation seems to always occur at the final timescale" | Exact diagonalization for `L = 4, 6, 8` and a Magnus expansion. See below |
| Lang, Hauke, Knolle, Grusdt, Halimeh, arXiv:2203.01338 | Stark gauge protection keeps disorder-free localization "up to all accessible times" | Same type of question as the noncompliant sequence; **Settled for the emergent symmetry `W_j` of the `ℤ₂` theory**: it is not conserved for indefinite times, see `docs/conjectures/stark_protection.md`. The localization itself is not contradicted |
| Halimeh, Homeier, Schweizer, Aidelsburger, Hauke, Grusdt, arXiv:2108.02203; Van Damme et al., arXiv:2110.08041 | Local pseudogenerators with noncompliant sequences protect up to all accessible times | arXiv:2108.02203 is **settled for an even number of bosons**: false, see `docs/conjectures/pseudogenerator_sequence.md`. arXiv:2110.08041: not computed |
| Halimeh, Zhao, Hauke, Knolle, arXiv:2111.02427 | The lifetime of localization under the alternating sequence is "at least quadratic" in `V` | Thermodynamic question |
| Halimeh, Hauke, arXiv:2001.00024 | Under `V Σ G_j²` the violation is of the order `(λ/V)²` for infinite times | Follows for all times from the conservation of energy per site, as `LGT.TruncatedU1.penalty`, with the power `1/V` |
| Halimeh, Kasper, Hauke, arXiv:2009.07848; arXiv:2010.00009 | Crossover of the violation from `γ t` to `λ² t²` | Short-time perturbation theory, derived there |
| arXiv:2404.16454, arXiv:2405.18504, arXiv:2510.12800, arXiv:2403.14656 | Dissipative correction, a Zeno transition under monitoring, slow growth in a classical limit, protection against `1/f` noise | No precise statement within reach of the present lemmas |

## Staircase prethermalization

The results are in `docs/conjectures/staircase_prethermalization.md`.

## Stark gauge protection (arXiv:2203.01338v3)

Proposal 1 is proved in Lean; see `docs/conjectures/stark_protection.md`. Proposal 2 stays on paper.

Line numbers refer to `main.tex`. The source protects the `U(1)` quantum link model by
`V Σ_j j (-1)^j G_j` and the `ℤ₂` theory by `V Σ_j j (W_j - 1)` with pseudogenerators `W_j`. It computes
rings with `L = 4` by exact diagonalization and `L = 8` by Krylov methods.

Claims: "the gauge symmetry itself is stabilized up to all accessible times" (line 83); in the
`U(1)` model the projector onto a gauge sector stays "very close to its initial value up to all
accessible evolution times in ED" (line 164); in the `ℤ₂` theory a large `V` "induces an effective model
with an enhanced local symmetry" (line 257); the performance improves with the size (line 264).

The proposals follow as they were made. All numbers below are numerical, with the couplings of the source where it gives them.

### Proposal 1: the `ℤ₂` theory, a mobile dipole of violations

- A pair `W_j = 3`, `W_{j+1} = -1` has the protection energy `2 V j - 2 V (j + 1) = -2 V` at every `j`.
  So the Stark term does not fix its position, and the shift `(1, -2, 1)` of the violations moves it
  by one site in second order in `λ`, at the rate `λ² / V`.
- The move flips one link and costs the energy `2 h`, so a resonance needs a compensation. Example
  for `L ≥ 6` sites and two bosons, on rings and open chains: bosons at the sites `2` and `6`, links
  such that `W = (-1, 3, -1, 1, 1, 3, 1, …)`. This product state is an eigenvector of the part that
  commutes with the protection. Its partner has the first boson in the state of middle energy on the
  sites `3, 4, 5`, with `W = (1, -1, 1, 1, 1, 3, 1, …)`. Checked for `L = 6, 7` with random `J`, `h`, `λ`:
  same energy, nonzero coupling. For the ring with `L = 4` one boson suffices, with
  `W = (-1, 3, -1, 1)` and the partner on the sites `3, 4, 1`.
- Ring, `λ = 0.5`, `h = 0.54`: the time-averaged probability to leave the sector of the
  pseudogenerators, for the worst product state, is `0.51` (`L = 4`, one boson), `0.58` (`L = 4`, two
  bosons) and `0.64` (`L = 6`, two bosons) at `V = 300`, and does not decrease with `V`. The time is of
  the order `V / λ²`.
- **Not affected**: the target sector `G_j = 1`, where the violation is of the order `1 / V²` for
  `L = 3, 4`. The localization survives too: for the initial state of the source at `L = 4` the
  imbalance at infinite time is `0.34`-`0.37` instead of `0.40`, against `0.07` without errors and
  protection. At `V = 10` and `L = 4`, one boson, the loss is only `0.19`.
- Idea of a proof: the theorem on resonances of second order
  (`ManyBody.exists_le_norm_transition`), as for the noncompliant sequence. The two eigenvectors
  involve three sites and frozen surroundings, so that one computation gives all `L ≥ 6`.

### Proposal 2: the `U(1)` ring with four sites, an exact symmetry

- `Q = Σ_j (-1)^j n_j` is conserved by `H₀`, by the error and by the protection. For `L = 4` the
  reflection `R` that exchanges the sites `1, 2` and the sites `3, 4` changes the protection by a
  multiple of `Q`. So for `Q = 0` it commutes with the full Hamiltonian, for every `V`, `J`, `μ` and `λ`
  (checked with random parameters: the commutator is zero). It maps the gauge sector
  `(e₁, e₂, e₃, e₄)`, `e_j = n_j + s_{j-1,j} + s_{j,j+1}`, to `(e₂, e₁, e₄, e₃)`.
- Hence a state in a sector that `R` moves is found there with probability `1/2` only, on average
  over infinite time, unless levels that are even and odd under `R` coincide and are coupled. Numerically
  this is so for `22` of the `134` sectors at `V = 10` and `λ = 0.5`, also from product states.
- The time grows as `V³ / λ²`: the splitting is `6.4e-7` at `V = 10`, `λ = 0.5`, so about `5·10⁶ / J`. The
  statement concerns infinite times, not the times that the source reaches.
- The initial state of the source is invariant under `R`, and so cannot show the effect. The
  neutral sectors with all `e_j` equal are not affected. For `L = 6` no such loss is found at `Q = 0`.
- Idea of a proof: `P_g - P_{Rg}` is odd under `R`, so that `ManyBody.exists_norm_mean_flow_le` gives
  the time average, under a condition on matrix elements between levels of equal energy.

### Looked at and not pursued

- arXiv:2106.09032, single-body protection in a `U(2)` theory: "up to all accessible evolution times"
  for a special error (line 316), but the source itself says that it cannot guarantee this in
  general (line 360). Not computed.
- arXiv:2211.01380, `U(1)` theory in `2 + 1` dimensions with an emergent linear protection: read by
  keyword. It gives perturbation theory and a numerical benchmark, and no sentence about indefinite
  times was found.
