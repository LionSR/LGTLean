# Candidates: real-time dynamics and error robustness

A search of about half an hour on 2026-12-25: three web searches and the TeX sources of 17 papers,
read by keyword, not in full. No arXiv number below occurred on another branch, except
2111.02427, which is cited in `noncompliant_protection.md`.

| Source | Claim supported by numerics or by a formal expansion | Remark |
|---|---|---|
| Halimeh, Hauke, arXiv:2004.07248 and arXiv:2004.07254 | **Chosen.** Staircase prethermalization in the `ℤ₂` theory: after a gauge-breaking error of strength `λ` the violation has plateaus at times `λ^{-s}`, `s ≤ L/2`; the last, at `λ^{-L/2}`, is full violation; "the maximal violation seems to always occur at the final timescale" | Exact diagonalization for `L = 4, 6, 8` and a Magnus expansion. See below |
| Lang, Hauke, Knolle, Grusdt, Halimeh, arXiv:2203.01338 | Stark gauge protection keeps disorder-free localization "up to all accessible times" | Same type of question as the noncompliant sequence; weights that do not depend on the volume allow resonances of a finite order. Not computed |
| Halimeh, Lang, Hauke, arXiv:2108.02203; arXiv:2110.08041 | Local pseudogenerators with noncompliant sequences protect up to all accessible times | As above |
| Halimeh, Zhao, Hauke, Knolle, arXiv:2111.02427 | The lifetime of localization under the alternating sequence is "at least quadratic" in `V` | Thermodynamic question |
| Halimeh, Hauke, arXiv:2001.00024 | Under `V Σ G_j²` the violation is of the order `(λ/V)²` for infinite times | Follows for all times from the conservation of energy per site, as `LGT.TruncatedU1.penalty`, with the power `1/V` |
| Halimeh, Kasper, Hauke, arXiv:2009.07848; arXiv:2010.00009 | Crossover of the violation from `γ t` to `λ² t²` | Short-time perturbation theory, derived there |
| arXiv:2404.16454, arXiv:2405.18504, arXiv:2510.12800, arXiv:2403.14656 | Dissipative correction, a Zeno transition under monitoring, slow growth in a classical limit, protection against `1/f` noise | No precise statement within reach of the present lemmas |

## Staircase prethermalization: first findings

Numerical, exact diagonalization, `J_a = 1`, `J_f = 0.54` and the error of the source:

- The translation by one site commutes with `H₀` and with the error, and exchanges the two eigenvalues of
  every `G_j`. So the violations of a state and of its translate add up to `2` at all times. If the only
  degeneracies are those between the momenta `k` and `-k` and `L ≡ 2 (mod 4)`, the violation has the
  time average `1` for every initial state.
- For `L = 4` the momenta `π/2` and `-π/2` are degenerate and are coupled by the violation. The time
  average is `1` for the initial state of the source, but it is below `1` for other gauge-invariant
  states, down to `0.85` at `λ = 0.3`.
- For `L = 4` a gauge-invariant state of energy zero has a violation above `1` at `t = 2.25 / λ`, and not
  only at `λ^{-L/2} = λ^{-2}`.
- For `L = 6, 8, 10, 12, 14, 16`, at the fillings tried, exact degeneracies between the gauge-invariant
  sector and sectors other than its translate occur mostly at the energy zero; for one boson and `L = 6`
  also at other energies. For `L = 10` and `12` none is found in first order in `λ`.
