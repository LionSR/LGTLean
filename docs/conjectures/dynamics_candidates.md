# Candidates: real-time dynamics and error robustness

A search of about half an hour on 2026-12-25: three web searches and the TeX sources of 17 papers,
read by keyword, not in full. No arXiv number below occurred on another branch, except
2111.02427, which is cited in `noncompliant_protection.md`.

| Source | Claim supported by numerics or by a formal expansion | Remark |
|---|---|---|
| Halimeh, Hauke, arXiv:2004.07248 and arXiv:2004.07254 | **Chosen.** Staircase prethermalization in the `ℤ₂` theory: after a gauge-breaking error of strength `λ` the violation has plateaus at times `λ^{-s}`, `s ≤ L/2`; the last, at `λ^{-L/2}`, is full violation; "the maximal violation seems to always occur at the final timescale" | Exact diagonalization for `L = 4, 6, 8` and a Magnus expansion. See below |
| Lang, Hauke, Knolle, Grusdt, Halimeh, arXiv:2203.01338 | Stark gauge protection keeps disorder-free localization "up to all accessible times" | Same type of question as the noncompliant sequence; weights that do not depend on the volume allow resonances of a finite order. Not computed |
| Halimeh, Homeier, Schweizer, Aidelsburger, Hauke, Grusdt, arXiv:2108.02203; Van Damme et al., arXiv:2110.08041 | Local pseudogenerators with noncompliant sequences protect up to all accessible times | arXiv:2108.02203 is **settled for an even number of bosons**: false, see `docs/conjectures/pseudogenerator_sequence.md`. arXiv:2110.08041: not computed |
| Halimeh, Zhao, Hauke, Knolle, arXiv:2111.02427 | The lifetime of localization under the alternating sequence is "at least quadratic" in `V` | Thermodynamic question |
| Halimeh, Hauke, arXiv:2001.00024 | Under `V Σ G_j²` the violation is of the order `(λ/V)²` for infinite times | Follows for all times from the conservation of energy per site, as `LGT.TruncatedU1.penalty`, with the power `1/V` |
| Halimeh, Kasper, Hauke, arXiv:2009.07848; arXiv:2010.00009 | Crossover of the violation from `γ t` to `λ² t²` | Short-time perturbation theory, derived there |
| arXiv:2404.16454, arXiv:2405.18504, arXiv:2510.12800, arXiv:2403.14656 | Dissipative correction, a Zeno transition under monitoring, slow growth in a classical limit, protection against `1/f` noise | No precise statement within reach of the present lemmas |

## Staircase prethermalization

The results are in `docs/conjectures/staircase_prethermalization.md`.
