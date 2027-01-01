# Local pseudogenerators with a noncompliant sequence

Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2, protect a `ℤ₂` gauge
theory by `V Σ_j c_j (W_j - 1)` with two-body operators `W_j` in place of the generators. For the
alternating sequence `c_j = (6 (-1)^j + 5) / 11` they conclude from exact diagonalization at `L = 6`
that a local error `λ H₁` gives a violation of the order `λ² / V²` over indefinite times, for generic
initial states. Question: is this true for all sizes and states?

## Proved in Lean

`LGTLean/Models/Z2Pseudogenerator/`. No: not for any `L ≥ 3` and any even number `N` of bosons with
`2 ≤ N < L`, for the Hamiltonian, the error and the sequence of the source. At half filling this
covers every `L` divisible by `4`.

- The protection does not see a configuration with `G₁ = G₃ = -1`. The superposition of all
  configurations of `N/2` neighbouring pairs, with alternating signs, is an eigenvector in the target
  sector for every `L` (`blockPart_mulVec_dimerVec`), and a state with `G₁ = G₃ = -1` and pairs from
  the fourth site on has the same eigenvalue (`blockPart_mulVec_violatedVec`), for all `h`.
- The coupling of second order is `-11 λ² κ / (480 V)` times the square of the norm of the violated
  state, with `κ = 44 α₃ (α₃ - α₄) - 5 (α₁ + α₂)² r` and `r` the ratio of the hopping amplitudes
  `J ∓ λ (α₁ - α₂) / 2` (`star_violatedVec_dotProduct_secondOrder`).
- If `λ`, both amplitudes and `κ` are not zero, there are `s, c > 0` such that for all large `V` the
  violation is at least `c` between the times `s V / 2` and `s V`, and its mean over `[0, s V]` is at
  least `c / 2` (`exists_le_violation`). For every large `V` a product state of the target sector with
  `N` bosons has a mean violation of at least a constant (`exists_le_meanViolation_product`).
- The assumptions hold for all small `λ ≠ 0` if `J ≠ 0` and `44 α₃ (α₃ - α₄) ≠ 5 (α₁ + α₂)²`
  (`exists_isResonant`).

**The constant can be small.** It depends on `L` and the parameters, and the proof uses short times
`s V` only. See `docs/paper-gaps/hhsahg21_pseudogenerator_sequence.tex`.

**Other weights work.** For the same Hamiltonian and error the violation of every state in the target
sector is at most `C (1 / V + |t| / V²)²` with the bounded periodic weights `1, -2, 3`
(`exists_violation_le_periodicWeight`), and at most `2 (C (V^{1/q} / V + |t| / V^k))²`, with `C`
independent of `L`, with the weights `5^{j mod P}`, `P ≥ q k + 1`
(`exists_violation_le_powerWeight`). The statements are side by side in
`docs/conjectures/stark_protection.md`.

## Numerical only

`scripts/numerics/pseudogenerator_sequence.py`, with `J = 1`, `h = 0.54` and the coefficients of the source at
`χ = 1.84`, for which `κ` is not zero.

- Largest violation for `t ≤ 200 V / λ²`, starting in the dimer state, in the effective model of
  second order at `λ = 0.03`, `V = 10⁵`:

  | `(L, N)` | (3,2) | (4,2) | (5,2) | (5,4) | (6,2) | (6,4) | (7,4) |
  |---|---|---|---|---|---|---|---|
  | violation | 1.3 | 0.34 | 1e-3 | 9e-8 | 5e-8 | 2e-7 | 0.57 |

  In the cases with a small value diagonal terms of the order `J² / V` separate the two energies.
- Average over infinite time at `λ = 0.1`, maximum over the states of the target sector, for
  `V = 100` and `1000` alike: `0.66` for `L = 3`, `N = 2` (`0.36` for a product state), and `0.25` for
  `L = 4`, `N = 2` (`0.10` for a product state).
- `L = 6`, three bosons, the case of the source: it decreases from at most `9e-6` at `V = 100` to
  `2e-8` at `V = 1000`, for all states. The conclusion of the source holds here. The theorem
  does not apply, because the number of bosons is odd.

## Open

- An odd number of bosons.
- A lower bound for the violation that is uniform in `L`, for a sequence of sizes.
- The two-dimensional example of the source.
