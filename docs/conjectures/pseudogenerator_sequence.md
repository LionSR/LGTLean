# Local pseudogenerators with a noncompliant sequence

Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2, protect a `ℤ₂` gauge
theory by `V Σ_j c_j (W_j - 1)` with two-body operators `W_j` in place of the generators. For the
alternating sequence `c_j = (6 (-1)^j + 5) / 11` they conclude from exact diagonalization at `L = 6`
that a local error `λ H₁` gives a violation of the order `λ² / V²` over indefinite times, for generic
initial states. Question: is this true for all sizes and states?

## Proved in Lean

`LGTLean/Models/Z2Pseudogenerator/`. No, not for `L = 3` with two bosons, for the Hamiltonian, the
error and the sequence of the source:

- The protection does not see a configuration with `G₁ = G₃ = -1`. One state in the target sector has
  the same energy, for all `J`, `h`, `λ` and `α_j`, and the coupling of second order is
  `11 λ² κ / (480 V)` with an explicit `κ` (`star_violated_dotProduct_secondOrder`).
- If `λ κ ≠ 0`, there are `s, c > 0` such that for all large `V` the violation is at least `c` between
  the times `s V / 2` and `s V`, and its mean over `[0, s V]` is at least `c / 2`
  (`exists_le_violation`).
- For every large `V` one of two product states with bosons on neighbouring sites has a mean violation
  of at least a constant at the time `s V` (`exists_le_meanViolation_product`).

The constants may depend on the parameters. For `J ≠ 0` and
`44 α₃ (α₃ - α₄) ≠ 5 (α₁ + α₂)²` the constant `κ` is not zero for small `λ`; this holds for the
coefficients of the source at `χ = 1.84`, by a numerical evaluation. See
`docs/paper-gaps/hhsahg21_pseudogenerator_sequence.tex`.

## Numerical only

`scripts/pseudogenerator_sequence.py`, with `J = 1`, `h = 0.54` and the coefficients of the source.

- `L = 3`, two bosons: the violation reaches `1.32` (`λ = 0.1`) and `1.33` (`λ = 0.03`), of a possible
  `4/3` for this transition, at `t = 10.1 V / λ²`, for `V = 100` and `1000`.
- Average over infinite time at `λ = 0.1`, maximum over the states of the target sector, for
  `V = 100` and `1000` alike: `0.66` for `L = 3` (`0.36` for a product state), and `0.25` for `L = 4`
  with two bosons, which is half filling (`0.10` for a product state).
- For two bosons it is `7e-4` for `L = 5` and `4e-6` for `L = 6`, and does not decrease from `V = 100` to
  `1000` either.
- `L = 6`, three bosons, the case of the source: it decreases from at most `9e-6` at `V = 100` to
  `2e-8` at `V = 1000`, for all states. The conclusion of the source holds here.

## Open

- `L = 4`, a proof.
- Whether the violation tends to zero with `V` at half filling for every `L ≥ 6`.
- The two-dimensional example of the source.
