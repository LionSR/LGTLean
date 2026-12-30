# Staircase prethermalization in the `ℤ₂` gauge theory

Halimeh and Hauke, arXiv:2004.07248v2 and arXiv:2004.07254v2, study a chain of `L` sites with
hard-core bosons and `ℤ₂` links, `H₀ + λ H₁` with a gauge-breaking error `H₁`. By exact
diagonalization and a Magnus expansion they find that the gauge violation has plateaus at the times
`λ^{-s}`, `s ≤ L/2`, and that full violation, the value `1`, is reached at `λ^{-L/2}`. Two questions:
why is the final value `1`, and is it always delayed until `λ^{-L/2}`?

## Proved in Lean

`LGTLean/Models/Z2Staircase/`, for all real couplings and coefficients of the error:

1. **The violations of a state and of its translate by one site add up to `2`** at all times, for
   every even `L` (`violation_add_violation_translation`). The translation commutes with `H₀` and
   `H₁` and exchanges the two eigenvalues of every `G_j`.
2. **The final plateau is full violation.** If no energy has eigenvectors with `n` bosons and the
   momenta `k` and `k + π`, the mean of the violation over `[0, T]` is `1 + O(1/T)` for every initial
   state with `n` bosons (`exists_abs_meanViolation_sub_one_le`). For `L ≡ 2 (mod 4)` it suffices that
   the only degeneracies are those between `k` and `-k`
   (`exists_abs_meanViolation_sub_one_le_of_mod_four`).
3. **Four sites: full violation at times of the order `1/λ`.** For `J_a, J_f ≠ 0` there is a state
   `ψ` with `G_j ψ = 0` for all `j` and `H₀ ψ = 0` whose violation at the time `s/λ` is
   `1 - cos(ω₀ s) cos(ω_π s) + O(λ (1 + s))` (`exists_abs_violation_sub_le`), with
   `ω₀² = 4 J_a² (c₃² - c₃ c₄ + c₄²) / (3 (J_a² + J_f²))` and
   `ω_π² = 4 ((c₁ + c₂) J_f - (c₃ - c₄) J_a)² / (3 (J_a² + J_f²))`.
   If `ω₀ ≠ ω_π`, the violation exceeds `1` by a constant at `t = π / ((ω₀ + ω_π) λ)`
   (`exists_one_add_le_violation`), and the mean over `[0, S/λ]` is `1 + O(1/S + λ (1 + S))`
   (`exists_abs_meanViolation_sub_one_le_four`).
4. **Four sites, the product state of the source.** Let `f = J_f / J_a`, `c₁ + c₂ = 0` and
   `c₃ = c₄ = c`. The violation of the staggered product state at the time `s/λ` is at least
   `p (1 - cos(ω s)) + q (1 - cos(ω' s)) - C λ (1 + s)` (`exists_le_violation_sourceState`), with
   `p = f² / (2 (1 + f²))`, `q = (1 - 2 f²)² / (4 (1 + 2 f⁴))`, `ω² = 4 c² / (3 (1 + f²))` and
   `ω'² = 8 c² f⁴ / ((1 + f²) (1 + 2 f⁴))`. For `f² ≥ 3`, `c ≠ 0` it is at least `1 + 1/25` at
   `s = 2π / (3 ω)`, for all small `λ` (`exists_le_violation_sourceState_of_le`). This is the
   violation at the time `t`, not its mean over the time.

Point 3 contradicts the sentence of arXiv:2004.07254 that the maximal violation is delayed to
`λ^{-L/2}` for every initial state with `G_j = 0`
(`docs/paper-gaps/hh20_staircase_initial_state.tex`). The state is a superposition of ten product
states. Point 4 is a product state, at parameters that the source did not compute. The numerical
results of the source, at `J_f / J_a = 0.54` and `c₃ ≠ c₄`, are not touched.

## Numerical only

Exact diagonalization with `J_a = 1`, `J_f = 0.54` and the error of the source at `χ = 1.84`.

- The condition of point 2 holds for `L = 6` with one boson (`λ = 0.3`) and three bosons
  (`λ = 0.3, 0.1`): every level is simple or a pair `k, -k`.
- Point 3: `ω₀ = 0.699`, `ω_π = 0.555`, and full violation is passed near `t = 2.5 / λ`. The law agrees
  with the exact evolution within `0.0004` for `λ = 0.01` and `s ≤ 20`
  (`scripts/numerics/staircase_four_sites.py`). The violation reaches `1.91`.
- `L = 4`: the levels with `k = ± π/2` are coupled by the violation, and the time average is below `1`
  for some gauge-invariant states, down to `0.85` at `λ = 0.3`. For the staggered product state of the
  source it is `1`.
- Product states in first order: the violation for `λ → 0` at `t = s/λ`, for `s ≤ 20000`, with the
  error of the source. Its mean over `s` is the weight of the resonant levels for `L = 4`, and is at
  most this weight in the cases computed for `L = 6`.
  - `L = 4`, staggered, `J_f / J_a = 0.54`: mean `0.54`, below `1` for `s ≤ 460`, maximum `1.04`.
    At `J_f / J_a = 2` it passes `1` at `s = 4.2`, and the maximum is `1.69`; the exact evolution at
    `λ = 0.03` passes `1` at the same `s`. For `0.7` the maximum is `0.99`.
  - `L = 6`, `J_f / J_a = 0.54`, six product states with three bosons: maximum between `0.08` and
    `0.30`. Only the energy zero is resonant, and the violation is at most twice its weight, so at
    most `0.67`. The picture of the source holds here with a clear margin.
  - `L = 6`, staggered: maximum `0.18` at the ratio `0.7`, `0.69` at `2`, `0.99` at `4`, `1.03` at `6`,
    `1.04` at `10`, `0.99` at `20`. The value `1` is passed only at `s` above `1000`; whether the
    supremum over all `s` exceeds `1` at the other ratios is not decided.
- `L = 6`, three bosons: gauge-invariant states of energy zero reach the violation `1` in first order
  at `t = 6.1 / λ`.
- `L = 10, 12`, at the fillings tried: no resonance of first order from the gauge-invariant sector.

## Open

- Whether states as in point 3 exist for infinitely many `L`. The numerical results for `L = 10, 12`
  suggest that they do not, in first order.
- For the product states of the source: whether the mean over the time stays below `1` until
  `λ^{-L/2}`; all numerical results agree with this. A bound below `1` for every `L ≥ 6` at the
  parameters of the source.
- The condition of point 2 for generic couplings, and the value of the final plateau for
  `L ≡ 0 (mod 4)`.
