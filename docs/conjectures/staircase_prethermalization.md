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

Point 3 contradicts the sentence of arXiv:2004.07254 that the maximal violation is delayed to
`λ^{-L/2}` for every initial state with `G_j = 0`
(`docs/paper-gaps/hh20_staircase_initial_state.tex`). The state is a superposition of ten product
states; the numerical results of the source for product states are not touched.

## Numerical only

Exact diagonalization with `J_a = 1`, `J_f = 0.54` and the error of the source at `χ = 1.84`.

- The condition of point 2 holds for `L = 6` with one boson (`λ = 0.3`) and three bosons
  (`λ = 0.3, 0.1`): every level is simple or a pair `k, -k`.
- Point 3: `ω₀ = 0.699`, `ω_π = 0.555`, and full violation is passed near `t = 2.5 / λ`. The law agrees
  with the exact evolution within `0.0004` for `λ = 0.01` and `s ≤ 20`
  (`scripts/staircase_four_sites.py`). The violation reaches `1.91`.
- `L = 4`: the levels with `k = ± π/2` are coupled by the violation, and the time average is below `1`
  for some gauge-invariant states, down to `0.85` at `λ = 0.3`. For the staggered product state of the
  source it is `1`.
- `L = 4`, the staggered product state: the first-order part of the violation, for `λ → 0` at
  `t = s/λ`, has the time average `0.52` and reaches `0.98` for `s ≤ 60`.
- `L = 6`, three bosons: gauge-invariant states of energy zero reach the violation `1` in first order
  at `t = 6.1 / λ`.
- `L = 10, 12`, at the fillings tried: no resonance of first order from the gauge-invariant sector.

## Open

- Whether states as in point 3 exist for infinitely many `L`. The numerical results for `L = 10, 12`
  suggest that they do not, in first order.
- A proof that the final plateau of the product states of the source is reached no earlier than at
  `λ^{-L/2}`, or a counterexample.
- The condition of point 2 for generic couplings, and the value of the final plateau for
  `L ≡ 0 (mod 4)`.
