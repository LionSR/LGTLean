# How long does the noncompliant sequence protect the gauge symmetry?

**Source.** Van Damme, Lang, Hauke, Halimeh, *Reliability of lattice gauge theories in the
thermodynamic limit*, arXiv:2104.07040v1, `dynamics.tex`. The faulty theory is
`H = H₀ + λ H₁ + V Σ_j c_j G_j`, with `H₀` of `eq:H0`, `G_j` of `eq:Gj`, the error `eq:error` and the
protection `eq:LinearProtection`.

**The open question.** On `c_j = (-1)^{j+1}`:

- Section `sec:lin`: "in Ref. [Halimeh2020e] it is demonstrated numerically for finite systems that
  for specific error terms even *noncompliant* sequences such as `c_j = (-1)^{j+1}` can still suppress
  the gauge violation `∝ λ²/V²` up to indefinite times", "albeit no analytic proof of a renormalized
  gauge theory up to a timescale exponential in `V` exists".
- Section `sec:timescale`: "gauge breakings to high order could become resonant and thus spoil the
  gauge symmetry at fractionally large times (although our numerical results suggest a very
  favorable behavior even in this case)".

The cited paper is arXiv:2007.00668 (its figure with the local error and the staggered sequence).

**Answer**, for link spin `1/2`: the lifetime, in the worst case over the initial states that satisfy
Gauss's law and over the volume, is of order `V`. It is at least of order `V` in every volume, and for
six sites it is at most `s V / λ²`. The resonance is already in second order, not in a high order, and
it occurs for the Hamiltonian and the error of the source, at all values of `J`, `a`, `μ`, `g`.

## Proved in Lean

All in namespace `LGT.QuantumLinkRing` unless stated. No `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`.

| Statement | Declaration |
|---|---|
| The protection is a uniform field, `Σ_j c_j G_j = -Σ_j q_j`, `G_j = (-1)^j q_j` | `protection_eq` |
| No resonance of first order; every error term costs `± 2 V` | `levelPart_errorLocal`, `diagonalReal_mul_raiseLocal_sub` |
| `L = 6`: the order `V⁻¹` of the effective Hamiltonian does not commute with `G_3` | `not_commute_effectiveOrder_one` |
| `L = 6`: a gauge-invariant and a charged eigenvector of `H₀` with one energy, for all parameters | `hamiltonian_mulVec_physVec`, `hamiltonian_mulVec_chargedVec` |
| `L = 6`: violation `≥ c` for `s V / (2 λ²) ≤ t ≤ s V / λ²`, mean violation `ε ≥ c / 2` at `s V / λ²`, for `V ≥ V₀`; `s`, `c` absolute | `exists_le_gaugeViolation` |
| The same for one of six product states, which one may depend on `V` and `t` | `exists_config_le_gaugeViolation` |
| No bound `δ(V) → 0` holds up to `T(V)` if `T(V) / V → ∞`, e.g. `T = e^{κ V}` | `not_protected` |
| Every `L`: `‖τ_t(G_k) - G_k‖` and `ε(t)` are at most `C (1 + \|t\|) / V`, with `C` independent of `L` | `exists_noncompliant_protection` |
| General local terms: conservation for times of order `λ` if the first order conserves the charge | `ManyBody.norm_flow_sub_le_of_commute_average` |
| Matrices: conservation up to `C (1 / V + \|t\| / V^k)` if the effective generators of the orders `V⁰, …, V^{-(k-1)}` conserve the charge | `ManyBody.exists_norm_flow_sub_le_of_order` |
| Matrices: the evolution for times of order `V`, and transitions through a resonance of second order | `ManyBody.exists_norm_exp_sub_exp_le`, `ManyBody.exists_le_norm_transition` |

Files: `LGTLean/Models/QuantumLinkRing/{Defs,NoncompliantResonance,NoncompliantProtection}.lean`,
`LGTLean/Net/Leakage/{SecondOrderResonance,ResonanceOrder}.lean`,
`LGTLean/Net/LocalSchriefferWolff/FirstOrderConservation.lean`.

The first item of the task, a counterexample for a general local error, is contained in the second:
the error of the source itself is a counterexample.

## On paper only

- The mechanism. In second order the pair creations on two links with a common site do not commute,
  and `(λ²/2V) [σ⁻_j σ⁻_{j+1}, σ⁺_{j+1} σ⁺_{j+2}] + h.c.` is, up to its sign, the correlated hop
  `(λ²/2V) (σ⁺_j σᶻ_{j+1} σ⁻_{j+2} + h.c.)`. It keeps `Σ_j q_j` and changes `q_j`, `q_{j+2}` by `± 1`. The
  link flips contribute diagonal terms only. Lean has the matrix element between the two states, not
  this formula.
- `L = 4`: from states that satisfy Gauss's law the two ways around the ring cancel in this order.
- The initial state of the source, without particles and with alternating links, does not see the
  resonance for `L = 6`: `H` commutes with the translations, this state has momenta `0` and `π`, and
  the resonant states have momenta `± 2π/3`.

## Numerical only

`python3 scripts/noncompliant_protection.py`, exact diagonalization, `J = a = 1`, `λ = 0.3`,
`V = 20, 40, 80`, times `t = s V / λ²`:

- `L = 6`, `μ = 0, 0.1, 0.5`: the violation of the resonant state depends on `s` only: `0.11` at
  `s = 1`, `0.75` at `s = 5`. It is the largest violation of all gauge-invariant states.
- `L = 6`, initial state of the source: at most `0.005` at `V = 20`, falling as `V` grows. This agrees
  with the numerics of the source.
- `L = 4`: the largest violation at fixed `s` falls as `V^{-2}`, which corresponds to a lifetime of
  order `V²`.
- `L = 8` (diagonalization of `H₀` in the sectors reached from Gauss's law in second order, not in the
  script): no exact degeneracy with a nonzero matrix element; the smallest detuning found is about
  `10⁻³ J`.

## Open

- The initial state of the source, and generic states, in the thermodynamic limit. The hop has the
  strength `λ²/V` and a continuum of final states, so that Fermi's golden rule suggests a lifetime of
  order `J V² / λ⁴`; not proved, not tested. Exact diagonalization in arXiv:2111.02427 suggests a
  timescale "at least quadratic" in `V` for disorder-free localization with the same protection.
- A violation bounded below for every large `L`, or uniformly in `L`.
- Link spins `S > 1/2` (`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`).
- For `k ≥ 2` a bound for the times `V^k` that is uniform in the volume, and the converse: a charge
  that is not conserved in the order `V^{-k}` can still be conserved after averaging over the lower
  orders.
- The scaling in `λ`: the lower bound `V / C` of the lifetime does not show the factor `λ^{-2}`.

No later paper that settles the question was found by a web search (December 2026).
