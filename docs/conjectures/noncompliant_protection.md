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

For the initial state of the source itself, without particles and with alternating links, both
behaviours occur on a finite ring. If `μ ≠ 0` there is no resonance in any order on four sites, and the
violation is at most `C / V²` for all times, as in the numerics of the source. If `μ = 0`, it reaches a
constant at the time `s V / λ²` on ten sites.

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
| `L = 10`, `μ = 0`, `J ≠ 0`, initial state of the source: violation `≥ c` for `s V / (2 λ²) ≤ t ≤ s V / λ²`, `ε ≥ c / 2`; `s`, `c` absolute | `exists_le_gaugeViolation_sourceConfig` |
| `L = 4`, `J μ ≠ 0`, initial state of the source: violation `≤ C / V²` for all `t` and `V ≥ 1` | `exists_forall_gaugeViolation_le` |
| A criterion for a violation at times of order `V` from two eigenvectors of `H₀` and the component of the initial state | `exists_le_norm_amplitude_of_component` |
| Matrices: a sector whose spectrum is disjoint from the rest is left by `O(1 / V)` only, for all times | `ManyBody.exists_forall_norm_mulVec_exp_le` |
| General local terms: conservation for times of order `λ` if the first order conserves the charge | `ManyBody.norm_flow_sub_le_of_commute_average` |
| Matrices: conservation up to `C (1 / V + \|t\| / V^k)` if the effective generators of the orders `V⁰, …, V^{-(k-1)}` conserve the charge | `ManyBody.exists_norm_flow_sub_le_of_order` |
| Matrices: the evolution for times of order `V`, and transitions through a resonance of second order | `ManyBody.exists_norm_exp_sub_exp_le`, `ManyBody.exists_le_norm_transition` |

Files: `LGTLean/Models/QuantumLinkRing/`, every file,
`LGTLean/Net/Leakage/{SecondOrderResonance,ResonanceOrder,SeparatedSector}.lean`,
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

`python3 scripts/numerics/noncompliant_protection.py`, exact diagonalization, `J = a = 1`, `λ = 0.3`,
`V = 20, 40, 80`, times `t = s V / λ²`:

- `L = 6`, `μ = 0, 0.1, 0.5`: the violation of the resonant state depends on `s` only: `0.11` at
  `s = 1`, `0.75` at `s = 5`. It is the largest violation of all gauge-invariant states.
- `L = 6`, initial state of the source: at most `0.005` at `V = 20`, falling as `V` grows. This agrees
  with the numerics of the source.
- `L = 4`: the largest violation at fixed `s` falls as `V^{-2}`, which corresponds to a lifetime of
  order `V²`.

`python3 scripts/numerics/noncompliant_resonances.py`, exact degeneracies with a nonzero matrix element of
second order; the cases `L = 12, 14, 16` were computed separately:

- `S = 1/2`, `μ = 0.37`: only `L = 6` among `L = 4, 6, …, 16`. For `L = 8` the smallest detuning is
  `2 · 10⁻⁴`.
- `S = 1/2`, `μ = 0`: `L = 6, 10, 12, 16`, not `L = 4, 8, 14`. The initial state of the source has a
  component of the resonant energy for `L = 10` and `12`, not for `6` and `16`. The effect is small: the
  squared matrix elements are of the order `10⁻⁵`.
- `S = 1` and `3/2`, `L = 6`: resonant for `g = 0` and both values of `μ` tried, detuned for
  `g² a = 0.5`.
- The spectra that matter for the initial state of the source, in its symmetry sectors and for all gauge
  sectors with the same value of the protection, are disjoint for `L = 4, 6, 8, 10` at `μ = 0.1` and
  `0.5`, the values of the source and of arXiv:2007.00668. The distance falls from `10⁻¹` to `10⁻⁴`.
  So its violation should be `O(1 / V²)` for all times on these rings, with a threshold for `V` that
  grows with `L`. This was not proved for `L ≥ 6` (not in a script).

## Open

- The initial state of the source, and generic states, in the thermodynamic limit. The hop has the
  strength `λ²/V` and a continuum of final states, so that Fermi's golden rule suggests a lifetime of
  order `J V² / λ⁴`; not proved, not tested. Exact diagonalization in arXiv:2111.02427 suggests a
  timescale "at least quadratic" in `V` for disorder-free localization with the same protection.
- A violation bounded below for infinitely many `L`, or uniformly in `L`. The numerical data at `μ = 0`
  suggest a resonance for all even `L ≥ 6` with `L ≢ 2 (mod 6)`; for `L = 12` the charged eigenvector
  has large integer coefficients and no visible pattern. For generic `μ` no resonance of second order
  was found for `L ≥ 8`, so that the time may be longer than `V` there.
- Link spins `S > 1/2` (`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`): the bound `C (1 + |t|) / V`
  should extend; a violation is expected from the numerics on six sites for `g = 0`, and is not
  proved. For `g ≠ 0` no exact resonance is known.
- For `k ≥ 2` a bound for the times `V^k` that is uniform in the volume, and the converse: a charge
  that is not conserved in the order `V^{-k}` can still be conserved after averaging over the lower
  orders.
- The scaling in `λ`: the lower bound `V / C` of the lifetime does not show the factor `λ^{-2}`.

No later paper that settles the question was found by a web search (December 2026).
