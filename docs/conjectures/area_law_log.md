# An area law for compact QED with a power of `log L`

**Status: a plan of proof on paper, not a theorem.** No statement below is proved in Lean unless a
declaration is named. The uniform gap is a hypothesis throughout.

**Expected statement.** Compact QED on the open `L × L` lattice, on all integer fluxes, at a
coupling `g ≠ 0`. If the ground state among the states without static charges has a gap of at least
`Δ > 0` among these states, for every `L`, then `S(A) ≤ C (log L)^c |∂A|` for every region `A`, with
`C` and `c` depending on `g` and `Δ` only.

The exponent `c` that the proof gives is fixed but extremely large. The gap is known here only at
strong coupling, where the area law without the logarithm is proved
(`LGTLean/Examples/StrongCouplingAreaLawUntruncated.lean`). What the statement would add is that a
gap is enough, at any coupling.

## Idea

Cut the fluxes at `M ≈ log L / log log L`. The spins on the links then have
`q = 2M + 1` levels and on-site terms of norm `J_on ≈ g² M²`, both at most a power of `log L`. The
area law for spins (OpenAI, *A two-dimensional area law from a global spectral gap*, September 24,
2026; `TNLean.PEPS.AreaLaw.uniformAreaLaw`) gives a constant that depends on `q` and on the norm `J`
of the terms. It suffices that this constant is polynomial in `log q`, `J_on` and `1/Δ`.

## The constant of the area law for spins

As formalized it is not polynomial, for two reasons. The other rows were read off the definitions
and are not proved in Lean as statements about growth.

| Step | Dependence on `q`, `J` | |
|---|---|---|
| Initial bound `r^(1 + e₀)`, `initialPaddingScale` | exponential in `q^(2v) J / Δ` | **bad**, replaced by `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow` (branch `claude/area-law-no-cutoff`), where `e₀` is free of `q` and `J_on` |
| Positive constraints, velocity, truncation radius | fixed powers of `J`, `1/Δ` | |
| Cuts and tails | `log² q` | |
| Bootstrap, collar, amplification | fixed powers of the constant before, `log q`, `J`, `1/Δ`; the number of rounds depends on `e₀` only | |
| Two families of regions, `twoFamilyDecompositionConstant` | through the stopping scale `S_*`, a power of the constants before: `G` is a power of `log S_*` (`iterateGenerationCountConstant`), and then `G 2^G` enters (`repairDescendantCountConstant`) | **bad**: not polynomial in `S_*` |

**Repair of the last step.** `iterateDepthConstant ρ S_*` contains `|log log S_*|` because it bounds
the depth for every stopping scale. The iteration stops at `S_*`, and
`log d^[m] S ≤ ρ^m log S` (`TNLean.PEPS.AreaLaw.log_repairHalfSide_iterate_le`). So for `S_* ≥ e` the
depth is at most `log log S / (-log ρ)`, without `S_*`. Then `S_*` enters `twoFamilyConstant` only
through `(2 S_* + 1)²` and `2^(k₀)`, which are powers. The change belongs in TNLean and improves the
constant of the known theorem as well.

## The class of Hamiltonians

The safe-box entropy `TNLean.PEPS.AreaLaw.boxEntropy` is a supremum over all Hamiltonians with terms of
norm at most `J`, while the new initial bound needs the product form of the terms. This is not an
obstacle. Every use of the supremum in the later steps is through `regionEntropy_le_boxEntropy`, for
the Hamiltonian and the state of the theorem being proved; only the region and the rectangle vary.
The supremum can be taken for one state, as in `LGT.SubvolumeLaw.boxSup`. The statements to repeat are
those of `CollarEntropy/BoxExponent/{PhysicalBoxBootstrap,BootstrapRoundBound}`,
`CollarEntropy/CollarInformation/{TemplateSourceEntropy,TemplateFinalInformation,PhysicalCollarInformation}`
and `AreaLawExplicitConstant`.

## The cutoff

Let `η²` be the weight of `Ω` outside `|l_e| < M`.

* A penalty for charges makes `Ω` the ground state on all fluxes with the gap `Δ`
  (`LGT.CompactQED.isGappedGroundState_penalized`, same branch). It is diagonal.
* The cut Hamiltonian keeps the gap `Δ / 2` if `η ≤ 1/2` and `4 τ η ≤ Δ`, where `τ` bounds the
  magnetic term (`LGT.FluxTail.exists_isGapped_boxMatrix`). As `τ` is of order `L² / g²`,
  `η ≲ Δ g² / L²` is enough.
* For one link the weight of `|l_e| ≥ 2 Λ₀` is at most `8 exp(-4 Λ₀ arsinh(g² Λ₀ / 8))`, uniformly in `L`
  (`LGT.CompactQED.tsum_flux_tail_le` with two plaquettes at a link). Static charges do not lower the
  lowest energy (`LGT.StrongCoupling.minMaxValue_fluxSector_zero_eq_leastEnergy`), so this applies to `Ω`.
* The sum over about `2 L²` links gives `2 M log M ≥ (6 + o(1)) log L`, that is
  `M ≈ 3 log L / log log L` for fixed `g` and `Δ`.
* **Transfer to `Ω`, the least checked step.** The ground state `Φ` of the cut Hamiltonian satisfies
  `‖Ω - Φ‖ ≤ 2 η (1 + 2 τ / Δ)`, of order `L² η / (g² Δ)`. With a larger constant in `M` this is a high
  inverse power of `L`, and the continuity of the entropy (Fannes and Audenaert) in dimension
  `(2M + 1)^{O(L²)}` gives a small error. The part of `Ω` outside the cutoff needs its own estimate from
  the tails of the links, which is only sketched.

## What is missing

1. The repaired depth bound, carried through `RepairTotalMarkPrefixCount`,
   `RepairNonprimaryRetainedCount` and `TwoFamilyAssembly`.
2. The bootstrap and the collar estimate for one state.
3. Bounds of all thresholds by explicit powers of `log q`, `J` and `1/Δ`. The table is a reading of the
   definitions; one missed exponential would break the argument.
4. The transfer to `Ω`.

The strict area law, without the logarithm, needs more: positive constraints that do not lose the
norm of the on-site terms (`area_law_2d.md`).
