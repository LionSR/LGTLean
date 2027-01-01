# An area law for compact QED with a power of `log L`

**Superseded if the plan in `area_law_2d.md` succeeds.** With a cutoff that grows with the distance from
the region (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`) the size `L` of the lattice does not
enter, and the logarithm is expected to be absorbed. This note remains for the dependence of the
constants on the cutoff.

**Status: a plan of proof on paper, not a theorem.** No statement below is proved in Lean unless a
declaration is named; the section on the cutoff is. The uniform gap is a hypothesis throughout.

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
| Initial bound `r^(1 + e₀)`, `initialPaddingScale` | exponential in `q^(2v) J / Δ` | **bad**, replaced by `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow`, where `e₀` is free of `q` and `J_on` |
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

This part is proved in Lean, with the gap as a hypothesis
(`LGTLean/Examples/CompactQEDCutoff.lean`, `CompactQEDCutoffEntropy.lean`). `Ω` is the ground state
among the states without static charges, with a gap `Δ` among these states, at any `g ≠ 0`. The
lattice has `|E|` links and `|P|` plaquettes, at most `n` at a link. For `0 < δ ≤ 1` let `Y` be at
least `e`, `64 n² / g⁸` and `log (2 √(8|E|) (1 + 2|P| / (g² Δ)) / δ)`.

* **Size.** Every `M ≥ 4 Y / log Y` is enough for the statements below. On the `L × L` lattice and for
  `δ = L^(-k)` it suffices that `Y ≥ log (8 (1 + 2 / (g² Δ))) + (k + 3) log L`, besides the two lower
  bounds that do not depend on `L`. So `M` is of order `log L / log log L`.
* **Ground state.** The Hamiltonian cut to `|l_e| ≤ M`, on the states without static charges, has a
  unique ground state `Φ`, a gap of at least `Δ / 2`, and `‖Ω - Φ‖ ≤ δ`
  (`LGT.CompactQED.exists_isGapped_neutralMatrix`, `exists_isGapped_neutralMatrix_square`). No
  penalty is needed here. On all fluxes, which is the tensor product of the spaces of the links, the
  same holds with the diagonal penalty of `LGT.CompactQED.isGappedGroundState_penalized`.
* **Transfer of the entropy.** For a set `B` of links and all heights `M'_e ≥ M`, the entropy of the
  normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from that of `Φ` by at most
  `500 √δ (1 + |B| log (2 M + 3))` (`exists_abs_regionEntropy_heightState_sub_le`, and
  `…_penalized` on all fluxes). The bound does not depend on `M'`. As `|B| ≤ 2 L²`, the error is at
  most of order `L^(2 - k/2) log M`, a negative power of `L` for `k > 4`.

The step that was only sketched before, the part of `Ω` outside the cutoff, needs no separate
estimate. The continuity bound is applied to the windows `M + j` and `M + j + 1`. The error of a step
is `exp (-j / 8)` times a logarithm of the dimension that grows linearly in `j`, and the sum over `j`
is finite.

The entropy of `Ω` itself is defined as the supremum of the weighted entropies of its finite sections
(`LGT.SiteEntropy.entanglementEntropy`). For a Schmidt decomposition `Ω = Σ √p_i u_i ⊗ v_i` it is `-Σ p_i log p_i`
(`LGT.SiteEntropy.entanglementEntropy_eq_tsum`), and it is the limit of the entropies of the restrictions as all heights
tend to infinity (`LGT.CompactQED.tendsto_regionEntropy_heightState`).

The order `log L / log log L` is not new. arXiv:2611.14188 (`setup.tex`, line 84) has it for the
states of a low-energy window on the three-dimensional periodic lattice, and arXiv:2110.06942
(`main_quantum.tex`, lines 440–456) bounds the tails of an eigenstate isolated by a gap in a class of
models. That a truncation keeps the ground state and the gap is known as well, in one
dimension in arXiv:2203.16012 (`TEXT_prlsuppl.tex`, `thm:robustness`, lines 393–445). The same paper
notes (`TEXT_main.tex`, line 103) that Fannes' inequality spoils an area law for a fixed cutoff. Here
the cutoff grows with `L` and the error is a power of `1/L`, which is enough for a law with a power of
`log L` but not for one without. Two searches found no statement on the entropy of this form; that is
not a claim that there is none.

## What is missing

1. The repaired depth bound, carried through `RepairTotalMarkPrefixCount`,
   `RepairNonprimaryRetainedCount` and `TwoFamilyAssembly`.
2. The bootstrap and the collar estimate for one state.
3. Bounds of all thresholds by explicit powers of `log q`, `J` and `1/Δ`. The table is a reading of the
   definitions; one missed exponential would break the argument.

The strict area law, without the logarithm, needs in addition the later steps for a Hamiltonian that
depends on the scale and for a number of constraints at a site that grows like a power of the logarithm of
the scale. The positive constraints themselves no longer lose the norm of the on-site terms
(`LGT.ProductTerms.exists_positiveConstraints_onsite`); see `area_law_2d.md`.
