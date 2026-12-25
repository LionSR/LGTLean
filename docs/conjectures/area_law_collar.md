# The collar bound for compact QED without a cutoff

**Status.** The collar bound is proved in Lean for the ground state of compact QED, from the second bound of the scan
(`LGT.LocalCutoff.exists_sharpScanBound`) and `LGT.AreaLawInterface.collarBound_of_sharpScanBound`. The gap is a hypothesis.
The argument below is the one on paper that preceded the proof. It came from a reading of the formalized proof for spins
(`CollarEntropy/CollarInformation/` and `CollarEntropy/ChargePoints/` in TNLean): the files on the template, the final
information and the energy were read in full; of the lemmas on transport, selection and sharp comparison only the
statements were read.

## The statement

Notation of `area_law_bootstrap.md` and `area_law_amplification.md`; `ε = 10⁻⁵`. The constants, in order: `g`, `Δ`; the
penalty; `R = 2`, `J`, the constraints with `p = 1` and the constants of their tails; the clearance `D₀ > 14`
and `C_tpl ≥ 24` of the templates; `C_box`; then `C`, a function of `C_box`; the power `s` of the transfer; and
`N`, which does not depend on `L`, `Ω`, `A`, `T`.

**Statement (Col).** Assume `E(r) ≤ C_box r^(1 + 2·10⁻⁶)` for all `r ≥ 1`, with safe rectangles of
clearance 14. Then for `n ≥ N`, `(L, Ω) ∈ 𝒢(g, Δ)`, every set `A` of vertices, every template `T` of scales
`(n, s₀)`, `s₀ ≥ ⌊n^(1-ε)⌋`, separated from the boundary of `A` with `D₀`, with `A ∩ T` nonempty and `c ∈ T`, and all
heights `M' ≥ ⌈log (2 n + d(e, c))⌉`, the mutual information in `Ω^M'` of `A ∩ T` and the complement of its collar is at
most `C n^(1-ε)`.

This is `LGT.AreaLawInterface.CollarBound` for `Ω^M'`, and gives the hypothesis of (Amp) without logarithms. The
heights are those of the scale `2 n` because the regions of the scan reach the distance `n + n^(1-ε)` from `c`.

## Where the Hamiltonian enters

- *Before the scan:* the entropies of the template and of its enlargements, from `E(r)` alone
  (`template_source_entropy_bounds`).
- **(Scan):** one lemma, `CollarScan.sourceTarget_selected_actualCharge_sharp_energy_explicit`. From the bounds of
  the entropies it gives a nearby state and a tree of partitions with a sharp comparison of the entropies, with
  a defect of order `n^(-1/2000)`.
- *After the scan:* entropy identities, geometry and estimates of numbers, for any such tree, without the
  Hamiltonian. The statements have to allow sites of different dimensions.

So the part of the proof for spins that has to be proved again for the collar bound is (Scan).

## The uniform hypotheses and the margins

The logarithm of the dimension occurs for sites near the collar only, and the number of constraints for the
sites near `T` only. The norm of the terms enters through the constraints and the radius of the truncation.

| Estimate | Room for powers of `log n` |
|---|---|
| final bound: exponent `62497/62500 = 0.999952` against `1 - ε = 0.99999` | `n^(3.8·10⁻⁵)` |
| terms with the dimension, against the leading term | `n^(2·10⁻⁴)` |
| defect of the energy | `n^(3.9·10⁻⁴)` |
| histories, the smallest | `n^(5·10⁻⁷)` |

The smallest one needs `log n` of order `10⁸`.

## What is left for the strict area law

(R), (Scan) and (Amp), for sites of different dimensions, with the gap as a hypothesis. The bound of the
entropy of one vertex for `Ω^M'`, uniform in `M'`, is proved (`LGT.LocalCutoff.exists_configEntropy_le_rpow`). No other open input
is known. The proof for spins that these
statements generalize is complete in TNLean (`TNLean.PEPS.AreaLaw.uniformAreaLaw_closed`).
