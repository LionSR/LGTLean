# Topological order of the ℤ₂ gauge theory up to the critical point

Status: **proved in Lean**, for the gauge theory (`LGT.Z2.exists_sharp_topologicalOrder`) and for the toric code in a field on the space of all states (`LGT.Z2.exists_toricCodeOrder_iff`). It uses the finite criterion and the critical value `l` of `LGT.GroupElement.exists_sharp_zeroTemperature_transition` (`z2_quantum_transition.md`). The sections below are the argument on paper; section 7 lists the Lean statements and where they differ.

## 1. Setting and claim

`H = a Σ_e (1 - X_e) - b Σ_p Z_p`, `a, b > 0`, `b = 2|β|`, with the Gauss law, on the torus `(ℤ/L)²`. The parity of the electric flux through the two cycles is conserved. This gives four sectors `h`; `h = 0` is the one without flux. `E_h` is the lowest energy of a sector.

**Claim.** For every `a < l |β|` there are `C, c, g > 0` and `L₀` such that for `L ≥ L₀`

1. `0 ≤ E_h - E_0 ≤ C L e^{-cL}` for the four sectors;
2. all other energies are at least `E_0 + g`.

**Corollary (toric code in a field along one axis).** `H' = H - J Σ_v A_v`, `J > 0`, `A_v` the product of the `X_e` at `v`, on the full space of the links. The `A_v` commute with `H`. For every nonempty set of charges `α` allowed by the global constraint the lowest energy of `H` is at least `E_0`, and `H' - H` is at least `4J` higher than without charges. For sufficiently large `L`, `H'` has exactly four levels counted with multiplicity below `E_0 - J L² + min(g, 4J)`, and these are exponentially close.

**Extension.** Put `J_* = (a/8)(a/(a+4b))³`. On every torus with `L ≥ 2`, each specified negative star costs at least `2(J+J_*)` relative to the physical ground level, provided `J ≥ -J_*`. A single negative star is impossible. The same proof gives the Gauss law for every eigenvector less than `4(J+J_*)` above the physical ground level. Thus for `J > -J_*` the four-level statement with its star and winding labels holds on the full space if and only if `a < l |β|`. For the converse, restrict the four states and the gap to the physical subspace. This does not locate the first charge transition as `J` decreases.

**What is not claimed.** That the four levels split for `a > l |β|`. This was open when the note was written. It is now proved for even `L`: the sectors with a flux have an energy of at least `E_0 + σL`, see `z2_phase_diagram.md`.

## 2. Notation

In the dual picture (section 2 of `z2_quantum_transition.md`) the sector `h` is the part of the Ising model with reversed signs on a seam for `h` that is even under the flip of all spins. Let `Z^{h,±}(u)` be the partition function at the inverse temperature `u`, periodic or antiperiodic in time. Then

`Z_h(u) = ½ (Z^{h,+}(u) + Z^{h,-}(u)) ≤ Z^{0,+}(u)`,

because reversed signs lower the partition function (`LGT.Ising.sum_signed_coupledWeight_le`). `Z^{0,+}` is the trace of the untwisted model on its **full** space, without the restriction to even states. It is enough to bound this one trace, so the antiperiodic part needs no separate argument.

The finite criterion holds at every `a < l |β|`: if it failed at such an `a`, there would be linear confinement at slightly larger couplings, still below `l |β|`, where the energy is bounded.

## 3. The splitting

`E_h ≥ E_0` follows from `Z_h ≤ Z^{0,+}` for `u → ∞`, since the lowest state of the untwisted model is positive, hence even.

For the upper bound take the ratio `Z^{h,+}/Z^{0,+}` as in section 3 of `z2_quantum_transition.md`. The seam now closes around the torus. For a link `β` of the seam let `B_β` be a square of side less than `L` around it, at all times. In `B_β` the signs are trivial, also for `h = (1,1)`, where `η` is a product of two step functions. So a bad event for `β` has a probability of at most `C ε e^{-cL}`. The seam has at most `2 L N` links, so

`Z^{h,+}(u) ≥ e^{-C L e^{-cL} u} Z^{0,+}(u)`, and `E_h - E_0 ≤ C L e^{-cL}`.

## 4. One trace

**Lemma.** For `a < l |β|` there are `C, c` with `Z^{0,+}(u) ≤ e^{δ(u)} e^{-u E_0}`, `δ(u) = C L² (1 + u) e^{-cu}`, for all `u ≥ 1` and large `L`.

*Proof.* Let `K` be the coupling in space for the time step `ε`, the coupling in time fixed. Compare a time circle with `N` steps and one with `n N` steps:

`g(K) = log Z_N(K) - (1/n) log Z_{nN}(K)`.

* At `K = 0` the sites are independent, and `g(0) = L² (log(1 + w^N) - (1/n) log(1 + w^{nN})) ≤ L² w^N`, `w = e^{-2bε}` for the lowest order in `ε`, so `w^N = e^{-2bu}`.
* `g'(K)` is the sum over the `2 L² N` links in space of the circle with `N` steps of `⟨s_p s_q⟩_N - ⟨s_p s_q⟩_{nN}`. By the inequality of Griffiths the first correlation is at most that with all spins `+1` on the time slice opposite to the link. The second is at least that in the window of `N` steps around the link, cut at its ends. Both live on the same graph, and their difference is `LGT.Ising.excess`.
* In random clusters this difference is at most the probability with the fixed spins that `p` is joined to the slice: given the set of vertices that are not joined, the model on it is free, and its correlations are at most those of the whole window without fixed spins (`LGT.Ising.sum_unforced_trivOn`).
* This probability is the mean of `s_p` with the fixed spins. It is a correlation of two spins if the slice is contracted to one vertex. The inequality of Simon and Lieb with the finite criterion gives at most `2^{-⌊u/(2(R+1))⌋}`, as in `LGT.Ising.pair_le_half_pow`; the sets that are used do not meet the slice.
* The correlations increase with `K`, so the criterion holds on `[0, K]` with the same constants. The integral over `K ≤ C a ε` with the `2 L² N` links gives `C a u L² e^{-cu}`.

For `n → ∞`, after `ε → 0`, `(1/n) log Z_{nN} → -u E_0`. ∎

## 5. The gap

Let `E'` be any energy other than the four `E_h`, in the sector `h`. By sections 3 and 4

`e^{-uE'} ≤ Z_h(u) - e^{-uE_h} ≤ e^{-uE_0} (e^{δ(u)} - 1 + u C L e^{-cL})`.

Take `u = k log L` with `k` large and fixed. The bracket is at most `L^{-1}` for `L ≥ L₀`. So `E' - E_0 ≥ (log L)/u = 1/k`. ∎

Only partition functions are used, no correlations in the twisted sectors. The constant `g` depends on the constants of the finite criterion, and nothing is said about its behaviour for `a → l |β|`.

## 6. Checks and literature

*Numbers.* For `L = 3` and `b = 1` the four sectors of the dual model were diagonalised (this checks the signs and conventions, not the claim). `E_h - E_0` for the sectors `(1,0)`, `(0,1)`, `(1,1)`, and the lowest other even energy above `E_0`:

| `a` | `(1,0)` | `(0,1)` | `(1,1)` | next |
|---|---|---|---|---|
| 0.05 | 0.00029 | 0.00029 | 0.00057 | 3.639 |
| 0.1 | 0.0024 | 0.0024 | 0.0047 | 3.271 |
| 0.2 | 0.024 | 0.024 | 0.044 | 2.540 |
| 0.5 | 1.021 | 1.021 | 1.412 | 2.292 |

*Literature.* For weak coupling the library has the degeneracy for every `ℤ_N`, uniformly in the volume, with explicit constants (`Examples/TorusTopologicalDegeneracy.lean`). The map of the toric code in such a field to the quantum Ising model is well known: S. Trebst, P. Werner, M. Troyer, K. Shtengel, C. Nayak, arXiv:cond-mat/0609048; A. Hamma, D. A. Lidar, arXiv:quant-ph/0607145 (titles checked, not read for this note). For weak local perturbations the stability of the four levels and of the gap is a theorem of S. Bravyi, M. B. Hastings and S. Michalakis, arXiv:1001.0344. The sharpness of the quantum Ising model is that of arXiv:0901.0328. The preprint arXiv:2612.38475 (December 2026) proves rapid mixing of a quantum Gibbs sampler for the quantum Ising model in its whole disordered phase; a search of its source found no statement on the gap of the Hamiltonian or on sectors. Three searches found no theorem on the four levels and the gap up to the critical point. This is no evidence that there is none; that exponential decay in imaginary time gives a gap is standard.

## 7. The Lean statements

* *Section 2.* The trace of the Ising model with signs is an exact limit of classical partition functions, with no factors that depend on the volume: `LGT.Ising.tendsto_twistedTrace` (`Examples/TwistedIsingTrace.lean`). The criterion below `l`: `LGT.GroupElement.hasFiniteCriterion_of_lt` (`Examples/IsingCriterionPhase.lean`).
* *Section 3.* `LGT.Ising.exp_mul_le_torusSeam` (`Examples/TorusSeam.lean`), with squares of the side `2d + 1`, `2(d + 1) ≤ L`.
* *Section 4.* The effect of a slice of fixed spins `LGT.Ising.plusMean_slice_le`, the correlations on two circles `LGT.Ising.mean_circle_le` (`Examples/BoundaryDecay.lean`), the partition functions `LGT.Ising.circleSum_pow_le` (`Examples/CircleTrace.lean`), the limit of small time steps `LGT.Ising.exists_twistedTrace_pow_le` (`Examples/IsingTraceBounds.lean`).
* *Section 5.* `LGT.TraceSpectrum.exists_time`, `LGT.TraceSpectrum.exists_top_of_trace_le` (`Net/TraceSpectrum.lean`), and for the four Ising models `LGT.Ising.exists_low_spectrum` (`Examples/IsingLowSpectrum.lean`). This holds on the full space of the spins. That the lowest state is even under the flip of all spins is the argument of Perron and Frobenius, `Matrix.IsHermitian.top_comp_eq` (`Net/SimpleTopEigenvalue.lean`).
* *The gauge theory.* The duality of the Hamiltonians sector by sector (`Examples/Z2Square/TorusDuality.lean`) and the change of basis `LGT.Z2.dualFourier_twistedDualHamiltonian` (`Examples/Z2Square/DualFourier.lean`) give `LGT.Z2.hasTopologicalOrder_of_criterion` (`Examples/Z2Square/TopologicalOrder.lean`).
* *The full space.* The original positive-`J` implication is `LGT.Z2.hasToricCodeOrder_of` (`Examples/Z2Square/ToricCodeField.lean`). The bound for a pair of stars is `LGT.Z2.physical_of_lt_starThreshold` (`Examples/Z2Square/ToricChargeEnergy.lean`). The equivalence, including `J = 0` and the enclosure `344/625 ≤ l ≤ 4/5`, is `LGT.Z2.exists_toricCodeOrder_iff` (`Examples/Z2Square/ToricCriticalPoint.lean`).

Two remarks on the form. The spectrum is described by four linearly independent eigenvectors and the statement that every eigenvector with an energy below `E_0 + g` is a combination of them. The static charges use `Multiplicative (ZMod 2)` and the four levels use `{±1}`. The correspondence of the Gauss laws and the lowest energies of a pair is in `LGT.Z2.chargeEquiv_mem_chargeSpace_iff` and `LGT.Z2.isLowestChargeEnergy_iff_pair` (`Examples/Z2Square/StaticCharges.lean`).

For `J > 0` and `a < l |β|`, four low levels persist in a sufficiently small field along a second axis by `LGT.Z2.exists_uniformTwoFieldOrder` (`Examples/Z2Square/TwoFieldOrder.lean`). The size of that interval can depend on the couplings.

Questions that remain include higher dimensions and the rate at which the gap closes as `a → l |β|`.
