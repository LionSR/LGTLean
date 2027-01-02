# Quark matter in `SU(N)` at strong coupling: the onset and the first densities

Status: section 1 is proved in Lean, and section 2 up to an error proportional to the volume (`LGTLean/Examples/BaryonOnset.lean`, `QuarkMatterDensity.lean`, `BaryonOnsetSecondOrder.lean`). The
staircase of densities of section 4 is proved in Lean for `N ≥ 3`, every `d` and `4d | L` (`LGT.YangMills.exists_quark_matter_phases` in `LGTLean/Examples/QuarkMatterPhases.lean`), with the
restrictions listed in section 5. Section 6 gives the one-dimensional crystal, the [local charge of a wall](#local-charge-of-a-wall) and the crossing of the two bands on a ring. The fourth-order term of `μ_c` remains open.

Setting: `SU(N)`, one colour multiplet of quarks per vertex, `H = a Σ E² + Σ m_x ψ†ψ +` plaquettes `+` hopping, `m_x = ± M` staggered, all couplings at
most `θ`, `σ = a C_F`, `D = 2M + σ`, chemical potential `μ`, torus of side `L`, dimension `d`. `A` is the sublattice with `m = +M` (empty at `μ = 0`), `B`
that with `m = -M` (filled). `n₀ = N |V|/2`.

## 1. In Lean: the onset is within `O(θ)` of `M`

With `δ = 160 e N d θ < M`, `δ ≤ σ`: `E(N₀) ≥ E₀ + (M - δ)|N₀ - n₀|` for every quark number, `E(N|V|) ≤ E₀ + (M + δ) n₀`, a unique gapped ground state for
`|μ| ≤ M - δ` and for `μ ≥ M + δ`. A chemical potential is a shift of the masses, `H(m) - μ𝒩 = H(m - μ)`. The interval `|μ - M| < δ` is not covered.

For `|μ| < M - δ` the number `n₀` is the only minimum of `E(N₀) - μN₀`, so the density is exactly `N/2` per vertex, and for `μ > M + δ` it is exactly `N` (`quarkEnergy_half_lt`, `quarkEnergy_filled_lt`).
For `B` baryons above half filling, `N B (M - δ) ≤ E(B) - E₀` for every `B` and `L`, and for `B = |V|/2` also `E(B) - E₀ ≤ N B (M + δ)` (`mul_le_baryonEnergy_sub`, `baryonEnergy_sub_le`).

## 2. Second order: no interaction

For `|μ - M| ≪ M, σ` the states of low energy have no flux, `B` filled, and every vertex of `A` empty or filled (`b_x = 0, 1`). On a link from an empty vertex to
a filled one a quark can hop and return: energy `-e₂`, `e₂ = N t²/D`. Next to a filled vertex of `A` it cannot. So a baryon costs `N(M - μ) + 2 d e₂`, the same for all
arrangements: `μ_c = M + 2 d t²/D + O(θ³)`, in the interval of section 1.

*In Lean* (`abs_quarkEnergy_filled_sub_le_of_norm_eq`, `N ≥ 3`): the mean over all quarks from half filling to the filled lattice,
`|E(N|V|) - E₀ - n₀ (M + 2 d t²/D)| ≤ 8192 d⁴ N³ θ³ |V| / min(σ, M)²`. For every number of quarks (`mul_sub_le_quarkEnergy_sub`), `μ₂ = M + 2 d t²/D`:

`E(N₁) - E₀ ≥ μ₂ (N₁ - n₀) - 36864 d⁴ N³ θ³ |V| / min(σ, M)²`.

The proof uses that a link gains `t²(N - n_x)/D`, linear in the number `n_x` of quarks at its end in `A`, and that the number of quarks commutes with the Schrieffer–Wolff rotation. So for `μ < μ₂` the ground state has at most
`O(θ³/(μ₂ - μ))` added quarks per vertex, and for `μ > μ₂` at most `O(θ³/(μ - μ₂))` are missing in the filled lattice (`sub_le_of_isMin`, `sub_le_of_isMin_filled`): up to any fixed error of the density, the whole change takes place in a window of size `θ³`.

**Not proved**: the lower bound with the error `O(θ³) N B` instead of `O(θ³)|V|`, which would give the energy of a few baryons in a large volume. It needs that the energy of the vacuum cancels exactly. For `N ≥ 3`, equal `|t_e|` and up to `|V|/(4d)` baryons this is now done, with a smaller error: `exists_vacuum_up_to_onset`, section 5.

## 3. Fourth order: repulsion

**Correction (2026-12-26).** An earlier version had `W = 2 N t⁴/D³`. It left out process 3b below, and its numerical check compared with a cluster in which the filled neighbour is absent, so it could not see this. The sign and
the staircase do not change.

`W = 2 N t⁴/D³ + N t⁴/(σ D²) > 0`

is the energy of a pair of filled vertices of `A` with a common neighbour in `B`. Setting for the list: gauge-invariant states, `N ≥ 3`, `L ≥ 4`, all `|t_e| = t`, all `|β_p|` equal. A state without flux is a colour singlet at every vertex, so a vertex
of `A` has `0` or `N` quarks, `b_x = 0, 1`; a number between them needs flux at the vertex, and so an energy of at least `σ`.

In every order the flux of each link has to return to zero, so with `a` factors `U_e` and `b` factors `U_e†` on a link, `a ≡ b mod N`, and the number of quarks at every vertex has to return as well. Terms on two parts that share no link
and no vertex, and more generally that commute and have additive energies, cancel.

| order | terms | depends on |
|---|---|---|
| `t²` | a hop and its return | one `b_x` |
| `β²`, `β³` (`N = 3`), `β⁴` | plaquettes only | nothing |
| `t²β`, `t³`, `t³β`, `tβ^k` | none: a flux or a number of quarks does not return (`t³` for `N = 3` moves a baryon from `B` to `A`, energy `6M`) | – |
| `t²β²` | the two hops are on one link `e`, and the plaquette appears twice; connected only if `e ∈ p` | one `b_x`, the end of `e` in `A` |
| `t⁴`, 1 | one link four times | one `b_x` |
| `t⁴`, 2 | two links that meet at a vertex of `A` | one `b_x` |
| `t⁴`, 3a | two links from `z ∈ B` to empty vertices `x`, `x'` | `(1 - b_x)(1 - b_x')` |
| `t⁴`, 3b | `z ∈ B` between an empty `x'` and a filled `x`: a quark goes from `z` to `x'`, a quark from `x` fills the hole at `z`, and both return | `b_x (1 - b_x')` and the same exchanged |
| `t⁴`, second order squared | links that meet at `z` | `(1 - b_x)(1 - b_x')` |

*The mixed terms* `t²β²`: a hop on each of two different links of a plaquette would leave the flux of one factor `U` on these links, whatever the plaquette does, since the other links of the plaquette need as many `U_p` as `U_p†`. So the
two vertices of `A` of a plaquette are not coupled in this order. They are at the order `t⁴β`.

*3a and the second order squared.* One quark of a given colour at `z` with `k` empty neighbours is a two-level problem with the coupling `√k t` and the energy `D`: `-k t²/D + k² t⁴/D³`. For the `N` colours, `N t⁴/D³` times `k²`, so
`2 N t⁴/D³` for each pair of empty vertices. The colours at `z` are independent if they use different links.

*3b.* After the first hop the energy is `D`, after the second one `2σ`: the vertex `z` is filled again, and there is flux on the two links. The norm squared after two hops is `N t⁴`. The energy is `-N t⁴/(D · 2σ · D)` for a pair of a filled
and an empty vertex.

In terms of `b_x b_x'` both have the same sign, `W = 2 N t⁴/D³ + 2 · N t⁴/(2 σ D²)`. Exact diagonalisation of a vertex `z` with two neighbours, `W = E(0,0) + E(1,1) - E(1,0) - E(0,1)`, for `N = 2, 3`
(`numerics/quark_matter_repulsion.py`) gives between 0.995 and 0.999 of this formula at `t = 0.05` for `(M, σ) = (1, 0.7)` and `(1, 2)`; the deviation falls like `t²`.

The terms that depend on one `b_x` add up to `κ₀ |V| + κ₁ Σ_x b_x` by translation invariance and move `μ_c` by a multiple of `κ₁`. Their fourth order is not computed here. Of higher order: a loop of four hops around a plaquette, closed by the
plaquette term, `t⁴β`; and the motion of a baryon from one vertex of `A` to the next one, `t^{2N}`. **For `N = 2` the motion is of the order `t⁴` of `W`**, and what follows does not apply.

## 4. The densities for `N ≥ 3`: a staircase, not one jump

To fourth order the energy is a sum over the vertices `z` of `B`, with `n_z` the number of filled neighbours of `z`, `h = N(μ - μ_c)`:

`Σ_{z ∈ B} [ W n_z(n_z - 1)/2 - h n_z/(2d) ]`.

It is convex in `n_z`, so the minimum has `n_z` constant. Each term is least for `n_z = k` if `2dW(k - 1) < h < 2dWk`, `k = 0, …, 2d`. All terms can be least at once: label `x ∈ A` by `Σ_i (2i - 1) x_i mod 4d`; the `2d` neighbours of a vertex of `B` have the
`2d` different labels of one parity, so filling `k` of these labels gives `n_z = k` for all `z` (for `4d | L`). So the ground states have

`k/(2d)` of the vertices of `A` filled, `k = 0, 1, …, 2d`, up to errors of higher order, with the steps at `μ = μ_c + (2dW/N) k`, `k = 0, …, 2d - 1`.

There are `2d` jumps instead of one, each of `1/(2d)` of the full jump, in a window of width `(2d - 1) 2 d W/N`. Between the jumps the density does not change.

- `d = 1`: one intermediate density, every second vertex of `A` filled, a crystal with two ground states.
- `d ≥ 2`: many arrangements have the same `n_z = k`. For `d = 2`, `k = 1` they are the packings in which every 2 × 2 block of `A` has one baryon; rows can slide. Whether higher orders select a crystal is open, and
  a gap is not expected from this order alone.

## 5. The theorem in Lean, and what is open

The method for first-order transitions with finitely many patterns (Pirogov–Sinai theory) applies to `d = 1`, where all ground states of the fourth-order energy are periodic and finitely many. For `d ≥ 2` it does not, because of the
degeneracy. The densities alone need less: the energy with `N₁` quarks from above and below up to `O(θ⁵)|V|` gives the density up to `O(θ)` away from the steps, by convexity in `μ`.

**Theorem** (`LGT.YangMills.IsQuarkLinkBasis.exists_densities`). Let `N ≥ 3`, `d ≥ 1`. There are `x₀, C₀ > 0`, depending on `N` and `d` only, with the following property. Let `4d | L`, staggered masses `± M`, `|t_e| = τ ≤ θ` for all links,
`|β_p| ≤ θ` with `β_p` equal for the plaquettes of one plane, and `θ ≤ x₀ min(σ, M)`. Then there is `μ_c` with

`|μ_c - μ₂| ≤ C₀ θ⁴ / min(σ, M)³`, `μ₂ = M + 2dτ²/(2M + σ)`,

such that for `k = 0, …, 2d`, `η > 0` and

`μ_c + (2dW/N)(k - 1) + η ≤ μ ≤ μ_c + (2dW/N) k - η`

the number `N₁` of quarks of a gauge-invariant state with the lowest energy at `μ` satisfies

`|N₁ - (N|V|/2)(1 + k/(2d))| ≤ C₀ θ⁵ |V| / (min(σ, M)⁴ η)`.

If the energy at `μ` is the lowest one up to `ε`, the bound has `ε/η` in addition.

*The numbers.* The constants are far from optimal: `x₀` contains a factor `(4N² + 1)^{-64}`. The theorem has content when `C₀θ⁵/min(σ, M)⁴` is small compared with the width `2dW/N`, that is for `τ` of the order `θ` and `θ/min(σ, M)` small, depending on
`N`, `d` and the ratio `M/σ`.

**The onset theorems and the staircase in one statement**: `LGT.YangMills.exists_quark_matter_phases` (`LGTLean/Examples/QuarkMatterPhases.lean`), for the lowest energies `E(N₁) = quarkEnergy` of section 1. For `θ ≤ x₀ min(σ, M)` and `δ = 160 e N d θ`: a unique
gapped ground state for `|μ| ≤ M - δ` and for `μ ≥ M + δ`, with exactly `n₀` and `2n₀` quarks inside these ranges; and for all `μ`, with `x_j = μ_c + (2dW/N) j` and `M_k = n₀(1 + k/(2d))`, `N₁ - M_k ≤ C₀θ⁵|V|/(Δ⁴(x_k - μ))` for `μ < x_k` and
`M_k - N₁ ≤ C₀θ⁵|V|/(Δ⁴(μ - x_{k-1}))` for `μ > x_{k-1}`, `Δ = min(σ, M)`. The proof works in the site picture; the lowest energy in the tensor product is the infimum of the mean energies there (`LGT.YangMills.minMaxValueOn_numberSector_eq_sInf`).
This statement says nothing on uniqueness or a gap between `M - δ` and `M + δ`; the next one does, outside the steps.

**The vacuum up to the onset, and the filled lattice after the last step**: `LGT.YangMills.exists_vacuum_up_to_onset` (`LGTLean/Examples/QuarkMatterVacuum.lean`), for every `d ≥ 1`. For every `0 < ε < 1` there are `x₀, δ₀, C₀ > 0`, depending on `N`, `d`
and `ε` only, such that under the hypotheses of the theorem above, with `Δ = min(σ, M)`, `θ ≤ x₀ Δ`, `θ⁵/Δ⁴ ≤ x₀ W` and `w = C₀ θ⁵/Δ⁴`:

- for `M - δ₀Δ ≤ μ ≤ μ_c - w` the closed Hamiltonian `H - μ𝒩` on the Hilbert space of the gauge-invariant states, for all numbers of quarks together, has a simple lowest eigenvalue `E(n₀) - μ n₀` and a gap of at least `(1 - ε) N (μ_c - μ)`;
- for `x_{2d-1} + w ≤ μ ≤ M + δ₀Δ` the same with `2n₀ = N|V|` quarks and the gap `(1 - ε) N (μ - x_{2d-1})`;
- `E(N₁) - μN₁` has its only minimum at `n₀` for all `-(M - δ₀Δ) < μ ≤ μ_c - w`, and at `N|V|` for all `μ ≥ x_{2d-1} + w`; the corners of the staircase hold with the same `μ_c`.

- **the mass of the baryon**: `|E(n₀ + NB) - E(n₀) - NBμ_c| ≤ 2NBw` for all `B ≤ |V|/(4d)`, uniformly in `L`, without a factor `|V|`.

So at strong coupling and with heavy quarks the baryon has the mass `Nμ_c` up to `2Nw`, and the binding energy of `B` baryons is at most `4NBw`. That is small against the repulsion `W` of two baryons with a common neighbour, but a weak binding of the order `w` is not excluded.
The lower bound is the first item at `μ = μ_c - w`. For the upper bound the transformation of the second problem is applied to a filling with `B` full vertices without a common neighbour (part of the filling with `n_z = 1`); its mean energy is above that of the vacuum by at most
`1 + ε` times `NB(μ_c - μ)`, and `εN(μ_c - μ)` (`LGT.YangMills.MatterSites.exists_uniform_groundState`, `exists_filling_of_card`). `B = |V|/(4d)` is the first plateau.

The hypotheses become stronger when `x₀` decreases, so `x₀` can be taken with `C₀x₀ ≤ ε`; then `w ≤ εW`. The condition `θ⁵/Δ⁴ ≤ x₀W` holds for small `θ/Δ` if `θ ≤ 2τ` and `M/σ` is bounded from above and below. The gap is that on the gauge-invariant
states; on all states a gap is known for `|μ| ≤ M - δ` and `μ ≥ M + δ` only.

*The proof.* Two more Schrieffer–Wolff steps make the terms that create energy `O(θ⁵)` (`LGT.PatternGap.exists_effective_stage`). The energies `Φ(ν) - ξ N K(ν)`, `ξ = μ - M`, are for the vertices of `A` that differ from the uniform state a sum of `D₁` for each of
them, `D₁ = N(μ_c - μ)`, and `W m_z(m_z - 1)/2` for the vertices of `B`, both nonnegative (`HasFillingEnergy.empty`, `HasFillingEnergy.full`). They are taken as the energies of a second problem of the same kind, relative to which the remaining terms are small
(`LGT.PatternGap.IsFluxStage.exists_second_scale`). The effective terms are diagonal only on the gauge-invariant states, and a vertex that is neither empty nor full has a flux next to it; both are used to choose the terms
(`LGT.YangMills.MatterSites.patternPart_effectiveTerms_apply`, `sum_localEnergy`). The uniform state is the only configuration without energy, so no symmetry between patterns is needed, and no translation invariance
(`LGT.PatternGap.exists_isGappedGroundStateOn_of_pattern`, `LGT.YangMills.MatterSites.exists_uniform_groundState`).

The steps of the proof of the densities:

1. One local Schrieffer–Wolff step above a degenerate low space with all terms up to the fourth order explicit and a remainder of the fifth order, uniform in the volume, with unbounded electric energy (`LGT.PatternGap.exists_flux_step_fourth`).
2. A second step, which removes the creators of the second order and gives the effective operator to the fourth order (`LGT.PatternGap.exists_effective_fourth`, with the terms `LGT.PatternGap.effectiveTerms`). It holds for every perturbation without
   elements between the states without energy, so also for `N = 2`.
3. The energies on a closed subspace in terms of those of the states without excitations, up to the remainder (`LGT.PatternGap.exists_effective_energy`).
4. The energy of a filling: only single couplings and pairs contribute (`LGT.PatternGap.effectiveTerms_sum_eq_pairs`), two links at a vertex of `B` give `W` as in section 3, and the sum is `Φ₀ + κ₁ K + W Σ_z n_z(n_z - 1)/2`
   (`LGT.YangMills.MatterSites.fillingEnergy_eq`, `fillingEnergy_comp_symm`, `exists_hasFillingEnergy`).
5. Two fillings are not connected: `N` quarks have to leave one vertex and go to another one, `2N ≥ 6` hops (`LGT.YangMills.MatterSites.effectiveTerms_apply_eq_zero`). **This fails for `N = 2`.**
6. The number of quarks is that of the filling up to a multiple of the energy, by Gauss' law (`LGT.YangMills.MatterSites.abs_sub_fullNumber_le`).
7. The convex function of section 4 and its tangents (`le_fillingEnergy`), the filling with `n_z = k` (`exists_filling_torus`), and the densities on every bipartite lattice with `q` links at the vertices of `A` that has such fillings
   (`LGT.YangMills.MatterSites.exists_tangents`).

8. The second order of `κ₁`, and no third order: a coupling that occurs once averages to zero over the centre, and the energy of one hopping term does not depend on the phase of its amplitude
   (`LGT.PatternGap.lowWords_sum_eq`, `LGT.YangMills.MatterSites.abs_oneFilled_sub_second_le`).

**Open.** The fourth-order term of `μ_c`, which is of the size of the steps; for `d ≥ 2` which of the many fillings are selected by higher orders; the density at the steps; whether baryons attract each other at the order `w`.

## 6. The crystal for `d = 1`, `k = 1`

**The theorem in Lean** is `LGT.YangMills.IsQuarkLinkBasis.exists_crystal` (`LGTLean/Examples/QuarkMatterCrystal.lean`), for `SU(N)`, `N ≥ 3`, without truncation of the links, on the site picture of the gauge-invariant states. For every `ε > 0` there are `x₀, C₀ > 0`,
which depend on `N` and `ε` only, such that for `θ ≤ x₀ Δ`, `Δ = min(σ, M)`, `|t_e| = τ ≤ θ`, hopping amplitudes invariant under the translation by two sites, and `6 L e^{-L/4} < 1 - ε`, there is `μ_c` (it may depend on `L`) with
`|μ_c - M - 2τ²/(2M + σ)| ≤ C₀ θ⁴/Δ³`, and with `h = N(μ - μ_c)`, in the window `ε'W ≤ h ≤ (2 - ε')W` and for `θ⁵/Δ⁴ ≤ x₀ ε' W`:

- `H - μ𝒩` has two orthonormal eigenvectors with energies in `[E₀, E₀ + 6 L e^{-L/4} D]`, `D = min(h, 2W - h)`, and `H - μ𝒩 ≥ E₀ + (1 - ε) D` on the gauge-invariant vectors orthogonal to both, for all numbers of quarks together;
- both have exactly `3NL/4` quarks;
- their span has an orthonormal basis `φ₀, φ₁` that looks like the two crystals `c₀, c₁`, which the translation by two sites exchanges: `|⟨φ_i, f φ_j⟩ - δ_ij f(c_i)| ≤ 2ε|S| + 24 L e^{-L/4}/(1 - ε)` for every function `|f| ≤ 1` of the numbers of quarks on a set `S` of vertices, whatever the
  distances in `S` (`LGT.YangMills.IsCrystalBasis`). So every state in the span has long-range order: the product of `2n_v/N - 1` at two vertices of `A` has the mean `± 1` of the crystals up to `8ε` and a term that vanishes for `L → ∞` (`LGT.YangMills.IsCrystalBasis.norm_inner_product_sub_le`).

The bound on the couplings depends on the position in the window: with `τ = ρθ`, `W = Rτ⁴`, it is `θ ≤ x₀ ε' ρ⁴ R Δ⁴`, linear in the distance `ε'` from the ends.

**On the Hilbert space** (`LGT.YangMills.exists_crystal_spectrum`, `LGTLean/Examples/QuarkMatterCrystalSpectrum.lean`): under the same conditions, with `θ = τ` since there are no plaquettes, the closed Hamiltonian `H - μ𝒩` on the gauge-invariant states has exactly two eigenvalues, counted with multiplicity, below `E₀ + (1 - ε) D`; they lie in
`[E₀, E₀ + 6 L e^{-L/4} D]`, and the rest of the spectrum is in `[E₀ + (1 - ε) D, ∞)`. The lowest energies satisfy `E₀ ≤ E(Q) - μQ ≤ E₀ + 6 L e^{-L/4} D` for `Q = 3NL/4` and `E(N₁) - μN₁ ≥ E₀ + (1 - ε) D` for every other `N₁`.

**Rings of all even lengths at the same `μ`: half a baryon** (`LGT.YangMills.exists_half_baryon`, `LGTLean/Examples/QuarkMatterHalfBaryon.lean`). For `L ≡ 2` modulo `4` the empty sublattice has the odd number `L/2` of vertices, the alternating filling does not close, and at least one wall is forced. For `ε, ε' > 0`,
`τ ≤ x₀ Δ` and `τ⁵/Δ⁴ ≤ x₀ W`, with constants that depend on `N`, `ε`, `ε'` only, there is **one onset `μ_c = μ_c(a₀, M, τ)` for all even `L > 4` with `8 L e^{-L/4} ≤ ε ε'`**, such that

- for `4 ∣ L` and `ε'W ≤ h ≤ (2 - ε')W` the ground state has exactly `3NL/4` quarks, and every other number of quarks is higher by at least `(1 - ε) min(h, 2W - h)`;
- for `L ≡ 2` modulo `4` and `ε'W ≤ h ≤ (1 - ε')W` it has exactly `3NL/4 - N/2` quarks, and the others are higher by at least `(1 - ε) min(h, W - h)`;
- for `L ≡ 2` modulo `4` and `(1 + ε')W ≤ h ≤ (2 - ε')W` it has exactly `3NL/4 + N/2`, and the others are higher by at least `(1 - ε) min(h - W, 2W - h)`.

So at the same chemical potential the forced wall changes the number of quarks by `∓ N/2` against the density `3N/4` of the crystal. The proof does not use a filling without energy: every set smaller than the ring has two alternating fillings (`LGT.PatternGap.IsLocallyBalanced`), and in
every sector the energies are those of the walls up to a factor `1 ± ε` and an exponentially small error (`LGT.YangMills.MatterSites.exists_wall_bounds`).

*Why `μ_c` does not depend on `L`* (`LGT.YangMills.IsQuarkLinkBasis.exists_onset`, `LGTLean/Examples/QuarkMatterOnsetRing.lean`). `μ_c = M + κ₁/N`, `κ₁` the energy of one full vertex of `A` in the orders two to four. These orders are sums over single links and pairs of links that share a vertex, so only the two
links at the vertex and their two neighbours contribute: four links and five vertices, a part of every ring with `L ≥ 5`. The effective terms of a part of a system are those of the whole system between states that are fixed outside the part (`LGT.PatternGap.IsSubsystem.effectiveTerms`); the
Jordan–Wigner strings of the vertices outside give each vertex a sign, which is a phase of the hopping amplitudes and drops out (`LGT.YangMills.MatterSites.couplingEnergy_map_eq`). The argument holds on every lattice without plaquettes
(`LGT.YangMills.MatterSites.fillingEnergy_oneFilled_sub_map`).

**The states with one wall** (`LGT.YangMills.exists_wall_spectrum`, `LGTLean/Examples/QuarkMatterWallBand.lean`). Let `L ≡ 2` modulo `4`, `ε < 1/2`, and let the other conditions be as above. With `D = min(h, W - h)` for `ε'W ≤ h ≤ (1 - ε')W` and `D = min(h - W, 2W - h)` for `(1 + ε')W ≤ h ≤ (2 - ε')W` the closed
Hamiltonian `H - μ𝒩` on the gauge-invariant states has **exactly `L/2` eigenvalues, counted with multiplicity, below `E₀ + (1 - ε) D`**; they lie in `[E₀, E₀ + ε D]`, and the rest of the spectrum is in `[E₀ + (1 - ε) D, ∞)`. The proof: a filling with one wall is given by the position of the wall, and
every other filling has an energy that is higher by at least `D` (`LGT.YangMills.MatterSites.exists_empty_wall_states`, `exists_full_wall_states`); the minimax principle carries the number of the lowest configurations over to the Hamiltonian (`LGT.PatternGap.IsTransform.exists_isGappedGroundSpaceOn_level`).

The theorems on the two eigenvalues for `4 ∣ L`, on the numbers of quarks and on the states with one wall are stated with the same number `μ_c = LGT.YangMills.quarkOnset`.

### Local charge of a wall

For the same odd number of positive-mass sites, take $0<\varepsilon<1/2$ and $0<\varepsilon'\le1/2$ in the two intervals above.
[`LGT.YangMills.exists_resolved_wall`](../../LGTLean/Examples/QuarkWall/WallLaw.lean)
gives an orthonormal basis $(\phi_j)$ of the band in the physical site representation.
The label $j$ is the first of two consecutive sites of positive mass with the same ideal occupation.
Both are empty below $h=W$ and full above it. Elsewhere the positive-mass sites alternate between empty and full.
All negative-mass sites are full. Write $c_j$ for this table of quark numbers.

Let $f$ be a real function of the quark numbers on a set $S$ with $|f|\le1$. The
[estimate on the compression](../../LGTLean/Examples/QuarkWall/NumberProfile.lean) is

$$
\left\|\bigl(\langle\phi_i,f(n)\phi_j\rangle\bigr)_{ij}
           -\operatorname{diag}_j f(c_j)\right\| \le \tfrac12 \varepsilon^2 |S|+3\varepsilon .
$$

Indeed the bound holds between any two unit vectors of coefficients.
One basis works for all the tests. The vectors need not be energy eigenvectors.
The estimate is independent of the number of wall positions because
[the comparison of the two subspaces](../../LGTLean/Reduction/PolarBand.lean)
applies to the whole band at once. In
[the comparison estimate](../../LGTLean/Examples/QuarkWall/WallResolution.lean)
we retain the actual width divided by the lower bound $(1-\rho)g$ on the gap.
[On the ring](../../LGTLean/Examples/QuarkWall/QuarkRing.lean), choose
$\rho=\min(\varepsilon^2/4,\varepsilon\varepsilon'/8)$.
Then $2\rho + 12L e^{-L/4} \le 7\varepsilon\varepsilon'/4$ under the same size
condition $8L e^{-L/4}\le\varepsilon\varepsilon'$. The width-to-gap ratio is at
most $\varepsilon$ and the cost per measured site is $2\rho\le\varepsilon^2/2$.
The allowed hopping threshold can be smaller. For $|S|\le 1/\varepsilon$ the
total error stays below $4\varepsilon$.

Give each cell half of each endpoint and the intervening site in full. Its excess baryon number is
$B_j=(n_j+2n_{j+1}+n_{j+2}-3N)/(2N)$. In the ideal table its only nonzero entry is
$\pm 1/2$ at the wall. Since $-3/2\le B_j\le1/2$, the estimate applies to $B_j+1/2$.
Thus for $\phi=\sum_i z_i\phi_i$ of norm one,

$$
 \left|\langle\phi,B_j\phi\rangle \mp \tfrac12 |z_j|^2\right|\le \tfrac32\varepsilon^2+3\varepsilon
$$

in the sector with $Q_\pm=3NL/4\pm N/2$ quarks. The
[Lean proof](../../LGTLean/Examples/QuarkWall/WallDensity.lean) also gives the off-diagonal matrix elements.
This local error is uniform in $L$. The total charge follows separately from the quark number of the sector.

### Reading an arc from two sites

Start at any positive-mass site $v$, advance $d$ steps of two lattice spacings
and measure the quark counts only at the endpoints. Label a full site by one
and all others by zero. Accept if the two bits disagree with the parity
predicted by $d$ steps of alternation. In the ideal table this happens
[exactly when](../../LGTLean/Examples/QuarkWall/WallArc.lean) the exceptional
bond starts in $A=\{v,v+2,\ldots,v+2(d-1)\}$. Thus even a macroscopic arc
requires only two local measurements. For the corresponding event projection
$P$ and any two unit coefficient vectors $u,w$,
[`IsWallShape.arc_le_ring`](../../LGTLean/Examples/QuarkWall/RingArc.lean) gives

$$
\left|\left\langle\sum_i u_i\phi_i,P\sum_i w_i\phi_i\right\rangle
    - \sum_{i\in A}\overline{u_i}w_i\right|
\le \tfrac12\varepsilon^2+\tfrac32\varepsilon
\quad(0\le d\le L/2).
$$

Apply the compression estimate to $2P-I$ to halve the error. This includes
arcs across the periodic boundary, the empty arc and a full turn.
The estimate concerns the event probability for $u=w$ and also controls
off-diagonal matrix elements.

### The minimum number of fixed observation sites

The endpoints above can be chosen separately for any requested arc. A different
question is how many detectors to install in advance to test **each individual
position**. For each candidate wall, allow a separate yes/no event in the counts
at at most two installed sites. Its probability must exceed one half on the
corresponding localized basis state and fall below one half on every other one.

Suppose $\varepsilon^2/2+3\varepsilon/2<1/2$. In either wall band the
[exact minimum](../../LGTLean/Examples/QuarkWall/RingReadout.lean) is
$\lfloor L/4\rfloor+1$. In fact the [successful layouts](../../LGTLean/Examples/QuarkWall/WallReadout.lean)
are exactly the vertex covers of the cycle on the $p=L/2$ positive-mass sites.

* If two consecutive free sites are missed, shifting a defect by two bonds
  across the missed pair leaves all observed ideal numbers unchanged.
  Every allowed event stays within the error above of its ideal value.
  Thus it cannot distinguish those two positions at the required threshold.
* Conversely, measure the endpoints of the proposed defect if both are
  available. If one is missing, measure the sites on either side of it.
  In that two-bond gap unequal counts signal a defect. The endpoint matching
  its known charge distinguishes the two possible bonds.

Each site covers at most two bonds. Taking alternate sites around the odd
cycle attains the bound. This is a guarantee for the individual tests on
the localized basis. It gives no bound on the success of a joint decoding
of all positions from a single copy, or on adaptive strategies.

### Crossing of the wall bands

For the closed Hamiltonian let $F_n(u)$ be the minimum at quark number $n$ including the chemical potential,
with $h=(1/2+u)W$. Set $\varepsilon'=1/2$ and take $0<\varepsilon<1/32$.
For sufficiently small hopping and $8L e^{-L/4}\le\varepsilon/2$, there is $c$ with
$|c-1/2|\le\varepsilon$ such that throughout $0\le u\le1$,

$$
 F_{Q_-}(u)-F_{Q_+}(u)=(u-c)W .
$$

Every other nonempty sector costs at least $(1/4-\varepsilon)W$ above the smaller minimum.
The linear dependence on $u$ comes from conservation of quark number. The
[bound on the common orthogonal complement](../../LGTLean/Reduction/AffineBands.lean)
excludes all other ground sectors even at the crossing.
For $|u-1/2|\le 1/8$ the $L$ levels together form an isolated band, with gap at least $W/32$ above it.
See [`exists_wall_crossing_spectrum`](../../LGTLean/Examples/QuarkWall/WallSpectrum.lean)
and [`HasWallPair.separation`](../../LGTLean/Examples/QuarkWall/WallCrossing.lean).

The dispersion within either family of $L/2$ levels and the infinite-volume limits of the localized states remain open.

### The argument on rings divisible by four

The rest of this section is the argument as it was written on paper, with notes on what is in Lean.

*Setting.* The ring `ℤ/L`, `4 | L`, no plaquettes, `N ≥ 3`, hopping amplitudes invariant under the translation `S` by two sites (equal absolute values are not enough: the phase around the ring cannot be removed by phases at the vertices). The
vertices of `A` are `i ∈ ℤ/ℓ`, `ℓ = L/2` even, and `z ∈ B` lies between `i` and `i + 1`. Let `h = N(μ - μ_c)`, `0 < h < 2W`: the interior of the plateau `k = 1`.

*Claim (now in Lean, in the form above).* For `ε > 0` there is `x₀(ε, N, M/σ)` such that for `θ ≤ x₀ min(σ, M)`, `θ ≤ 2|t_e|`, and `εW ≤ h ≤ (2 - ε)W`, the operator `H - μ𝒩` on the gauge-invariant states has exactly two low energies, at a distance
`O(L e^{-cL}) W`, and all others are higher by at least `(1 - ε) min(h, 2W - h)`. The translation `S` maps the span of the two states to itself and exchanges, up to small terms, the two states of a basis in which every second vertex of `A` is filled.

*The energies.* Relative to `n_z = 1` a vertex `z` with `n_z = 0` costs `h/2` and one with `n_z = 2` costs `W - h/2`. The number of `z` with `n_z ≠ 1`, that is of equal neighbours in a word of `ℓ` letters `0, 1` on a ring, is even for even `ℓ`. So the lowest
energy above the two alternating fillings is `min(h, W, 2W - h) = min(h, 2W - h)`: a removed baryon, or one more (in Lean: `LGT.YangMills.MatterSites.IsRing.two_mul_le_energy`).

*Step 1: four Schrieffer–Wolff steps instead of two* (now in Lean: `LGT.PatternGap.exists_effective_stage`). After two steps the terms that create flux have the size `a³J`, which is not small compared with `W ~ a⁴J`. Two more steps of the same kind (`LGT.PatternGap.IsFluxStage.exists_next`) make them `O(a⁵J)`. They
change the terms between the states without energy by the square of the creators, `O(a⁶J)`.

*Step 2: the terms up to the fourth order need no rearrangement* (in Lean: `LGT.YangMills.MatterSites.HasFillingEnergy.wall`, `LGT.YangMills.MatterSites.exists_scaled_terms_of`). Between the states without energy they are functions `g_X(ν)` of the filling, since fillings are not connected. Write `g_X = Σ_{S ⊆ X ∩ A} c_X(S) ν_S`, `ν_S = Π_{i ∈ S} ν_i`. The sum over `X` is the
function `Φ₀ + κ₁ Σ_i ν_i + W Σ_z ν_i ν_{i+1}` for every filling, and the coefficients of the `ν_S` are unique, so `Σ_X c_X(S)` is `κ₁` for one vertex, `W` for a pair of neighbours, and `0` for every other `S ≠ ∅`. So as functions on all configurations, with
`ν_i` = "the vertex `i` is full", the terms add up to the sum of the wall energies exactly. A term `P_X g_X P_X` differs from `g_X` only where there is an energy of at least `J` inside `X`; this is a small perturbation relative to that energy.

*Step 3: the remainder, where the two patterns are different locally* (in Lean for two patterns in general, see below). What is left between the states without energy are local terms `V_X` of the size `O(a⁵J)`, small compared with `W`. In the two patterns `p₀, p₁` a term on a small set has two values `c_X(p₀)`, `c_X(p₁)`. The
stability theorem in Lean (`LGT.PatternGap.exists_isGappedGroundSpaceOn`) needs them to be equal, for every operator of the local spaces (`LGT.PatternGap.IsPatternSpace.scalar`), since it is an iteration and the commutators of one step are the terms of the next. Averaging the
terms over the translation at the start is therefore not enough, and averaging in every step replaces `X` by `X ∪ SX`, which for general sets halves the rate of the exponential weight. Neither is needed; it is enough to move numbers:

- *The sets.* The supports are intervals of the ring, that is sets of consecutive vertices of `A` and `B` with the links between them; the union of two intervals that meet is one. They are chosen once, before the first splitting: every support is replaced by the smallest interval that
  contains it and the stars next to it, since a term that moves a baryon from `i` to `i + 1` changes the energies of the stars on both sides. In particular two neighbouring vertices `i, i + 1 ∈ X` of `A` come with the star `{i, z, i + 1}`. Then a configuration without energy inside `X`, `X` smaller than the ring, is `p₀` or `p₁` on `X`.
- *No element between the patterns.* An operator on `X` must not change an energy whose star is not inside `X`. To go from `p₀` to `p₁` on `X` one has to change the last vertex of `A` in `X`, whose second star is not inside `X`, and with it the energy of that star. So
  `P_X V_X P_X` is diagonal, with the values `c_X(p₀)`, `c_X(p₁)`.
- *The splitting.* Let `ε_i = ± 1` with `p₀ = {i : ε_i = 1}`, `d_i = 2ν_i - 1`, so that `ε_i d_i` is `1` in `p₀` and `-1` in `p₁`. With `α_X = (c_X(p₀) + c_X(p₁))/2`, `δ_X = (c_X(p₀) - c_X(p₁))/2` and `D_X` the mean of `ε_i d_i` over the vertices `i` of `A` in `X`, the
  operator `V_X - α_X - δ_X D_X` vanishes between the patterns on `X`. It is on `X`, with a bound that is larger by a constant factor.
- *The numbers.* `Σ_X δ_X D_X = Σ_i γ_i d_i`, `γ_i = ε_i Σ_{X ∋ i} δ_X / |X ∩ A|`, `|γ_i| ≤ Σ_{X ∋ i} |δ_X|`. If the family is equivariant, `T_S V_X T_S^* = V_{SX}`, then `c_{SX}(p₀) = c_X(p₁)`, so `δ_{SX} = -δ_X`; also `ε_{i+1} = -ε_i`. Hence `γ_i = γ` does not depend on `i`.
- *The sum.* `Σ_i d_i = ½ Σ_i (d_i + d_{i+1}) = Σ_z (n_z - 1)`. So `Σ_X V_X = const + Σ_X (V_X - α_X - δ_X D_X) + Σ_z γ (n_z - 1)`, and every term on the right vanishes between the patterns. The new terms are on the stars, do not create energy, and have the size
  `|γ| ≤ Σ_{X ∋ i} ‖V_X‖`. (They are a shift of the chemical potential.)

The new family is equivariant again. In every step the size of the terms grows by a constant factor, from the fixed size of a star, and the supports do not grow. The creators are not changed by the splitting and go down quadratically (`LGT.PatternGap.IsStage.exists_next`: from `u` to
`4800 u²/δ²`), so the iteration closes as before. Sets that are not small compared with the ring give the error `O(L e^{-cL}) W`.

*In Lean.* `LGT.PatternGap.IsBalancedPair` collects the properties used: the functions `d_i` of the cells with their signs, a symmetry that permutes them transitively and changes the signs, and `Σ_i d_i = Σ_z g_z` with functions `g_z` on the stars that vanish without energy. From these the splitting
follows with the constant `3 + m e^{κ₀ s₀}`, where a site is in at most `m` stars and a star has at most `s₀` sites (`LGT.PatternGap.IsBalancedPair.hasSplitting`). The recursion for invariant families is `LGT.PatternGap.HasSplitting.hasStepRule`, and the result, two eigenvectors in a window
`2η`, `η = 3J|𝔼|e^{-κ₀n₀/2}`, and the gap `(1 - Ca)Δ₀` above it, is `LGT.PatternGap.exists_isGappedGroundSpaceOn_of_balancedPair`. That the hypotheses can be satisfied is shown by an example,
the antiferromagnetic Ising ring with a small translation-invariant interaction (`LGT.AlternatingRing.exists_isGappedGroundSpaceOn`). For the crystal they are verified in
`LGT.YangMills.MatterSites.IsRing.isBalancedPair`, on a ring in the sense of `LGT.YangMills.MatterSites.IsRing`; the supports are unions of stars that are connected through common sites, instead of intervals. The translation of the fermions, with its signs, is a symmetry
of the energies of both scales (`LGT.YangMills.MatterSites.isEnergySymmetry_fockSymmetry`, `LGT.YangMills.MatterSites.isEnergySymmetry_wall`).

*Step 4: equivariance.* Each step is the exponential of a sum of explicit local terms, functions of the terms before the step that commute with relabelling: the parts of `V_X` with respect to `P_X`, the division by the energy, commutators, and convergent series of them. So if the
family before the step is equivariant, that after it is. For the effective terms this is in Lean (`LGT.PatternGap.IsEnergySymmetry.effectiveTerms_conjFamily`). For the steps of the recursion it is in Lean too: the solution of the linear equation
is a series of such functions (`LGT.PatternGap.IsEnergySymmetry.conj_solution`). For the flux steps the invariance is a further conclusion of `LGT.PatternGap.exists_effective_stage` (`LGT.PatternGap.IsStepStable`). There is a second way, which needs no property of the steps: if the sum of a family
commutes with `T_S`, the mean of `T_S^{-k} V_{S^k X} T_S^k` over the cyclic group generated by the translation is an equivariant family with the same sum, bounds
and class of supports. This is in Lean too (`LGT.PatternGap.IsEnergySymmetry.exists_averageFamily`), and so is what it needs of the translation of the fermions: it is represented without a sign, so it has the order of the translation of the sites
(`LGT.YangMills.MatterSites.fockSymmetry_mul`), and it carries the local operators on `X` to those on `SX` (`LGT.YangMills.MatterSites.fockSymmetry_conj_mem_freeSpace`).

*Step 5: two technical points* (in Lean: `LGT.YangMills.MatterSites.sum_partialTerm_apply`, an identity on the gauge-invariant states, and `LGT.YangMills.MatterSites.exists_crystal`). (a) The stability theorem asks that the patterns are the only configurations without energy, on all configurations. A partly filled vertex of `A` without flux on its links has none; it does not occur in gauge-invariant states, so one can
give it an energy by hand. (b) The number of quarks is `N` times the number of full vertices up to a sum of local functions that vanish without energy (`LGT.YangMills.MatterSites.abs_sub_fullNumber_le`); with `μ - M = O(θ²/J)` this is a small perturbation.

*What Peierls would need.* A contour argument with the energy `h/2` or `W - h/2` for each wall gives the same picture, but the local terms are not diagonal, so one would need a quantum version; the steps above avoid it.

*Higher dimension.* For `d ≥ 2` and `k = 1` the fillings with `n_z = 1` are not finitely many: for `d = 2` rows can slide, so their number grows exponentially with `L`. The local terms of higher order can prefer some of them, and the stability theorem does not apply, since it
needs terms that have the same value in all patterns. Which filling is selected depends on terms that are not computed here. This is out of reach of the present method.

## 7. Literature

- de Forcrand and Fromm, arXiv:0907.1915v2: one flavour of massless staggered quarks on a Euclidean lattice at infinite coupling, by Monte Carlo. At `T = 0` the transition to the dense phase is strongly first order. The
  measured potential of two baryons has a strong attraction for nearest neighbours, explained by an excluded volume for the mesons, and a slight repulsion at distance `a√2`. Near `μ_c` with a large staggered mass the
  added baryons all sit on `A`, so the attractive distance does not occur, and `a√2` is one of the two distances (with `2a`) at which the repulsion of section 3 acts. The two models differ in mass and in the treatment of time.
- Tomboulis, arXiv:1304.4678v2 and arXiv:1403.0664v2: `SU(N_c)` with `N_f` flavours of **massless** staggered quarks on a Euclidean lattice. A cluster expansion is proved to converge for
  sufficiently large `μ` and sufficiently small `β`, at every temperature, uniformly in the volume (inequality (3.17) of the second paper), so there is no spontaneous breaking of chiral symmetry there. This is an earlier
  rigorous result on the dense side at strong coupling, the counterpart of `hasGappedVacuum_chemicalPotential_filled` in section 1. It has no statement on the value of `μ` at which the dense phase begins, on the energies, or
  on small `μ`; the mass is zero and time is discrete with the spacing of space. The introduction, inequalities (3.15) to (3.18) and section 4 of the second paper were read, of the first the abstract.
- Bringoltz and Svetitsky, arXiv:hep-lat/0211018v2: the effective Hamiltonian at strong coupling and nonzero baryon density, a generalized antiferromagnet, in a `1/N_c` expansion.
- Bringoltz, arXiv:hep-lat/0612010v1: the effective action at nonzero chemical potential suggests a crystal, a chiral density wave, which mean-field theory finds unstable.
- Cohen, arXiv:hep-ph/0307089v4: that nothing depends on a chemical potential below the threshold, although every eigenvalue of the Dirac operator does, is called there the "Silver Blaze" problem: how do the functional integrals of the continuum show it?
  The paper explains it for the isospin chemical potential up to `m_π`, under assumptions it states (no first-order transition below `m_π`, a smooth limit `T → 0`), and for the baryon chemical potential below `3m_π/2`. For the baryon problem up to the
  nucleon mass less the binding energy it leaves the question open. The theorem `exists_vacuum_up_to_onset` answers a different question. In the Hamiltonian formulation the number of quarks commutes with `H`, and the independence of `μ` is the same as
  the inequality `E(N₁) - E(n₀) > μ(N₁ - n₀)` for all `N₁ ≠ n₀`. What is proved is this inequality, with a gap, uniformly in the volume and up to the true onset, at strong coupling on a fixed lattice. It says nothing on the phases of the determinants
  or on the continuum.

In web searches (2026-12-26) and in these sources, of which only the passages named were read, no statement of the staircase above was found; that is no claim that it is new. The literature on quantum Pirogov–Sinai theory was not searched.
