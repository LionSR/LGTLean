# The toric code in two fields and the ℤ₂ gauge theory with dynamical charges

**Status.** Every numbered statement below is **proved in Lean** under the name given with it, without `sorry` and with the standard axioms only. No human expert has read the proofs. This note is an exposition for such a reader: it contains only what is true and used, in the order of the proof. A sketch here is a guide to the Lean proof and not a replacement for it. Files are relative to `LGTLean/`.

An earlier wrong argument, and a second paper proof of the main estimate, are kept in [`z2_phase_diagram.md`](z2_phase_diagram.md); nothing here depends on them.

## 1. The theorem

On the links `e` of the torus `(ℤ/L)²` are qubits. `W_p` is the product of the four `Z_e` of a plaquette, `A_v` the product of the four `X_e` at a vertex. On **all** `2^{2L²}`-dimensional states

`H(κ, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, `b, J > 0`. (1.1)

For `h = 0` the `A_v` are conserved, and on the states with `A_v = 1` this is the pure ℤ₂ gauge theory. Let `l ∈ (0, ∞)` be the number such that the gauge theory has topological order if and only if `κ < l b/2` (`LGT.Z2.exists_topologicalOrder_iff`; earlier work, used here as an input, see 2.3).

**Order** (`LGT.Z2.HasTwoFieldOrder`) means: there are `C`, `c > 0`, `g > 0`, `L₀` such that for all `L ≥ L₀` there are four linearly independent eigenvectors with energies within `C e^{-cL}` of a number `E₀`, and every eigenvector outside of their span has an energy of at least `E₀ + g`.

**Theorem A.** Let `0 < κ < l b/2`, `J > 0`. There is `h₀ > 0` such that `H(κ, h)` has order for all real `|h| ≤ h₀`, with the same `C, c, g, L₀`. *(`LGT.Z2.exists_uniformTwoFieldOrder`, `Examples/Z2Square/TwoFieldOrder.lean`.)*

**Theorem B.** (i) For every `κ₀ < l b/2` there is `h₀ > 0` with order for all `|κ| ≤ κ₀`, `|h| ≤ h₀`; for every `h₁ < l J/2` there is `κ₁ > 0` with order for all `|h| ≤ h₁`, `|κ| ≤ κ₁`. (ii) If `√(κ² + h²) > 96 e (b + J)`, there is for every `L` one ground state, and all other energies are higher by at least `√(κ² + h²)`; so there is no order. (iii) Every connected set of parameters that contains a point with order and a point as in (ii) contains a point of the boundary of the region with order. *(`LGT.Z2.exists_twoFieldOrder_rectangle`, `LGT.Z2.exists_twoFieldPhases`, `Examples/Z2Square/TwoFieldPhases.lean`.)*

**Theorem C (the gauge theory with charges).** Put a further qubit `σ_v` on every vertex, with the Gauss law `σ^x_v A_v = 1`, and

`H_H(κ, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_{e = (v,w)} σ^z_v Z_e σ^z_w`.

On the gauge-invariant states Theorem B holds for `H_H`: the deconfined phase of the pure gauge theory survives dynamical charges, and the confinement region (`κ` large) and the Higgs region (`h` large) are joined by arcs with one ground state and a uniform gap. *(`LGT.Z2.exists_higgsPhases`, `Examples/Z2Square/HiggsPhases.lean`.)*

**Theorem D (no uniform gap on the way).** Let `S` be a connected set of parameters with a point with order and a point `q` as in (ii). For every `0 < δ ≤ |q|` and all large `L` there is a point of `S` at which the two lowest energies, with multiplicity, differ by exactly `δ`. If `S` is compact, it has a point `r` such that no neighbourhood of `r` in `S` has, with constants `C, c, g, L₀` in common, at each of its points and for each `L ≥ L₀` either the four levels or one ground state with a gap `g`. *(`LGT.Z2.exists_firstGap_eq`, `LGT.Z2.exists_not_uniform`, `LGT.Z2.exists_higgs_firstGap_eq`, `Examples/Z2Square/GapClosing.lean`.)*

**What is hard.** For `h ≠ 0` the charges move, no `A_v` and no 't Hooft loop is conserved, and there is no dual Ising model. For small `κ` *and* `h` the theorem is contained in the stability of topological order, arXiv:1001.0344, which perturbs a sum of commuting projections. For `κ` up to the critical point the unperturbed Hamiltonian is not of this form, and the library has its gap but no bound of the perturbation by the energy. The proof below uses neither.

## 2. Notation and inputs

**2.1 Classical model.** Let `Δ = 1/(m + 1)`. The time is a third direction with `m + 1` steps for a unit of time. There is a spin `z_ℓ = ±1` on every link `ℓ` of the lattice in space and time. A coupling `t_i ∈ [0, 1]` belongs to every *element* `i`, that is to every plaquette and to every link, and the weight is `Π_i (1 + t_i z_{S_i})`, with `S_i` the four links of a plaquette, or the link itself, and `z_S = Π_{ℓ ∈ S} z_ℓ`:

| element | `t_i` |
|---|---|
| plaquette in space | `tanh(bΔ)` |
| plaquette with a side in time | `e^{-2κΔ}` |
| link in space | `tanh(hΔ)` |
| link in time | `e^{-2JΔ}` |

A *block* has the side one in space and one unit of time, that is `m + 1` steps. Distances `d` and depths are in units of blocks. All constants below are uniform in `m ∈ 𝓜` (see 2.3), in the size of the boxes, and in `0 < h ≤ h₀`.

**2.2 Order of the constants.** Given `κ, b, J`: first `M, R` of 2.3 and the rate `α₁` of Lemma 4; then a provisional `h₁` and `C₀, c₀` of Lemma 6; then the rate `θ` and the size `s` of the smallest box; last `h₀ ≤ h₁`, which depends on `s`. Nothing chosen later is used earlier.

**2.3 The input from the pure gauge theory: the finite criterion.** *There are `M`, `R` and an infinite set `𝓜` of numbers `m` such that in the dual Ising model with the time step `1/(m + 1)` a set of sites in a box with the sides `M + 1` in space and `R + 1` in time contains a site `x₀` for which the sum over the bonds that leave the set, of the coupling times the correlation of `x₀` with the inner end, is at most `1/2`.* For `κ < l b/2` this holds (`LGT.GroupElement.HasFiniteCriterion`, `hasFiniteCriterion_of_lt`). It is the only property of the deconfined phase that enters the estimate in section 7. If it holds for `κ`, then for every `0 ≤ κ' ≤ κ` with the same `M, R, 𝓜`, since these correlations increase with `κ` (`LGT.Z2.isGoodStep_mono`).

The dual Ising model has a spin on every cube; a plaquette is the bond between its two cubes, with the coupling `(1 - t)/(1 + t)`: `tanh(κΔ)` for a bond in space and `e^{-2bΔ}` for one in time.

## 3. From the levels to one mean

Let `⟨Z_e⟩_{u,h} = Tr(Z_e e^{-uH(κ,h)}) / Tr e^{-uH(κ,h)}`. By conjugation with `Π_e X_e` the sign of `h` can be changed (`LGT.Z2.hasFourLevels_neg`), so let `h ≥ 0`.

**Lemma 1 (levels from a mean).** *Assume there are `C, c > 0` with*

`|⟨Z_e⟩_{kL,s} - ⟨Z_e⟩_{L,s}| ≤ C e^{-cL}` *for all large `L`, all links `e`, `k = 1, 2, 3`, `0 ≤ s ≤ h₀`.* (3.1)

*Then Theorem A holds on `[0, h₀]`.* (`LGT.Z2.exists_hasFourLevels_of_timeStability`; `LGT.TraceSpectrum.exists_levels_of_mean`, `Net/TraceLevels.lean`.)

*Proof.* (a) At `h = 0` there is `E` with `Tr e^{-kL(H - E)} = 4 + O(L³ e^{-cL})` for `k = 1, 2, 3`: the four levels of the gauge theory give the lower bound; for the upper bound the trace is at most `(1 + e^{-2JkL})^{L²}` times the sum of the traces of the four dual Ising models (`LGT.Z2.trace_chargedMatrix_le`), and these are known.
(b) `∂_h log Tr e^{-kLH} = kL Σ_e ⟨Z_e⟩_{kL,h}`. So by (3.1) the change of `log Tr e^{-kLH}` between `0` and `h` is `k` times that of `log Tr e^{-LH}`, up to `O(h L³ e^{-cL})`. A linear function of `k` only shifts `E`. So (a) holds for `h ≤ h₀`, with another `E`.
(c) Let `y_i = e^{-L(x_i - E)}` for the eigenvalues `x_i`. The sums of `y_i`, `y_i²`, `y_i³` are within `δ ≤ 1/100` of `4`. Hence `Σ_i y_i (1 - y_i)² ≤ 4δ`, every `y_i` is close to `0` or `1`, and exactly four are close to `1`: `(1 - y_i)² ≤ 8δ` for these and `y_i ≤ 16δ` for all others (`LGT.TraceSpectrum.exists_card_eq_of_powerSums`). With `δ ≤ e^{-c'L}` the first gives the splitting and the second a gap of the order `c'`. ∎

No bound of `Σ_e Z_e` by the energy is used, and the number of the states does not enter.

**Lemma 2 (one box).** *Let `B_R` be the box with the side `2R` in space and time, and `e` a link in space in its middle. Let `⟨z_e⟩^{free}` be the mean in the classical model on `B_R`, and `⟨z_e⟩^{fix}` that with `z_ℓ = 1` for all links `ℓ` in the surface. If `⟨z_e⟩^{fix} - ⟨z_e⟩^{free} ≤ C e^{-cR}` for all large `R`, all `0 ≤ s ≤ h₀` and infinitely many `m`, then (3.1) holds.* (`LGT.Z2.hasTimeStability_of_boxDecay`, `Examples/Z2Square/ClassicalModel.lean`.)

*Proof.* By the product formula `⟨Z_e⟩_{u,s}` for integer `u` is the limit `m → ∞` of the mean of `z_e` in the classical model on the torus with `u(m + 1)` steps in time (`LGT.Z2.tendsto_stepMean`); the links in time come from `e^{ΔJA_v} = cosh(ΔJ)(1 + tanh(ΔJ) A_v)`, since `A_v` is a gauge transformation. By Griffiths' second inequality the mean on every torus that contains `B_R` is between the two means on `B_R`: lower the couplings outside to zero, or raise the fields in the surface to infinity (`LGT.SpinClusters.IsBox.coupledMean_mem_Icc`, `Net/BoxMeans.lean`). Take `2R + 1 ≤ L ≤ 2R + 2` and compare the tori with the times `L` and `kL`. ∎

The hypothesis of Lemma 2 is `LGT.Z2.HasBoxDecay`. The rest of the proof, up to section 8, is about it.

## 4. Random clusters

Declare every element `i` *open* or *closed*, and let `rk O` be the rank over `ℤ₂` of the sets `S_i`, `i ∈ O`. Give the set `O` of open elements the weight `Π_{i ∈ O} p_i Π_{i ∉ O} (1 - p_i) 2^{-rk O}`, with `p_i = 2t_i/(1 + t_i)`. Let `P` be this law for free links and `P'` that for fixed links in the surface (`p = 1` there).

**Lemma 3.** (`Net/SpinClusters.lean`, `Net/CubicOscillation.lean`.)

1. `⟨z_A⟩ = P(A ∈ span{S_i : i open})`, and `P(i open) = t_i/(1 + t_i) · (1 + ⟨z_{S_i}⟩)`.
2. Given all others, `i` is open with the probability `p_i` if `S_i` is in the span of the open sets and `p_i/(2 - p_i)` if not. So the law is positively associated, `P ≤ P'`, and the conditional laws increase in the values that are given (Holley).
3. *(Domination.)* Given the values of some elements: the open links are dominated by independent links with the probabilities `p_ℓ`; and, given in addition any condition on the links, the closed plaquettes are dominated by the closed plaquettes of the law with **all links closed**.
4. The closed plaquettes of the law without links are the open bonds of the random cluster model of the dual Ising model.

*Proof.* 1: write `1 + t z = (1 - t) + 2t · 1{z = 1}` and count the solutions. 2 and 3: the rank is submodular. 4: Kramers and Wannier. ∎

For `q(i) = P'(i open) - P(i open) ≥ 0` and a link `e` that is not in the surface, `⟨z_e⟩^{fix} - ⟨z_e⟩^{free} = q(e) (1 + t_e)/t_e`. **So it suffices to show `q(e) ≤ C t_e e^{-cR}`**, with the factor `t_e = O(Δ)`; the case `h = 0` follows by the limit `h → 0`, since the constants do not depend on `h`.

**Lemma 4 (decay of the dual model).** *Let `m ∈ 𝓜`, `α₁ = log 2/(M + R + 2)`. In every sub-box of every box, the correlation of two cubes in the dual Ising model with free boundary is at most `4 e^{-α₁ d}`, and that of a cube with the exterior, whose spins are fixed, at most `2 e^{-α₁ d}`, `d` the distance in blocks.* (`LGT.Z2.cubes_mean_le`, `LGT.Z2.exterior_mean_le`, `Examples/Z2Square/DualDecay.lean`.)

*Proof.* The inequality of Simon and Lieb, iterated with the set of 2.3. ∎

## 5. Good shells

The two kinds of elements interact through **linking** only. Let `A` be the open links and `D` the closed plaquettes, seen as bonds between cubes. A cycle `Γ` of open links lies in the span of the open plaquettes if and only if a surface with the boundary `Γ` meets every cycle of `D` an even number of times (`LGT.Linking.single_mem_openSpan_iff`, `Net/ClusterLinking.lean`).

Let `K ⊂ K'` be boxes, `K` in the interior of `K'`, and `Q = K' ∖ K` the shell. The *hull* of a cluster of links is the smallest box that contains it. The **combined cluster** of `K` is the smallest collection of clusters in `Q` with

1. the clusters of `A` with a vertex in `K`, and the clusters of `D` with a cube at a plaquette of `K`, are in it;
2. a cluster of `D` with a bond in the hull of a cluster of `A` in the collection is in it;
3. a cluster of `A` that contains a cycle, or a vertex in the surface of `K'`, is in it, if its hull contains a plaquette of `K` or a bond of a cluster of `D` in the collection.

`Q` is **good** if no cluster of the collection comes to the surface of `K'`, and no cluster of links joins two opposite faces of `K'` (`LGT.CubicCells.Reached`, `LGT.CubicCells.IsGood`, `Net/GoodShell.lean`).

Two cases show why the rules are needed. A loop of links in `Q` may surround `K` without touching it, while closed plaquettes leave `K` on one side of the loop and return on the other; so rule 3 counts plaquettes of `K`. And a line of links may cross `K'` between opposite faces while closed plaquettes run around it; this is the second condition.

**Lemma 5 (a good shell decouples).** *Let two configurations outside of `K` agree on `Q`, and let `Q` be good. Then the conditional laws in `K` are the same.* (`LGT.CubicCells.mean_congr_of_isGood`.)

*Proof.* The conditional law in `K` depends on the outside only through the space `U` of the chains on the links of `K` that are spanned by the open elements outside of `K` (`LGT.SpinClusters.mean_outerValues_congr`, `Net/OuterChains.lean`). Let `Γ ∈ U`. Close `Γ` by open links outside, and split the resulting cycle into the parts in the combined cluster and the others. A part `T` in the combined cluster has its ends in `K ∩ hull(T)`, a box, so it can be closed there, and the cycle bounds a surface in the hull of `T`, where by rule 2 all closed plaquettes belong to the collection. A part outside of the collection is, by rule 3, not linked with closed plaquettes of the collection; if it touches the surface of `K'`, its hull meets this surface in a connected set, since it does not meet opposite faces, and it can be closed there. So `U` is determined by the combined cluster, which is a function of the configuration in `Q`. The facts on boxes are that cycles bound surfaces inside of the box, and that the part of a box in the surface of a larger one is connected if it does not meet opposite faces (`Net/BoxCells.lean`). ∎

"Not good" is an increasing event in `A` and `D` (`LGT.CubicCells.IsGood.mono`).

## 6. Bad shells are rare

**Lemma 6.** *There are `h₁ > 0`, `C₀`, `c₀ > 0` such that for `0 < h ≤ h₁`, `m ∈ 𝓜`, boxes `K ⊂ K'` inside of any larger box that reach `k` and `2k` blocks to each side of a vertex, and all values of the elements outside of `K'`, the conditional probability that the shell is not good is at most `C₀ k³ e^{-c₀ k}`.* (`LGT.Z2.exists_hasRareBadShells`, `Examples/Z2Square/RareShells.lean`; `LGT.CubicCells.exists_notGood_le`, `Net/BadShellBound.lean`.)

*Proof.* **(1) A product law.** By Lemma 3.3 and the monotonicity, replace the law by independent links and, *independent of them*, the closed plaquettes of the dual model in `K'`, with everything outside of `K'` as one more vertex `o` (`LGT.CubicCells.mean_notGood_le`, `Net/BadShellLaw.lean`).

**(2) A shell that is not good is bad.** Let `ρ` be the integer part of `k/8`, `k ≥ 16` (for smaller `k` choose `C₀` large). If the shell is not good, one of these occurs (`LGT.CubicCells.isGood_of_not_isBad`, `Net/ShellChains.lean`; `LGT.Clusters.IsBad`, `Net/BadShell.lean`):

* (a) a cluster of links has a diameter of at least `ρ`;
* (b) the cluster of `o` comes to a depth of at least `ρ` in `K'`;
* (c) a cluster of closed plaquettes joins two blocks at a distance of at least `ρ`;
* (d) there is a chain of blocks from the surface of `K` to a distance of at least `ρ`, in which consecutive blocks are joined in turn by a cluster of closed plaquettes and by the hull of a cluster of links **that contains a link in space**.

In (d) only the clusters of links that contain a cycle are used, apart from the ends, and a cycle contains a link in space. This is where the small `h` enters.

**(3) Single steps.** Two blocks are joined by closed plaquettes with a probability of at most `C e^{-α₁ d}`, by Lemma 4 and since the `m + 1` cubes of a block are joined with a probability bounded from below, uniformly in `m` (`Net/PlaquetteSteps.lean`). A given link in space, open with the probability `O(hΔ)`, has a cluster that reaches a distance `d` with a probability of at most `C h Δ e^{-α d}`: a line in time ends at the rate `J`, and a link in space starts at the rate `O(h)` (`Net/BoxLinkSteps.lean`). Summed over the `O(1/Δ)` links in space of a block this is `ε e^{-α d}` with `ε = O(h)`.

**(4) Chains.** The clusters of a shortest chain are distinct. For events in distinct clusters the probabilities multiply: reveal the clusters one after the other; what remains is a law of the same kind on fewer elements (`LGT.Clusters.sum_successive_le`, `Net/DisjointClusters.lean`). This replaces the inequality of van den Berg and Kesten, which is not available for the dual model. So the probability of (d) from a given block is at most `Σ_r (C ε)^r e^{-c ρ} ≤ 2 e^{-cρ}` if `h₁` is small (`Net/ClusterChains.lean`, `Net/ChainDecay.lean`). For (a), (b), (c) use (3) once; a cluster without a link in space is a segment in time (`Net/LongClusters.lean`). The sum over the blocks gives `k³`. ∎

`h₁`, `C₀`, `c₀` depend on `J`, `b`, and on `κ` only through `M` and `R` (`LGT.Z2.exists_rareBadShellsWith`).

## 7. One scale, and the induction

**Lemma 7 (one scale).** *For a box that reaches `s` blocks to each side of its middle, let `φ(s)` be the largest change of the mean of `z_{S_i}`, `i` an element in the middle, without the coupling of `i`, between free and fixed links in the surface. For `m ∈ 𝓜` and all `h ≥ 0`*

`φ(s) ≤ 3(2s + 1)³ h + (1 + e^{2J})(2s + 1)² e^{-2Js} + 8 e^{-α₁ s}`.

(`LGT.Z2.oscillation_le`, `Examples/Z2Square/OneScale.lean`.)

*Proof.* A mean is a quotient of sums over sets `f` of elements with a given boundary mod 2. The sets that contain a set `F` weigh at most `Π_{i ∈ F} t_i` times all sets without boundary (`Net/LinkRemoval.lean`). With fixed links in the surface, a set `f` that uses an inner link uses a link in space, or half of a line in time from the surface to the height of the middle (`Net/InnerLinks.lean`). So all inner links can be taken away at the price of the first two terms. If `i` is a link, its mean is at most this price. If `i` is a plaquette, only plaquettes are left, and by duality the mean is `(1 - μ)/(1 + μ)`, `μ` the correlation of the two cubes at `i` in the dual model, for free and fixed links with and without the exterior `o`. The two values of `μ` differ by at most the correlation of a cube with `o`, and Lemma 4 applies (`Net/MeanDuality.lean`, `Net/OneScale.lean`). ∎

Around a cell `i` with depth `d(i)` let `K_j` be the box that reaches `2^j s` blocks to each side, `Q_j = K_{j+1} ∖ K_j`, `j < n`, with `n` the largest number for which `K_n` is inside of the box. Let `w_i = t_i(1 - t_i) = O(Δ)`; the sum of `w_i` over a block is `O(1)`. Let `ε_j` be the bound of Lemma 6 for `Q_j`, or `1` if that is smaller.

**Lemma 8 (induction).**

`q(i) ≤ w_i φ(s) [ Σ_{j<n} (Π_{l<j} ε_l) Σ_{i' ∈ Q_j} q(i') + Π_{l<n} ε_l ]`. (7.1)

(`LGT.SpinClusters.mean_sub_mean_le_of_shells`, `Net/ShellIteration.lean`.)

*Idea.* Reveal configurations `O ⊆ O'` of the two laws from outside inwards. Given everything outside of `K_0`, the probability that `i` is open increases by at most `w_i φ(s)` (Lemma 3.1, 3.2). If `O` and `O'` agree on a good shell `Q_j`, the laws in `K_j` agree by Lemma 5. So if they differ just outside of `K_0`, then all shells inside of some `Q_j` are not good, and `O`, `O'` differ on `Q_j`, or `j = n`. The first has the conditional probability `Π_{l<j} ε_l`, by Lemma 6 for one shell after the other, and `i' ∈ Q_j` differs with the probability `q(i')`. *In Lean* no coupling is constructed: by induction on `n`, from inside outwards, the difference of the means of a function is bounded by the mean, in the larger law, of an increasing bound of its increments (`mean_sub_mean_le_of_increment`). ∎

**Proposition 9.** *There are `h₀, C, c > 0` with `q(i) ≤ C w_i e^{-c d(i)}` for all cells `i` that are not links in the surface, for every box, `m ∈ 𝓜` and `0 < h ≤ h₀`.* (`LGT.Z2.exists_cellDecayWith_of_criterion`; `LGT.CubicCells.openProb_sub_le_exp_depth`, `Net/ShellScales.lean`.)

*Proof.* (7.1) is a system of linear inequalities for `q`, with `q(i) ≤ w_i` to start with. If `q(i') ≤ A w_{i'} e^{-θ d(i')}`, the sum in (7.1) is at most `A e^{-θ d(i)} Σ_j (Π_{l<j} ε_l) · C(2^j s)³ e^{Cθ 2^j s}`. For `s ≥ s₀` we have `Π_{l<j} ε_l ≤ e^{-(c₀/2)(2^j - 1)s}`, so for `θ ≤ θ₀` this sum is at most `C s³ e^{Cθs}`. If

`φ(s) · C s³ e^{Cθs} ≤ 1/2`, (7.2)

the constant `A` improves by the factor `1/2` until it is of the order `e^{θs}`, and the last product in (7.1) is `O(e^{-θ d(i)})` too. For (7.2) choose first `θ` small compared with `J` and `α₁`, then `s` so large that the last two terms of `φ(s)` satisfy it with `1/4`, then `h₀` so small that the first term does. ∎

With `i = e` and `w_e ≤ t_e` this is the hypothesis of Lemma 2 (`LGT.Z2.exists_hasBoxDecay_of_criterion`). **This proves Theorem A.**

## 8. The rest of the diagram

**Rectangle.** In Proposition 9 the constants depend on `κ` only through `M`, `R`, `𝓜` and an upper bound of `κ`. By 2.3 they serve for all `0 ≤ κ ≤ κ₀`, and so does `h₀` (`LGT.Z2.exists_hasBoxDecay_of_criterion_uniform`). `C, c, g, L₀` in the definition of order may depend on `κ`.

**Duality.** The Hadamard matrix at every link, followed by the map from the links to the links of the dual lattice, is a unitary operator `D` with `H_{h,J,b,κ} D = D (H_{κ,b,J,h} + (h - κ)·2L²)`, for every `L ≥ 1` (`LGT.Z2.twoFieldHamiltonian_dualEquiv`). This gives the second axis in Theorem B, and the sign of `κ`.

**Strong fields.** The rotation of every link that maps `-κX - hZ` to `√(κ² + h²) diag(-1, 1)` keeps `W_p` and `A_v` products over four links. Each link is in at most four of them, and the theorem of the library on weakly coupled systems applies (`LGT.QubitField.exists_gap`, `Reduction/QubitFieldGap.lean`). Four levels with exponentially small distances contradict one ground state with a uniform gap (`LGT.Z2.HasUniqueGap.not_hasTwoFieldOrder`).

**Charges.** On a finite graph let `(U φ)(m, g) = φ(m · g)`, `m · g` the gauge transformation of the links `g` by the matter configuration `m`. `U` is injective, its range is the space of the gauge-invariant states, `‖U φ‖² = 2^{|V|} ‖φ‖²`, and `H_H U = U H` (`LGT.Z2.range_unitaryGauge`, `LGT.Z2.sum_norm_sq_unitaryGauge`, `LGT.Z2.hamiltonian_unitaryGauge`, `Examples/Z2Square/HiggsModel.lean`). `H_H` is an instance of the Kogut–Susskind Hamiltonian with matter of the library. Theorem C follows from Theorem B.

**The gap on the way.** For fixed `L` the two lowest energies are continuous in `(κ, h)`. Their distance is at most `2C e^{-cL}` at a point with order and at least `|q|` at `q`, so it takes every value between them on a connected set. For the second statement of Theorem D cover the compact set `S` by finitely many neighbourhoods with uniform constants and take `δ` below all their `g` and `L` large. ∎

## 9. Local indistinguishability around both axes

Four levels that are close can also come from a broken symmetry. What tells the two apart are the matrix elements of local operators between the four states. Let `𝒜_r` be the algebra that is generated by `Z_e` and `X_e` for the links `e` in a square of side `r`, that is, all operators on these links.

**Theorem E.** Let `0 ≤ κ₀ < l b/2`, `J > 0`. There is `h₀ > 0` such that for all real `|κ| ≤ κ₀`, `|h| ≤ h₀` and all large `L` there are four *orthonormal* eigenvectors `ψ_i` as in the definition of order, and for every `r`, every square of side `r` and every `O ∈ 𝒜_r` there is a number `z` with

`|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ ‖O‖ C_r e^{-c_r L}` for all `i, j`, if `L ≥ L_r`. (9.1)

`C_r, c_r > 0, L_r` depend on `r`, but not on `L`, `O` and the place of the square; the `ψ_i` do not depend on `r` and `O`. *(`LGT.Z2.exists_twoFieldLocalOrder_rectangle`, `Examples/Z2Square/LocalOrderPhases.lean`; for one `κ > 0` with constants common to all `|h| ≤ h₀`: `LGT.Z2.exists_stableLocalOrder`, `Examples/Z2Square/StableLocalOrder.lean`.)*

Call a point `(κ, h)` *locally ordered* if it has four levels, a gap and (9.1). **Corollary.** The interior of the set of these points contains both segments of Theorem D, `h = 0`, `|κ| < l b/2` and `κ = 0`, `|h| < l J/2`. The set is contained in the region with order, so it has no point in the strong fields, and it has the symmetries of that region. *(`LGT.Z2.exists_twoFieldLocalPhases`.)*

For steps 1 to 5 let `κ > 0`, `h > 0`.

*Step 1: products are enough.* The products `O = Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with `G`, `F` in the square span `𝒜_r`, since they are closed under multiplication up to signs. They are orthogonal for the trace, so the coefficients of an operator are at most its norm, and there are at most `4^{2r²}` of them (`LGT.Z2.exists_eq_squareOperator`, `Examples/Z2Square/SquareAlgebra.lean`). So let `O` be such a product, a real matrix.

*Step 2: from traces at two times to the four states.* Let `T = e^{-LH}`, `E_i` the energies and `O_{ij}` the matrix elements in the basis of the real eigenvectors. For every number `z`

`Σ_{ij} e^{-L(E_i + E_j)} (O_{ij} - z δ_{ij})² = Tr(O T Oᵀ T) - 2z Tr(O T²) + z² Tr T²`.

For `z = Tr(O T²)/Tr T²` the right side is `Tr T²` times the *variance* `V = Tr(O T Oᵀ T)/Tr T² - z²`. All terms on the left are nonnegative. By Lemma 1 the four low levels have weights of order one relative to `Tr T²`, so `(O_{ij} - z δ_{ij})² ≤ 20 V` for them. The dimension of the space does not enter (`Matrix.IsHermitian.sq_element_le`, `Net/LevelBlocks.lean`). It remains to show `V ≤ C e^{-cL}`.

*Step 3: operators as functions of cells.* In the classical model of section 2, on the torus with the time `2L`, `Z_e` at a given time is the spin of a link. `X_e` between two time slices reverses the sign of the coupling `t = e^{-2κΔ}` of the plaquette `p` above `e`, so it is the factor `(1 - t s)/(1 + t s)`, `s = z_{S_p}`. This factor is `(1 - t)/(1 + t) = O(Δ)` for `s = 1` and of the order `1/Δ` for `s = -1`. Now use the random clusters: *given the spins*, an element `i` with `s_i = z_{S_i} = 1` is open with the probability `p_i = 2t_i/(1 + t_i)`, and one with `s_i = -1` is closed, independently for all `i`. Hence

- `s_i` is the conditional mean of `f_i = 1/t_i` if `i` is open, `-1` if `i` is closed;
- `(1 - t_i s_i)/(1 + t_i s_i)` is that of `g_i = (1 + t_i)/(1 - t_i)` if `i` is closed, `-1` if `i` is open.

So the mean with `O` inserted is the mean of a function `φ` of the states of at most `|G| + |F|` cells, a product of factors `f_i` for `e ∈ G` and `g_i` for `e ∈ F` (`LGT.SpinClusters.mean_insertion`, `Net/ClusterInsertion.lean`).

*Why the bound does not blow up for `Δ → 0`.* The values `1/t_i` and `(1 + t_i)/(1 - t_i)` are of the order `1/Δ`, but they are taken with probabilities of the order `Δ`: whatever the states of all other elements are, `i` is open with a probability of at most `p_i ≤ 2t_i` and closed with a probability of at most `1 - t_i`. So the conditional mean of `|f_i|` and of `|g_i|` is at most `3`, and

`E[|φ| | any other elements] ≤ 3^{|G| + |F|}` (9.2)

uniformly in `Δ` (`LGT.SpinClusters.mean_abs_insertion_le`).

*Step 4: the limit.* Let `φ` be the function for `O` at the time `0` and `φ'` that for `Oᵀ` at the time `L`. For `m → ∞` the means of `φ φ'`, `φ`, `φ'` converge to `Tr(O T Oᵀ T)/Tr T²`, `z` and `z`. So `V` is at most every bound for the covariance `E[φφ'] - E[φ] E[φ']` that holds for infinitely many `m` (`LGT.Z2.variance_le`, `Examples/Z2Square/InsertedTrace.lean`; the factors `Z_e` and `X_e` of one operator are one step apart, which does not matter in the limit).

*Step 5: the covariance.* Let `B` be a box in the torus around the square at the time `0`, with sides of about `L`, that does not contain the cells of `φ'`. Then `E[φ φ'] = E[φ' E[φ | elements outside of B]]`. Let `K` be a ball of a fixed radius that contains the cells of `φ`. Put shells around `K` inside of `B`, as in section 7. If the elements outside of `B` are changed, the conditional mean of `φ` changes only if the change reaches `K`: a good shell on which nothing changes decouples `K` from everything outside, also from the rest of the torus (section 5), bad shells are rare for all values outside (section 6), and a cell `i` in a shell at the depth `d` notices the surface of `B` with a probability of at most `C c_i e^{-θd}` (section 7). By (9.2) the change is at most `3^{|G|+|F|} C e^{-cL}`. So the covariance is at most `3^{2(|G|+|F|)} C e^{-cL}` (`LGT.Z2.exists_cell_covariance_le`, `Examples/Z2Square/CellCorrelation.lean`; `Net/InnerBox.lean`, `Net/InnerShells.lean`).

*Step 6: all fields.* The bound for the variance is the same for all `κ ∈ (0, κ₀]` and `h ∈ (0, h₀]`. For fixed `L` the variance is continuous in `κ` and `h`, which gives `κ = 0` and `h = 0`, where `t = 1` for some cells and step 3 does not apply. The unitary operator `Π_e X_e` changes the sign of `h` and maps `Z_e` to `-Z_e` and `X_e` to `X_e`. The unitary operator `D` of section 8 exchanges the fields and the couplings. It maps `X_e` to `Z_{e*}` and `Z_e` to `X_{e*}`, `e*` the link of the dual lattice that crosses `e`, so an operator on a square of side `r` to one with the same norm on a square of side `r + 1` (`LGT.Z2.dualEquiv_linkX`, `LGT.Z2.dualEquiv_linkZ`, `LGT.Z2.HasTwoFieldLocalOrder.dual`). With both operators the sign of `κ` changes, too, and the corollary follows for the other axis. ∎

**Theorem F (dynamical charges).** Theorem E and its corollary hold for the gauge theory with charges on its gauge-invariant states, for *all* operators on the matter and the links of a square of side `r`, generated by `σ^x_v`, `σ^z_v`, `X_e`, `Z_e`, gauge invariant or not. *(`LGT.Z2.exists_higgsLocalPhases`, `Examples/Z2Square/HiggsLocalOrder.lean`.)*

*Proof.* Let `U` be the map from the unitary gauge of section 8, `(U φ)(m, g) = φ(m · g)`, and `(P Ψ)(g) = 2^{-|V|} Σ_m Ψ(m, m · g)`. Then `P U = 1` and `⟨U φ, Ψ⟩ = 2^{|V|} ⟨φ, P Ψ⟩`. So `O` between gauge-invariant states has the matrix elements of `O' = P O U` between states of the links, up to the normalization, and `‖O'‖ ≤ ‖O‖` by the inequality of Cauchy and Schwarz. `O'` is local: let `O` be a product of the generators, `(O Ψ)(m, g) = α(m) σ(g) Ψ(m q, g f)` with `α` a character of the configurations of the matter, `σ` a product of the signs of some links, and flips `q`, `f`. The action `m · g` is `g` times the coboundary `m · 1`, so

`(O' φ)(g) = (2^{-|V|} Σ_m α(m) σ(m · 1)) σ(g) φ(g f (q · 1))`.

The factor in front is a number, `1` for a gauge-invariant product and `0` otherwise. `q · 1` flips the links at the vertices where `q = -1`, which are in a square of side `r + 1`. Now apply Theorem E to `O'`. (`LGT.Z2.restrictOperator_mem`, `LGT.Z2.hasNormLE_restrictOperator`, `LGT.Z2.higgsInner_unitaryGauge`; that the number is `0` or `1` is not needed and not stated in Lean.) ∎

*The order of the constants.* First `κ₀`. `h₀` is that of the induction of section 7, for one scale `s`; it does not depend on `r`. Only then `r` is given, and with it the radius of `K`, `C_r`, `c_r` and `L_r`. No new smallness of `h` is needed for large `r`, since the first shells around `K` need not have a small influence, only the last ones.

*Limits.* The constants depend on `r`, so (9.1) says nothing about regions with a size proportional to `L`.

## 10. What is used, and what is not proved

**From the literature.** No statement of the literature is assumed; everything used is proved in the library. The methods are standard: the inequalities of Griffiths, Holley and Simon–Lieb, random clusters for the Ising model and its duality. The input 2.3, the finite criterion up to the critical point, is a result of the library for the dual quantum Ising model; the corresponding sharpness theorem is in arXiv:0901.0328. The duality of the diagram (arXiv:0804.3175, lines 262–269, for the classical model) and the absence of a phase boundary between the confinement and Higgs regions (E. Fradkin, S. H. Shenker, Phys. Rev. D 19, 3682 (1979), abstract) were known. Two searches found no theorem on the stability for all `κ < l b/2`, which is no evidence that there is none.

**Not proved.**

* A value of `l`, `h₀` or `κ₁`. `h₀` may tend to zero as `κ₀ → l b/2` or `J → 0`.
* That the gap closes at a fixed point for `L → ∞`, or that an energy is singular, at the boundary of the region with order. In Theorem D the point may depend on `L`.
* Anything about the parameters between the neighbourhood of the axes and the strong fields, in particular the self-dual line `κ = h` for `b = J`, where Monte Carlo data for the classical model show a first-order transition on a part of the line (arXiv:0804.3175, Fig. 1).
* That there is no order for `κ ≥ l b/2` and small `h ≠ 0`. For `h = 0` this is a theorem in the gauge theory.
* (9.1) for regions with a size proportional to `L`, and any order parameter that distinguishes the regions for `h ≠ 0`.
* Three space dimensions, other groups, fermions, static charges in addition to the dynamical ones.

## 11. Where a reader might look first for an error

1. The definition of order, `LGT.Z2.HasFourLevels`, and the Hamiltonian, `LGT.Z2.twoFieldHamiltonian`. A second description of the Hamiltonian as an explicit sum of products of Pauli matrices is `LGT.Z2.linkEquiv_twoFieldHamiltonian`.
2. Section 5: the rules of the combined cluster. This is the only point where the geometry of three dimensions enters.
3. Section 6, step (1): the links and closed plaquettes are dominated by an *independent* pair, although they are not independent.
4. Section 7: the quantifiers. `s` is chosen before `h₀`, and Lemma 6 is used with `h₁`, which does not depend on `s`.
