# Topological order up to the critical point for every finite abelian group: an assessment

**Status.** December 2026. A plan with proofs in outline; section 2 (sharpness) is proved in Lean, and section 3.3: topological order at `h = 0` up to the critical point, with the `q²` levels, the gap and local operators, for every finite abelian group (`LGT.AbelianPotts.exists_criticalCoupling`), the gapped state of the infinite plane (`LGT.AbelianPotts.exists_planeState`), and that there is no order above the critical point (4.2, `LGT.AbelianPotts.exists_criticalCoupling_iff`). Nothing else in this note is in Lean unless a Lean name is given, and no independent reader has checked it. *Claim* means: I have an argument on paper, given here in short form. *Open* means that I have none.

**Answer in short.** I found no step of the `ℤ₂` proof that fails for a finite abelian group `G`. The step that looked critical, the decoupling by good shells, survives with `G`-valued chains (3.2). Two steps need another proof, not another notation: the sharpness (section 2) and the insertion of local operators (3.4). Three things are weaker than for `ℤ₂`: only one sign of the fields is covered; above the critical point topological order is excluded, but there is no string tension; nothing is said at the critical point.

## 1. The model, and which properties of `G` enter

`q = |G|`, `Ĝ` the group of the characters, on the `L × L` torus, in lane A's notation (`large_group_quantum_transition.md`):

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, (1.1)

`P_e` the projection on the uniform state of the link, `Q_p` on trivial holonomy, `R_v` on the states that are invariant under the gauge transformations at `v`, `P'_e` on the trivial value of the link. For `h = 0` and `R_v = 1` this is the pure gauge theory. For `ℤ₂` it is the model of `z2_two_fields.md` with half the couplings. The Fourier transform on every link maps the model for `G` to that for `Ĝ` on the dual lattice, with `a ↔ h` and `b ↔ J`.

**Random clusters.** With time steps `Δ = 1/(m + 1)` every term gives an element `i` of the lattice in space and time, a plaquette or a link, with a subgroup `K_i` of the configurations `g` of the links: trivial holonomy, or trivial value. A set `O` of open elements has the weight `Π_{i ∈ O} p_i Π_{i ∉ O} (1 - p_i) · N(O)`, `N(O) = |⋂_{i ∈ O} K_i|`. This is `LGT.RandomCluster.weight`, which is in the library **for arbitrary subgroups of a finite abelian group**, with stochastic domination. All weights are positive. The condition of Fortuin, Kasteleyn and Ginibre is `|K| |K'| ≤ |K ∩ K'| |K + K'|`. Given all others, `i` is open with the probability `p_i/(p_i + (1 - p_i) d)`, where `d ∈ {1, …, q}` is the order of the group of the values that `i` still can take. So everything lies between `p/(p + (1 - p)q)` and `p`, uniformly in `m`.

**`N(O)` is a power of `q` only without open links.** If only plaquettes are open, `N(O)` is a constant times `q^{k}`, `k` the number of the clusters of the closed plaquettes as bonds of the dual lattice (on the torus up to the windings). This is the random cluster model of the Potts model. With open links the count depends on the group: if the open links are the boundary of a Möbius band of open plaquettes, its middle line `c` has only the condition `2 g(c) = 0`, with 2 solutions for `ℤ₄` and 4 for `ℤ₂ × ℤ₂`. *So for `h = 0` the theory depends on `q` only, for `h > 0` on `G`.* For `G = 𝔽_p^r` all counts are dimensions over the field `𝔽_p` times `r`, which is close to the present Lean files; for `ℤ₄` one needs orders of groups.

## 2. Sharpness

**The source.** H. Duminil-Copin, A. Raoufi, V. Tassion, arXiv:1705.03104. I read in it the theorem on decision trees (`thm:OSSS`), the lemma on differential inequalities (`lem:technical`) and the proof of the main theorem (`thm:RCM`).

*Theorem (loc. cit.).* `Var(f) ≤ Σ_e δ_e(f, T) Cov(f, ω_e)` for a monotonic measure on `{0,1}^E`, `E` finite, `f` increasing with values in `[0, 1]`, `T` a decision tree and `δ_e` the probability that it asks for `e`.

**What it gives here.** The dual model has bonds in space, open with probability `O(aΔ)`, and in time, closed with probability `O(bΔ)`. Let `Λ_n` be the box that reaches `n` blocks (units of time and space) from the middle, and `θ_n = P_{Λ_{2n}}(0 ↔ ∂Λ_n)` with wired boundary.

* *Claim 2.1.* Along `a = e^t`, `b = e^{-t}`, `t` in a compact interval, `θ_n' ≥ c (n/Σ_n) θ_n`, `Σ_n = Σ_{k<n} θ_k`, with `c > 0` **that does not depend on `m`**. *Reason:* the derivative in `t` is `Σ_e c_e Cov(1{0 ↔ ∂Λ_n}, ω_e)`. The factor `c_e` is about `1/a` for a bond in space and `1/b` for one in time, bounded from below uniformly in `m`. This is why both couplings have to move: with `a` alone the covariances of the bonds in time are missing. `1 - θ_n ≥ 1 - θ_1` is bounded from below, since the line of `0` is cut above and below, without a bond in space between, with a probability that does not depend on `m`. The exploration from `∂Λ_k`, `k` a random number of blocks, has the revealment `O(Σ_n/n)` as in the source. The critical value depends on `a/b` only, by the scaling of the time.

**In Lean (step (a) of the plan).** The inequality is `LGT.DecisionTree.variance_le` (`Net/DecisionTree.lean`), for positive weights on the subsets of a finite set, with the constant one; positivity is a restriction compared with the source and holds here. The proof is an induction over the tree on conditional means, without sequences of uniform random variables. The exploration of clusters is `LGT.DecisionTree.card_mul_variance_le` (`Net/ClusterExploration.lean`). For random clusters of subgroups the derivative in the couplings and the inequality `θ' ≥ c (|K₀|/M) θ (1 - θ)` are `LGT.RandomCluster.hasDerivAt_mean` and `LGT.RandomCluster.exists_deriv_mean_ge` (`Net/ClusterDerivative.lean`); there `M` is a bound for the sum over `k ∈ K₀` of the revealments, and `c` a lower bound for `a_e'/a_e`, `a_e` the odds of `e`. **Claim 2.1 itself** is `LGT.HomogeneousClusters.exists_deriv_radiusProb_ge` (`Net/HomogeneousClusters.lean`), for the random clusters with any finite abelian group on any finite graph with a real-valued distance `ρ` for which the ends of a bond have at most the distance one and `θ_n` is the same for all vertices: `θ_n' ≥ (c/18) (n/Σ_n) θ_n (1 - θ_n)` if `a_e'/a_e ≥ c`. It includes the bound of the revealment below, with shells `k ≤ ρ < k + 1` in place of spheres, so the counting is slightly different. The number of the vertices in a ball does not enter, which is the uniformity in `m`. The torus in space (any dimension) and time with `τ` steps in a unit of time is `Net/SpaceTimeTorus.lean`: `1 - θ_1 ≥ (b/(q + b))² e^{-6da}` for all `τ ≥ 1` (`LGT.SpaceTime.one_sub_radiusProb_one_ge`), the inequality 2.1 along `a e^t`, `b e^{-t}` (`LGT.SpaceTime.exists_deriv_curveProb_ge`), and the lower bound of 2.4 above a point where the decay is at most a power (`LGT.SpaceTime.exists_curveProb_ge`).

*The revealment in anisotropic boxes.* The vertices are `x = (y, t)`, `y ∈ ℤ²`, `t ∈ ℤ` a number of steps. Let `|x| = max(|y₁|, |y₂|, |t|/(m + 1))`, a real number, and `Λ_k(x) = {x' : |x' - x| ≤ k}` for integers `k`, with the boundary `∂Λ_k(x)` the vertices with `|x' - x| = k`. The law is invariant under *single* steps in time, so `P^{wired}_{Λ_{2k}(x)}(x ↔ ∂Λ_k(x)) = θ_k` **for every vertex `x`**, also in the middle of a block; blocks enter only as the unit of the length `k`.

* `θ_k` decreases with `k`: the box with the wired boundary grows, and the event gets smaller.
* Explore from `∂Λ_k = ∂Λ_k(0)` inside of `Λ_n`, `1 ≤ k ≤ n`. An element is asked for only if one of its ends `x ∈ Λ_n` is joined to `∂Λ_k`. Let `j` be the integer part of `| k - |x| |`. For the vertices `z` of `∂Λ_k` we have `|z| = k`, at the faces in space and in time, so `|z - x| ≥ j`, and `x` is joined to `∂Λ_j(x)`. Here `x` may be in the middle of a block; only the integer part of the distance is lost.
* Let `i = min(j, ⌊n/2⌋)`. Then `Λ_{2i}(x) ⊂ Λ_{2n}`, and by domination the probability in `Λ_{2n}` is at most `θ_i`.
* For a given `x` each value of `j` occurs for at most two `k`. So `Σ_{k=1}^n P(x ↔ ∂Λ_k) ≤ 2 (Σ_{i ≤ n/2} θ_i + (n/2 + 1) θ_{⌊n/2⌋}) ≤ C Σ_n`, for `n ≥ 2`, since `θ` decreases. The number `C` depends on nothing.
* An element has two ends, so the mean over `k` of the revealment is at most `2C Σ_n/n`, for elements in space and in time alike, uniformly in `m`.

**What replaces the finite criterion.** The lemma of the source is for one infinite system and gives rates that depend on it. For `m → ∞` one needs a condition that is uniform in `m`. An earlier version of this note used a criterion `FC` for the crossing of one box and a comparison of blocks for the decay (claims 2.2 and 2.3). This is not needed: the inequality 2.1 alone gives the decay from a number at one distance, by an iteration over scales.

* *Claim 2.2 (one small number is sufficient). In Lean:* `LGT.UniformSharpness.exists_decay` (`Net/UniformDecay.lean`). Given the constant `c` of 2.1 and `δ > 0` there is `K > 0`, and for every `N ≥ 1` a rate `c' > 0`, such that for every sequence `θ_n(t)` with values in `[0, 1]`, decreasing in `n`, with `θ_0 = 1` and 2.1 on `[t₁ - δ, t₁]`: if `θ_N(t₁) ≤ 1/(K N)`, then `θ_n(t₁ - δ) ≤ e^{-c' n}` for all `n`. *Reason:* at the scale `N_j` let `θ_{N_j} ≤ 1/A_j`. Then `Σ_n ≤ N_j + n/A_j`, so for `n = N_{j+1}`, about `A_j N_j`, the ratio `n/Σ_n` is at least `A_j/2`, and a step of the length `δ_j` in `t` gives `θ_n ≤ e^{-c δ_j A_j/2}`. The lengths `δ_j` can be summable because `A_j` grows fast. At the end `Σ_n` is bounded, and one more step gives an exponential.
* *Claim 2.3 (it is monotone). In Lean:* `LGT.SpaceTime.Decays.mono`.
* *Claim 2.4 (it is sharp). In Lean:* `LGT.SpaceTime.exists_longRange_of_not_decays` (`Net/SpaceTimeSharpness.lean`). Here `Decays(t)` means, with the couplings `α e^t` and `β e^{-t}`:

> there is `c > 0` such that for infinitely many `m` and for all `n`: `θ_n ≤ e^{-c n}`.

  Here `θ_n` is that of any torus that is large compared with `2n`: `2(2n + 1)` is less than the length in space, and `2(2nτ + 1)`, `τ = m + 1`, less than the number of time steps. It is the same for all of these: `LGT.SpaceTime.radiusProb_eq_of_isLarge` (`Net/SpaceTimeBox.lean`), since the wired set can be replaced by one vertex.

  *Theorem.* If `Decays(t)` does not hold, then for every `t' > t` and every `n`, for all large `m`, `θ_n(t') ≥ c₁ (t' - t)`. The number `c₁ > 0` depends on `q, α, β, t'` and the dimension only. *Reason:* let `δ = (t' - t)/3`, `K` the number of 2.2 and `N` that of `LGT.UniformSharpness.exists_forall_ge` for `C = 1/K`, a power `p = 1` and the interval `[t + δ, t']`; `N` depends on `n`, not on `m`. If `θ_N(t + δ) ≤ 1/(K N)` for infinitely many `m`, then 2.2 gives `Decays(t)`. So `θ_N(t + δ) > 1/(K N)` for all large `m`, and the second half gives the bound.

**The critical point.** *In Lean:* `LGT.SpaceTime.exists_criticalPoint` (`Net/SpaceTimeCritical.lean`). In every dimension `d ≥ 1` of space there is a real number `t_c` such that `Decays(t)` holds for `t < t_c`, and for `t > t_c` it does not, and `θ_n(t) ≥ c (t - t_c)` in the sense of 2.4, `c > 0` independent of `n` and `m`.

* *Small `t`:* `θ_1 → 0` uniformly in `m`, by the bound on `1 - θ_1`; then 2.2 with `N = 1`.
* *Large `t`:* `LGT.SpaceTime.half_le_curveProb` (`Net/SpaceTimePeierls.lean`), `θ_n ≥ 1/2` for all `n` and `m`. In a plane of space and time take blocks of one unit of time. A column of the length one has a closed bond with at most the probability `|G| b/q`, and all bonds in space between two neighbouring columns of this length are closed with at most the probability `|G|/a`, both uniformly in `m` and given all others. Peierls' bound of the library for the periodic square lattice does the rest.

**The other side.** 2.4 is a statement with wired boundary. It does not give order on the torus at once, see 4.2.

## 3. The steps of the `ℤ₂` proof

### 3.1 The list

Numbers as in `z2_two_fields.md`.

| Step | uses `ℤ₂` through | for `G` |
|---|---|---|
| levels at `h = 0` | dual Ising model, Simon and Lieb | *other proof, simpler*: 3.3 |
| Lemma 1 | sectors `A_v = ±1` | same; a charge at `v` has `q - 1` values. `\|Tr_ρ\| ≤ Tr_0` for the charges `ρ`, since traces with a gauge transformation inserted are sums of nonnegative terms |
| Lemma 2 | Griffiths | `⟨P'_e⟩ = E[1/d_e(O)]`, `1/d_e` increasing in `O`; domination |
| Lemma 3 | rank mod 2 | `N(O)`; 3.4 there is exactness of the chains of a box with coefficients in `Ĝ` |
| Lemma 4 | Simon and Lieb | Claims 2.2 to 2.4. Two cubes joined without the exterior: reveal the cluster of the exterior first, then compare with a larger wired box |
| Lemma 5 | cycles mod 2 | 3.2 |
| Lemma 6 | nothing else | same: it is about clusters of graphs, single steps and domination |
| Lemma 7 | expansion in `t_i`, Ising duality | *other proof*: without an open link in space in the box, a segment in time that does not join the two opposite faces can be removed by a gauge transformation; the rest is `P(cube ↔ exterior)` |
| Lemma 8 | formula for `P(i open)` | with `μ₀ = E[1/d_i]`, `P = pμ₀/(pμ₀ + 1 - p)`; the derivative is at most `q² p(1 - p)` |
| Proposition 9, order of constants | nothing | same |
| section 8, other axis | Hadamard | Fourier transform, `G ↔ Ĝ`; both have the same `a_c/b`, since it depends on `q` only |
| section 8, sign of the fields | `Π X_e`, `Π Z_e` | **fails**: 3.5 |
| section 8, strong fields | qubits | the operator `-aP - hP'` on one link has one lowest level and a gap of the order `√(a² + h²)/√q`; the expansion of the library is for qubits and has to be stated for `q` levels |
| section 9, traces at two times | real symmetric matrices | hermitian ones |
| section 9, operators as functions of cells | two values of `z_{S_i}` | *other proof*: 3.4 |
| Theorems F, G | qubits, `[X, Z]` | clock and shift operators; no new idea |

### 3.2 The critical one: good shells

**Claim 3.1.** *Lemma 5 holds for every finite abelian `G`, with the same definition of a good shell.*

Write the conditions on the links by duality: `K` knows the outside only through the group `U` of the `Ĝ`-valued chains `Γ` on the links of `K` for which there are a chain `γ` on the open links outside and a chain `s` on the open plaquettes outside with `Γ + γ = ∂s`. Indeed `N` factorizes into a part that depends on the outside and `|H ∩ ⋂_{i ∈ O ∩ K} K_i|`, `H = U^⊥`.

*Linking.* Let `z = ∂s₀` in a box. Then `z` bounds a chain of open plaquettes if and only if there is a `Ĝ`-valued function `c` on the cubes with `c(x') - c(x) = -s₀` on every closed plaquette, up to the sign of the orientation. This can be solved if and only if the sum of `s₀` along every closed path of closed plaquettes vanishes. No field is needed, only that every cycle in a box bounds.

*The cutting.* A chain `γ` is the sum of its restrictions `T` to the clusters of links. The boundary of `T` is a function on vertices with the sum zero, since `T` is a chain on a connected graph. This is all that is used to close `T` in a box or in a connected part of a surface. The rest of the proof speaks about hulls and clusters and not about coefficients: a closed path of closed plaquettes is in one cluster, and this cluster is either in the collection, then the removed parts are not linked with it, or not, then the parts that are kept are not.

*Test.* Boxes `K` of `3³` vertices in `K'` of `7³` in a system of `9³`, random open links and closed plaquettes; two random configurations outside of `K'` for each shell. In 429 good shells, in all of which the combined cluster was not empty, `U` was the same for both, with coefficients mod 3 and mod 2. In 67 of 174 shells that were not good it was different mod 3. This is a test in small boxes, not a proof; `ℤ₄` was not tested.

*In Lean (the decoupling, for every abelian group).* Let the open links and the closed plaquettes of two configurations agree in a good shell between `K` and `K'`. Then the chains on the links of `K`, with coefficients in an arbitrary abelian group, that are the sum of a chain on the open links outside of `K` and of the boundary of a chain on the open plaquettes outside of `K` are the same for both (`LGT.CubicCells.groupSpan_inf_eq_of_isGood`, `Net/GoodShell.lean`, with `Net/{GroupChains,OrientedBox,OrientedCells,OrientedShell}.lean`). "Good" is `LGT.CubicCells.IsGood` as for `ℤ₂`; it asks whether a cluster of links contains a cycle modulo two, and a graph without a cycle modulo two has no cycle with other coefficients, except zero (`LGT.GroupChains.cycles_eq_bot`). The case of `ℤ₂` is now a corollary. 

*The conditional law (in Lean, `LGT.CubicCells.group_mean_congr_of_isGood`, `Net/GroupShell.lean`).* Let the factor of a set of open elements be the number of the configurations of links with values in the finite abelian group `G` that have the flux zero at the open plaquettes and the value zero at the open links. If the shell between `K` and `K'` is good, the conditional law of the elements in `K`, given all others, depends on the elements in the shell only, for any probabilities. This is Claim 3.1. By the duality of finite abelian groups (`LGT.GroupClusters.exists_eq_on`, `Net/GroupClusters.lean`) the values on the links of `K` that the outside allows are determined by the chains above with coefficients in `Ĝ`.

*Comparison (in Lean, `Net/{FactorClusters,ShellIteration}.lean`).* The comparison theorems for random clusters use only that the factor `f(O)` is positive, decreasing in `O` and `f(O) f(O') ≤ f(O ∩ O') f(O ∪ O')` (`LGT.ClusterFactor`). The number of solutions has these properties for every `G` (`LGT.GroupClusters.countFactor`). So the domination by a product law (`LGT.FactorClusters.mean_le_product`) and the exponential decay of the influence of the boundary from one scale (`LGT.FactorClusters.openProb_sub_le_exp`) hold for every `G`; the last one has as hypotheses the influence in one box (Lemma 7), that good shells decouple (now proved) and that bad shells are rare (Lemma 6). The theorems for `ℤ₂` are now instances.

`Net/{BadShell,DisjointClusters,ClusterChains}.lean` do not mention coefficients.

### 3.3 Topological order at `h = 0`, for `a < a_c`

**Theorem (in Lean, `LGT.AbelianPotts.exists_criticalCoupling`, `Examples/AbelianTopologicalOrder.lean`).** *Let `G` be a finite abelian group with `q` elements and `b > 0`. There is `a_c ∈ (0, ∞)` such that*

* *for `0 < a < a_c` there are `C` and `c, g > 0`, and for all large `L` the Hamiltonian `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` on the gauge-invariant states of the `L × L` torus has `q²` eigenvectors, one in each flux sector, with energies within `C e^{-cL}` of each other, and every gauge-invariant eigenvector with an energy less than that of the trivial sector plus `g` is a combination of them. For every operator `A` on a set `R` of links in the bulk of the torus, gauge invariant or not, with matrix elements of modulus at most one, `⟨ψ_γ, A ψ_γ'⟩ = 0` for `γ ≠ γ'`, and the means in `ψ_γ` and `ψ_1` differ by at most `q^{3|R|} e^{-cL}`;*
* *for `a > a_c` the clusters of the dual Potts model have long-range order with a wired boundary, `θ_n ≥ κ (a - a_c)`, with one `κ > 0` for all `a` in a bounded interval, for all `n`, all large `m` and all large tori.*

The statement also contains that the clusters decay exponentially for `a < a_c` and do not for `a > a_c`, which determines `a_c`. That there is no topological order above `a_c` is a separate theorem (4.2). Nothing is said at `a_c`.

*The proof* needs no spectral theory of the dual model and no integration over the coupling.

1. *Free against wired.* The clusters that do not touch the wired set are at most the free ones (`LGT.HomogeneousClusters.mean_unreached_le`, `Net/ClusterBoundary.lean`). So the probability that two neighbours are joined to each other differs in two large tori by at most `2 θ_n` (`LGT.SpaceTime.joinedProb_le`, `Net/SpaceTimeBox.lean`).
2. *Traces.* `tr e^{-kH_γ}`, `γ` the twists, is the limit `m → ∞` of the sum over the clusters that fit to the twist (`LGT.PottsTrace.tendsto_trace`, `LGT.SpaceTime.pathSum_twist`).
3. *Untwisted.* The mean of `Σ_e 1{s_x = s_y}` in the state `e^{-kH}` depends on the time `k` by at most `4L² e^{-cn}`, `n` about `L/8`, for all smaller couplings too. By `LGT.TraceSpectrum.exists_levels_of_mean` the traces at the times `L`, `2L`, `3L` are those of one level up to `e^{-c'L}`, since this is so at `a = 0`.
4. *Twists.* A cluster that does not fit has a vertex that is joined to the distance `n`. The number of the vertices is proportional to `m`, so one sums over columns of the length one; a column is open with at least the probability `e^{-b}`, given such a connection too (`LGT.SpaceTime.not_isCompatible_le`, `Net/WindingClusters.lean`). So `1 - tr_γ/tr_1 ≤ C L³ e^{-cn}`, and every `H_γ` has one level within `e^{-c'L}` of the same number, and a gap (`LGT.SpaceTime.HasDecay.exists_levels`, `Net/PottsLevels.lean`).
5. *The gauge theory.* The lowest eigenvector is positive, thus invariant under the global group, and the duality `LGT.AbelianPotts.duality` maps it into the flux sector `γ`.

6. *Local operators* (`LGT.SpaceTime.HasDecay.exists_local`, `Net/PottsLocal.lean`, and `Examples/AbelianLocalOperators.lean`). An operator on the links in `R` becomes in the dual model a sum of at most `q^{2|R| + 1}` operators "multiply with `F(s)`, then `s ↦ s t`", with `0 ≤ F ≤ 1` a function of the ratios of the spins in `R` and `t` any configuration with trivial ratios outside of `R`. In the trace such an operator changes the conditions at the bonds in time of the last step and gives the weight `F(s_0)`. If no vertex is joined to the distance `n`, there are spins that satisfy all conditions of the twist and are trivial away from the seam; the multiplication with them carries the sum without the twist to that with the twist. In any case a sum is at most the number of the spins without the operator, since the conditions are affine. So the bound is that of step 4, *for all `F` and `t` at the same time.* For different sectors the matrix element is zero: the twists are the products of the characters of the links along a row and a column that avoid `R`.

The bulk are the links between plaquettes with coordinates between about `L/8` and `7L/8`. This is due to the choice of the seam; the translation to other regions of small diameter is not in Lean. The set `R` may have up to a small multiple of `L` links, not of `L²`; the condition of arXiv:1001.0344 asks for more.

**Two tori: the first step towards the infinite plane.** To have one state of the infinite plane, the means of a local operator in tori of the sizes `L < L'` have to be compared. The functions of the clusters that occur are not monotone. *In Lean:* let `0 ≤ h ≤ 1` depend on the bonds in a finite set `D` only. Then `h` plus the number of the open bonds in `D` is increasing, and so is this number minus `h`; so the free and the wired mean of `h` differ by at most the sum over `D` of the differences of the probabilities of the bonds (`LGT.HomogeneousClusters.abs_mean_sub_le`, `Net/WiredComparison.lean`). For one bond the difference is at most `2 κ_e θ`, with `κ_e` of the order of the time step for bonds in space and in time. So the means of `h` in two large tori differ by at most `4 |D| (α + β)/τ · θ_n` (`LGT.SpaceTime.abs_mean_box_sub_le`, `Net/SpaceTimeLocal.lean`), and `|D|/τ` is bounded for a given region of space and time. 

*The mean of a local operator given the clusters* depends only on the clusters that touch its region (`LGT.SpinRatio.ratio_eq_of_embedding`, `Net/SpinRatio.lean`), so it is such an `h` up to the probability that the region is joined to a large distance (`LGT.SpaceTime.slitRatio_eq_boxRatio`, `Net/SlitLocal.lean`). *Result in Lean* (`LGT.SpaceTime.HasDecay.abs_gibbsMean_sub_le`, `Net/PottsPlane.lean`): where the clusters decay, the mean of an operator "multiply with `F(s)`, then `s ↦ s t`" with a fixed finite region `Y ⊂ ℤ^d` in the state `e^{MX}` on the torus `(ℤ/M)^d` changes by at most `4 |Y| e^{-cn'} + C_d n^{d+1} (α + β) e^{-cn}` if the torus or the place is changed, with `n` about `M/6`. By `LGT.SpaceTime.HasDecay.exists_local` this holds for the lowest states too. So the local means converge exponentially fast for `L → ∞`.

**The infinite plane (in Lean, `LGT.AbelianPotts.exists_planeState`, `Examples/AbelianPlane/PlaneState.lean`).** On the plane the Gauss law is a term of the Hamiltonian: for `J > 0` take `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)` on all states of the links. *For `0 < a < a_c` the expectations of every quasi-local operator in all `q²` lowest levels of the tori converge, for `L → ∞`, to those of one state `ω` of the C\*-algebra of the quasi-local operators on the links of `ℤ²`; the matrix elements between different levels converge to zero; and in the Hilbert space of `ω` the Hamiltonian has `0` as a simple eigenvalue and no spectrum in `(0, Δ)`.* The proof gives for `Δ` the smaller of `J` and a number that depends on `a`, `b` and `G` only.

*Proof.* (i) The potential has a finite range, and the torus is cut open and placed on the plane with the vertex `(L/2, L/2)` at the origin (`Potential.lean`). (ii) A charge costs at least `J` (`LGT.AbelianPotts.gap_chargedHamiltonian`, `Gap.lean`): `R_v` commutes with `H`, so a lowest eigenvector orthogonal to the levels is gauge invariant, or `f - R_v f` is an eigenvector with a charge at some `v`; and `a Σ (1 - P_e) + b Σ (1 - Q_p)` is a constant minus an operator with nonnegative matrix elements that commutes with the gauge transformations, so its lowest energy on all functions is that on the invariant ones, by the Cauchy–Schwarz inequality for the means over the orbits (`ManyBody.re_sum_le_sum_orbitMean`). (iii) The products of characters `χ_e` and translations span the local operators (`LGT.AbelianPotts.region_le_span_characterShift`). If the `χ_e` are the ratios of a configuration `t` of the dual spins, the mean is that of "multiply with a function, then `s ↦ s t`" in the dual model, which converges; otherwise it is zero (`CharacterShifts.lean`). Whether there is such a `t` does not depend on the torus, if it is large (`LGT.AbelianPotts.exists_planeRatio_eq`, `PlaneSpins.lean`).

*Not in Lean:* that `ω` is pure; that it is the only ground state (others, with a single charge or flux, are expected); a rate of the convergence, for which the proof has exponential bounds for each operator; the invariance of `ω` under translations.

### 3.4 Local operators

The products `Π χ_e(g_e) Π (shift by f_e)` span the operators of a square. For `ℤ₂` the insertion of a shift is a function of one cell with the bound 3. For `q > 2` this is false: the ratio of the weights with and without the shift takes three values, for the holonomies `0`, `f` and all others.

*Claim 3.3.* **The insertion is a function of the clusters with values of modulus at most one.** For a character `A` it is `1` if `A` is in the group spanned by the open elements, and `0` if not. For a shift by `f` the open elements ask for the holonomy `f` in place of `0`; the number of solutions is `N(O)` or `0`, and the function is `1` or `0`. For products there is a phase. This function is not local. But for a ball inside of a good shell it depends on the outside only through `U`, so the conditional mean does not change if the shell is good, which is all that the covariance estimate needs. *Two insertions far apart:* a relation between them would be in the span of the open elements together with *all* links near the second one; by Claim 3.1 with these links declared open, `U` does not change, so the two parts satisfy the conditions separately. For a shift one declares the plaquette closed. This would also shorten the proof for `ℤ₂`. I regard it as correct, but the bookkeeping with phases has not been written out.

### 3.5 What fails

*The sign of the fields.* For `h < 0` the weights are not positive, and for `q > 2` no unitary operator maps `P'_e` to `1 - P'_e`, since the ranks differ. So the stability is claimed for `0 ≤ h ≤ h₀` and `0 ≤ a` only, and the region of order contains neighbourhoods of the axes **inside of the quadrant `a, h ≥ 0`**. For small `a` *and* `|h|` other signs are covered by the stability theorem of arXiv:1001.0344 if its hypotheses are checked for `G`; up to `a_c` this is open. The same holds for other terms than projections, such as `Σ_e (Z_e + Z_e^*)` for `ℤ_q`.

*Nonabelian groups.* `N(O)` is then a number of homomorphisms, not the order of a group, and the inequality for subgroups is not available. Nothing here applies.

## 4. The theorem

**Target.** *Let `G` be a finite abelian group with `q` elements and `b, J > 0`. There is `a_c = b λ(q)`, `0 < λ(q) < ∞`, such that*

1. *for `0 < a < a_c` the gauge theory has topological order: `q²` levels, one in each flux sector, a uniform gap, and local indistinguishability;*
2. *for every `a' < a_c` there is `h₀ > 0` such that the model (1.1) has the `q²` levels, the gap and local indistinguishability for `0 ≤ a ≤ a'`, `0 ≤ h ≤ h₀`; the same on the other axis;*
3. *for `a > a_c` there is no topological order in the sense of 1.*

### 4.1 Parts 1 and 2

By sections 2 and 3.

### 4.2 Part 3

*Claim 4.1 (not in Lean, and not needed for part 3).* *For every `a > a_c` and `ε > 0` the lowest energy in every nontrivial flux sector is higher than that in the trivial one by at least `e^{-εL}` for all large `L`.* This contradicts a splitting `C e^{-cL}`.

*Reason.* (a) `E_tw - E = -lim (1/T) log P(all clusters are compatible with the twist)`. This event is decreasing, so the difference increases with `a`, and it is enough to treat a dense set of `a > a_c`. (b) The energy per area is concave in `a`, so for almost every `a` the densities of the bonds for free and wired boundary agree in infinite volume, and with them the probabilities of all local increasing events. (c) By 2.4 and the uniqueness of the infinite cluster (Burton and Keane) the probability that `0` and `n e₁` are joined is then at least `θ² > 0` for all `n`, also for free boundary, thus in a box of a fixed size `R(n)` at least `θ²/2`. (d) About `L/n` such connections make a loop around the torus, with the winding number one, incompatible with every twist. By positive association its probability in a layer of the height `R(n)` is at least `(θ²/2)^{L/n + 1}`, whatever is outside. (e) So `E_tw - E ≥ R(n)^{-1} (θ²/2)^{L/n + 1}`, and `n` is arbitrary. ∎

**A proof without the uniqueness of the infinite cluster (in Lean, `LGT.AbelianPotts.decays_of_hasLevels`, `Examples/AbelianOrderEnds.lean`).** *Let `G` have more than one element. Topological order at `a₂` implies that the clusters decay at every `a < a₂`.* So there is no topological order for any `a > a_c`. Of the topological order only the splitting `C e^{-cL}` and the uniform gap are used. (For the trivial group the statement is false: there is one level for all `a`.) The steps are, in this order, `Net/LoopTraces.lean`, `Net/CoverPaths.lean` with the first part of `Net/LoopDecay.lean`, `Net/TimeDecay.lean`, and the end of `Net/LoopDecay.lean`; they are for every dimension of space.

1. *From the levels to loops.* Take `T = K L²` units of time, `K` large against `(log q)/g`. The traces of `e^{-TH}` over the gauge-invariant states of the sectors `γ` and `1` have a ratio of at least `1 - e^{-c₁L}`: the other levels contribute at most `q^{L²} e^{-gT}`. In the clusters of the dual model on the torus `L × L × T`, let `n_γ` be the number of the twists in time that are compatible with the open bonds and the twist `γ` in space. Then `n_γ = 0` or `n_γ = n_1 ≥ 1`, and the ratio is `⟨n_γ⟩/⟨n_1⟩`. So `P(n_γ = 0) ≤ 2q e^{-c₁L}` for all large `m`.
2. *Decay in space.* Lift the torus to `ℤ² × ℤ`, and let `C(z)` be the event that an open path from `0` lifts to one from `0` to `z`. If `k` divides `L`, the `L/k` translates of `C(k e₁)` along the axis together give a loop with the winding `(1, 0; 0)`, for which `n_γ = 0` if `γ` is not trivial in this direction. By positive association `P(C(k e₁))^{L/k} ≤ 2q e^{-c₁L}`, thus `P(C(k e₁)) ≤ 2q e^{-c₁k}`. By the reflection of the other two coordinates `P(C(x, y; s))² ≤ P(C(2x, 0; 0))`. So `P(C(x, y; s)) ≤ C e^{-c₁ max(|x|, |y|)}` **for all `s`**, if `2x` and `2y` divide `L`.
3. *No long connection in time.* Let `A_j` be the event that `0` is joined to the time `j` or `-j` inside the box `|x|, |y| ≤ n`, `|s| ≤ j`. By 2, up to a probability `ε(W)`, which does not depend on `j` and `n` and tends to zero for `W → ∞`, the cluster of `0` in this box meets the times `±j` only at points with `|x|, |y| ≤ W`. In the next unit of time these `(2W + 1)²` lines are cut, and no bond in space touches them there, with a probability of at least `δ(W) > 0`, whatever the other bonds are, uniformly in `m`. So `P(A_{j+1}) ≤ P(A_j) - δ (P(A_j) - ε)`, and `P(A_j) ≤ ε + (1 - δ)^j`.
4. *End.* For a given `ε` choose `W`, then `j`, then `n`: a path from `0` to the distance `n ≥ j` leaves the box `|x|, |y| ≤ n`, `|s| ≤ j` through the sides, with a probability of the order `n j e^{-c₁n}` by 2, or reaches the times `±j` in it, by 3. So for every `ε` there is an `n` such that on arbitrarily large tori the connection of `0` to the distance `n` has a probability of at most `ε`, for all large `m`. By `LGT.SpaceTime.decays_of_freeProb` (`Net/SpaceTimeFree.lean`) the clusters decay at every `a < a₂`, also with a wired boundary. ∎

*Remarks.* The step that replaces the uniqueness is the use of the exponential smallness in 2: a chain of `L/k` connections costs a power `L/k`, which is harmless against `e^{-c₁L}`. Consequences, in Lean: there is topological order for `0 < a < a_c` and for no `a > a_c` (`LGT.AbelianPotts.exists_criticalCoupling_iff`); `a_c = λ b`, since topological order is the same for multiples of `H` (`LGT.AbelianPotts.exists_criticalRatio`, where `λ` belongs to the group; that it depends on `q` only is clear from the dual model and not a separate statement); and for `ℤ₂` it is the critical value of `LGT.Z2.exists_topologicalOrder_iff` (`LGT.Z2.exists_abelian_topologicalOrder_iff`). At `a_c` itself nothing follows for `q > 2`.

*What it does not give.* A string tension, `E_tw - E ≥ σL`, or a gap for `a > a_c`. For the classical Potts gauge theory the area law up to the critical point is conditional on a conjecture on the random cluster model in slabs for `q > 2`: P. Duncan, B. Schweinhart, arXiv:2308.07534 (abstract, and the theorem `thm:sharpness` with the text after it). Claim 4.1 avoids this conjecture because it asks for less. For `ℤ₂` the library has `σL` by other means.

*At `a = a_c`.* Whether there is topological order at `a_c` is not decided by these arguments. For `ℤ₂` the library proves that there is none.

### 4.3 Large `q`

Lane A's note proves on paper a jump of `e'(a)` at one point `a_*`. For `a < a_c` the energy is differentiable, so `a_* ≥ a_c`. *Claim 4.2 (outline only):* `a_* = a_c` for large `q`. Otherwise there is a differentiable point `a_c < a < a_*` at which, by (c), `0` and a far point are joined with probability at least `θ²`; but there nearly all links in space are disordered, and by the chessboard estimate ordered regions are surrounded by mixed cubes at the cost `v` for each, so connections decay. The mixed cubes of that note are defined at the times `nτ` and for spins, not for clusters, so this needs work. If it holds, topological order persists for all `a < a_c` **up to a discontinuous transition**, while the gap that the present method gives tends to zero as `a → a_c`; that the true gap stays open there is expected and not claimed.

## 5. A plan

In the order of the risk that a step fails or is much longer than it looks.

1. **Good shells with coefficients (3.2)**, first for a field `𝔽_p`, with orientations. If this fails, part 2 falls; part 1 does not use it. The test above makes a failure unlikely. *Useful alone:* linking in a box for general coefficients.
2. **Uniform sharpness (2.1–2.4).** The probability is known; the uniformity in `m` and the order of the limits are mine and not in the source. *Useful alone:* the inequality of O'Donnell, Saks, Schramm and Servedio for monotone measures on a finite set, a statement of a page without geometry, for QICLean; and the sharpness for the quantum Potts model in every dimension. **Done in Lean**, on tori.
3. **Topological order at `h = 0` (3.3).** **Done in Lean.** Low risk after 2. *This is already a theorem for all finite abelian `G`, and the first milestone I would aim at:* it needs neither shells with coefficients nor insertions. Local indistinguishability at `h = 0` can be had with the clusters of the dual model alone.
4. **No order above `a_c` (4.2).** **Done in Lean**, by the second proof there. By the second proof in 4.2 the uniqueness of the infinite cluster is not needed. For the first proof it is the largest piece; nothing of infinite volume of this kind is in the library. For step (b) there is a finite-volume version for Ising, `LGT.Ising.exists_sum_excess_le`. Parts 1 and 2 do not wait for it; without it `a_c` is only the end of the exponential decay, and one knows long-range order with wired boundary beyond it.
5. **The second field**, with 1, Lemma 7 and Lemma 8 in the new form. Long, no new idea expected.
6. **Local operators (3.4).**

*A test of the method against "it is only Ising":* items 2 and 3 for `q ≥ 3` are outside of the present proofs, which use the inequalities of Griffiths, Simon and Lieb for Ising spins, and they include cases where the transition is expected to be discontinuous.

### 5.1 The second field: exact statement, and the weakest step first

**Target S (not proved).** *Let `G` be a finite abelian group with `q` elements, `b, J > 0`, `0 < a' < a_c`. There are `h₀, g, C, c > 0` and `L₀` such that for all `0 < a ≤ a'`, `0 ≤ h ≤ h₀` and `L ≥ L₀` the Hamiltonian (1.1), on **all** states of the links of the `L × L` torus, has `q²` linearly independent eigenvectors with energies within `C e^{-cL}` of a number `E₀`, and every eigenvector that is not a combination of them has an energy of at least `E₀ + g`.* Only `h ≥ 0` is claimed (3.5). Local indistinguishability and the plane are a second step (3.4). For `ℤ₂` this is the theorem of `z2_two_fields.md`.

1. **The decoupling by a good shell with coefficients in `Ĝ` (Claim 3.1).** *Proved in Lean* for every finite abelian group, in the form that is needed: the conditional law (`LGT.CubicCells.group_mean_congr_of_isGood`, see 3.2), with the comparison theorems for general factors.
2. **The influence of the exterior on one element, uniformly in the exterior (Lemma 7).** *Paper argument, with three parts in Lean.* (i) *In Lean:* an element `e` is open with the probability `p m/(p m + 1 - p)`, `m` the mean of the quotient `f(O ∪ e)/f(O)` with `e` closed, so its probability changes by at most `κ^{-2} p (1 - p)` times the change of `m`, `κ` a lower bound of the quotient (`LGT.FactorClusters.openProb_sub_le_ratio`, `Net/ElementInfluence.lean`). (ii) *In Lean:* given the open links `F` in the interior of the box, let them all be in the direction of time, with no column open from face to face. Then a gauge transformation that is trivial outside of the interior produces every set of values on `F` (`LGT.CubicCells.isGaugeFree_columns`, `Net/GaugeShift.lean`), and the conditional law of the plaquettes is exactly the one without open links in the interior, for free and for fixed links outside (`LGT.CubicCells.mean_plaqs_gauge`). (iii) *In Lean:* for a link of which one vertex has a cluster of open links without the other vertex, the quotient is exactly `1/q` (`LGT.CubicCells.ratio_eq_of_cluster`). *Not in Lean:* the probability of the other sets `F`, at most `const · s³ h + const · s² e^{-2Js}` in a box of the side `s`, from the domination by independent links; and that without open links the influence on a plaquette is the probability that a cube is joined to the exterior, which decays by section 2 for `a < a_c`. For `ℤ₂` this used an expansion for Ising spins.
3. **Bad shells are rare (Lemma 6).** The closed plaquettes are dominated by those without open links, since `d_i` decreases with the open elements; the rest is about clusters of graphs and in Lean without coefficients. The input from Simon and Lieb is to be replaced by the bound for `θ_n` with a wired boundary.
4. **From the means to the levels (Lemma 1).** Traces with twists by the characters of the charges, hermitian and not symmetric for `q > 2`. Low risk.

Steps 2 to 4 are uniform in `m`, as at `h = 0`. No independent reader has checked 2. The proof of 4.2 does not help here: it excludes order, and it gives no gap.

## 6. Literature

arXiv:1705.03104 and arXiv:2308.07534 as above; P. Duncan, B. Schweinhart, arXiv:2207.08339 (abstract), for random clusters of plaquettes with coefficients in a field. Two web searches in December 2026 found no theorem on sharpness for the ground state of the quantum Potts model in two space dimensions, nor on topological order up to the critical point for `ℤ_N`. The first is close to known results, and an expert might regard it as expected. The searches are no evidence that there is none.
