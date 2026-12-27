# Isolated charges in the infinite plane

**Status.** December 2026. Claims 1 to 3 are in Lean (`LGT.Z2.exists_isolatedCharge`, `Examples/Z2Square/IsolatedCharge.lean`); Claim 4 is in Lean by another proof, see `static_charge_sectors.md`; Claim 5 is not. *Lean* means: the statement is in the library, with the name given. *Claim* means: I have an argument on paper, given here in short form; no independent reader has checked it. *Open* means that I have none.

**Answer in short.**

1. At `h = 0` the statement "isolated charges with a finite energy exist for `κ < l|β|`, and not for `κ > l|β|`" is proved in Lean (Claims 1 to 3), from the bounds on the energy of a pair, by compactness. The state with one charge is disjoint from the vacuum for an elementary reason.
2. That the state with one charge is *unique*, with a *gap* at fixed charges, for all `κ < l|β|`, is Claim 4. Both are in Lean, for every distribution of charges: the uniqueness of the limit of lowest states on tori, and the gap at fixed charges. See `static_charge_sectors.md`. For small `κ/|β|` it is standard perturbation theory.
3. For `0 < |h| ≤ h₀` the charged sector survives, by the spectral flow (Claim 5). But no state with one charge at rest is expected: the charge moves, and its energies form a band. The spectral flow is not in the library.
4. At `κ = l|β|` I can say nothing.

## 1. The model at `h = 0`

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v`, `b = 2|β|`, `J > 0`. All `A_v` commute with `H` and with each other. A *charge* at `v` means `A_v = -1`. A torus has an even number of charges.

**A line of reversed signs.** Let `γ` be a path of links from `v` to `w` and `S_γ = Π_{e ∈ γ} Z_e`. Then `S_γ` maps the states with `A = 1` everywhere onto those with charges at `v` and `w` only, and

`S_γ H S_γ = H + 2κ Σ_{e ∈ γ} X_e + 4J` on the states with `A = 1`.   (1.1)

In the dual variables, a spin `μ_p` on every plaquette and `X_e = μ_p μ_q` for the two plaquettes at `e`, this is the Ising model in the transverse field `b` with the ferromagnetic coupling `κ`, whose sign is reversed across `γ`. Only the ends of `γ` matter, since a closed line is removed by a change of variables. The condition `κ < l|β|` is that of the disordered phase of the dual model.

**Random clusters.** In space and time the reversed signs form a surface bounded by the two world lines of the charges. The ratio of the partition functions is

`Z_{vw} / Z = P(D)`, `D` = "no cluster contains a cycle that crosses the surface an odd number of times".   (1.2)

`P` is the measure of the random clusters of the ferromagnetic model, and the cycles in question are those that are linked with the world lines. The measure for the model with charges is `P(· | D)`. Two facts are used below.

* (a) `D` is a decreasing event, so by the inequality of Fortuin, Kasteleyn and Ginibre `P(· | D)` has *fewer* bonds than `P`, in the sense of stochastic domination. All bounds on large clusters for `κ < l|β|` hold with charges too.
* (b) To close a bond never destroys `D`. So under `P(· | D)` every bond is closed with at least the probability that it has under independent bonds, whatever the other bonds are.

## 2. One charge at `h = 0`

**Theorem (in Lean, `LGT.Z2.exists_isolatedCharge`).** *There is one `l > 0` such that for all `κ > 0`, `β < 0`:*

* *there is topological order if and only if `κ < l|β|`;*
* *if `κ < l|β|` and `J > 0`, the energy of the charges at `v ≠ w` above the vacuum is at most a number `C`, on all tori and for all `v`, `w`. On the plane there are the vacuum `ω`, with a gap and `A_u = 1` for all `u`, and for every `v` a state `ω_v` with `A_v = -1` and `A_u = 1` for `u ≠ v`. `ω_v` is invariant under the dynamics, `ω_v(O* [H, O]) ≥ 0` for all local `O` that commute with all `A_u`, and it is a limit of lowest states with charges at `v` and `w_n` on tori, where `w_n` leaves every box. `ω` and `ω_v` are disjoint, and `ω_v` is not given by a density matrix in the Hilbert space of `ω`;*
* *if `κ > l|β|`, the energy of a pair at the distance `d ≤ r` is at least `σ d + 4J` on all tori with `L ≥ L₀(r)`, `σ > 0`.*

*Limits.* `h = 0` only, and nothing at `κ = l|β|`. In `LGT.Z2.exists_isolatedCharge` `ω_v` is the limit of a subsequence. That it is the only limit of lowest states on tori, without a subsequence, and exponentially close to the vacuum far from `v`, is `LGT.Z2.exists_isolatedChargeState` (`Examples/Z2Square/ChargePlane.lean`). The gap above `ω_v` at fixed charges is `LGT.Z2.exists_chargeState_gap` (`Examples/Z2Square/ChargeGap.lean`). It is a ground state only among the states with the same charges. "Finite energy" is a property of the states on the tori, not of `ω_v`: see the caveat below.

**In Lean.** For `κ < l|β|` the energy of a pair is bounded uniformly in the size and the positions, `LGT.GroupElement.HasBoundedEnergy`. For `κ > l|β|` it is at least `σ|v - w|` on all large tori, `LGT.GroupElement.HasLinearEnergyLimit`. Both are in `LGT.Z2.exists_topologicalOrder_iff`, and written with the operators `A_v` in `Examples/Z2Square/StaticCharges.lean`. The infinite plane, its dynamics, and limits of states of tori: `LGT.Z2.exists_planeState`, `ManyBody.ConvergesLocally`.

**Claim 1 (existence).** Let `κ < l|β|`. There is a state `ω_v` of the quasi-local operators of the plane with `ω_v(A_v) = -1` and `ω_v(A_u) = 1` for `u ≠ v`, that is a limit of the lowest states with charges at `v` and `w_n` on tori of side `L_n`, with `|v - w_n| → ∞`, `L_n/|v - w_n| → ∞`, and **energies above the vacuum that are bounded**. It is invariant under the dynamics, and `ω_v(O* [H, O]) ≥ 0` for every local `O` that commutes with all `A_u`.

*Reason.* Every sequence of states has a convergent subsequence, since local operators form finite-dimensional spaces. The other properties hold for the states on the tori and are preserved in the limit; for the last one note that `O ψ` has the same charges as `ψ`.

**Claim 2 (disjointness).** `ω_v` is not in the folium of the vacuum `ω`, and the two representations are disjoint. This needs only the values of the `A_u`.

*Reason.* Let `T_R = Π_{u ∈ B_R(v)} A_u`. The links inside the ball cancel, so `T_R` is a product of `X_e` over the links that leave the ball: a closed 't Hooft loop of radius `R`. It is unitary, and commutes with every local operator once `R` is large. Since `T_R Ω = Ω` in the vacuum representation, `T_R` tends strongly to `1` there: `T_R O Ω = O T_R Ω = O Ω`. In the representation of `ω_v` it tends strongly to `-1`. So no vector state, density matrix or subrepresentation is common to both. No dressing and no perimeter law is needed at `h = 0`. The Wilson loops do not enter: they see magnetic charges.

**Claim 3 (confinement).** Let `κ > l|β|`. There is no sequence of states on tori with charges at `v` and `w_n` only, `|v - w_n| → ∞`, `L_n ≥ L₀(|v - w_n|)`, with bounded energies above the vacuum. This is `HasLinearEnergyLimit`.

**The caveat.** For `κ > l|β|` a limit state with one charge exists as well, by the same compactness, and it is disjoint from `ω` by Claim 2. What distinguishes the phases is the energy, not the existence of a state. "Finite energy" is here a property of the approximating states. I tried to replace it by one of the state alone, the energy in a ball of radius `R` minus that of the vacuum. The energy of the string is of the order `R`, but so are the errors at the boundary of the ball, so this does not work without an additional argument.

**In one formula**: with `E(L; v, w)` the lowest energy with charges at `v, w` and `E₀(L)` that without,

`sup_w limsup_{L → ∞} (E(L; v, w) - E₀(L))` is finite for `κ < l|β|`, infinite for `κ > l|β|`,

and in the first case there is a state of the plane with one charge as in Claim 1, disjoint from the vacuum.

Claim 2 is a general lemma: contractions `T_R` that commute asymptotically with the local operators and have different sharp values in two states make the states disjoint (`ManyBody.areDisjoint_of_tendsto`, `Net/DisjointStates.lean`).

## 3. One state, with a gap, at fixed charges (`h = 0`)

*A shorter proof that gives more is in `static_charge_sectors.md`*: a gap for every distribution of static charges, uniform in the volume, and one limit state for each. It has been checked by one AI reader; the gap on the tori is in Lean (`LGT.Z2.exists_chargeClass_gap`), the limit state is not. The argument below is kept as a record and is not needed.

**Claim 4.** Let `κ < l|β|`. The local expectations of the lowest states with charges at `v` and `w` converge, exponentially fast in `|v - w|` after `L → ∞`, to one state `ω_v`. The energy `E(L; v, w) - E₀(L)` converges to a number `2ε`, `ε ≥ 2J`, with an error `C e^{-c|v - w|}`. In the Hilbert space of `ω_v`, on the states with the same charges, `0` is a simple eigenvalue of the Hamiltonian, and there is a gap `g' > 0`. Far from `v` the state is close to the vacuum: `|ω_v(O) - ω(O)| ≤ C e^{-c d(v, O)}`.

**Why the methods in the library are not enough.** The model (1.1) is *frustrated*. The inequalities that compare boundary conditions need ferromagnetic couplings. `P(· | D)` is not monotone in the boundary condition. The good shells of the two-field model do not help either: they need the sources to be rare, but the world line of `v` crosses every shell around a point on it.

**The odd excitations are controlled.** For products of an odd number of spins `μ_p` the correlations with reversed signs are at most those of the ferromagnetic model, by Griffiths' inequality. So the lowest *odd* level lies above the lowest level by at least the gap of the ferromagnetic model. The local operators of the gauge theory are even in `μ`, and for them truncated correlations are needed, where I know no such inequality.

**The argument.** It treats the world line as a system in one dimension, the time.

1. *Cuts.* Within one unit of time, and at distances of at most `k` from `v`, all sites have a closed bond in time, and all bonds in space are closed, with a probability of at least `δ(k) > 0`, *whatever the configuration elsewhere*, by (b). The bound does not depend on the time step.
2. *Outside.* By (a) and the exponential decay for `κ < l|β|`, no cluster at a distance `d ≥ k` from `v` reaches from the time `t - k - d/2` to `t + k + d/2`, for all `d` at once, up to a probability `C e^{-ck}`. Fix `k` such that this is at most `1/2`.
3. *Renewal.* So in every period of the length `2k` a cut around the line occurs with a probability of at least `δ(k)/2`, given all of the past. Two copies with different pasts are coupled so that they agree near the line after a cut. Far from the line no cluster winds around it, up to an exponentially small probability, and there the model is ferromagnetic and the known comparison applies.
4. A disagreement that remains at a distance `d` comes back to the line with a probability `C e^{-cd}`. So the time until the copies agree for good has an exponential tail. This gives the decay in time of all truncated correlations of local operators with fixed charges, hence the gap, and the exponential convergence.

**The weak point** is the end of step 3. The coupling far from the line must be made for the conditioned measure, including clusters that wind around the line at a distance between `k` and the size of the cut. Their probability per unit of time is `e^{-ck}`, while a cut has only `δ(k) ≈ e^{-Ck²}`. One must therefore show that a failure costs a new attempt and not the whole argument. I believe this, because the bound in step 3 holds for every past, but I have not written it out. If it fails, uniqueness and the gap remain for small `κ/|β|`, where the reversed signs are a small perturbation of `-b Σ_p W_p`, uniformly in the charges.

**Not claimed.** (i) *A simple eigenvalue on the whole Hilbert space.* `Z_e` moves the charge to the neighbouring vertex, and all positions have the same energy. So `0` is an eigenvalue of infinite multiplicity: a flat band. (ii) *That `ω_v` is a ground state for all local operators.* One needs that no three charges have a lower energy than one. This is plausible, and true at `κ = 0`, but I have no proof for small `J`.

*On the library side:* random clusters, domination, exponential decay with constants uniform in the time step, and the traces with inserted local operators are there. Missing: the representation (1.2) with charges, steps 1 to 4. I estimate this as clearly larger than the theorem on the plane state.

## 4. The second field, `0 < |h| ≤ h₀`

`A_v` is not conserved, and there is no sharp position of a charge.

**Claim 5.** Assume the gap for all `|h| ≤ h₀` as proved (`LGT.Z2.exists_uniformTwoFieldOrder`). There are automorphisms `α_h` of the quasi-local algebra with `ω_h = ω_0 ∘ α_h`. The state `ω_{v,h} = ω_v ∘ α_h` is disjoint from `ω_h`. The operators `α_h^{-1}(T_R)`, closed 't Hooft loops with tails that decay faster than any power, have the value `1` in `ω_h` and `-1` in `ω_{v,h}`, for every `R`, and commute asymptotically with the local operators.

*Reason.* `α_h` is the spectral flow of arXiv:1102.0842, for the path `h' ∈ [0, h]`: a uniform gap above finitely many levels is what it needs. It maps the span of the four states at `0` to that at `h`, and by local indistinguishability the limits are `ω_0` and `ω_h`. An automorphism preserves disjointness. So the dressed loops that the question asks for exist, and they are exact.

**With Claim 4**, `ω_{v,h}` also has a finite energy: the transformed Hamiltonian is a sum of quasi-local terms with the same vacuum, and far from `v` each term has nearly its vacuum value. Without Claim 4 I cannot bound the sum over all terms.

**What does not survive** is an invariant state with one localized charge. The second field moves the charge, so one expects a band of energies in the momentum, and no normalizable state at the lowest energy. The right statement for `h ≠ 0` is on the representation: it is covariant under the dynamics, with a generator that is bounded below. That the lower edge is an isolated band, a particle, is **open** here except near `κ = h = 0`. A torus with twisted boundary conditions does not help, since a single charge does not exist on it either.

*Missing in the library:* the spectral flow altogether.

## 5. What is known

* The toric code (`κ = h = 0`) on the plane: states with one charge at the end of a half-infinite string, and that they are inequivalent to the vacuum (arXiv:1012.3857, Definition 3.5 and Theorem 3.7). All ground states of the abelian quantum doubles on the plane: arXiv:1608.04449, Theorem 2.2.
* Stability of the whole structure of charged sectors under perturbations that do not close the gap: arXiv:1804.03203. The gap is an assumption there (Assumption B.2, translation-invariant perturbations in Assumption B.4), and in the application it is taken from the literature for small perturbations of the commuting models. So **the method of Claim 5 is known**. What the library would add is the gap in the region `κ < l|β|`, not only near `κ = 0`. Their reference state must also satisfy a split property for cones, which I have not checked for `ω_0` at `κ > 0`; Claim 5 does not use it, their results on fusion and braiding do.
* Charged states in the `ℤ₂` theory with Higgs matter: K. Fredenhagen and M. Marcu, Commun. Math. Phys. 92 (1983) 81. *I could not open this paper.* According to the introduction of J. C. A. Barata and F. Nill, arXiv:hep-th/9410229, it proves the existence of electrically charged states in the phase of free charges, in three or more dimensions of space and time. The latter paper extends this to `ℤ_N`, and works where the expansions in polymers and clusters converge, with discrete time. It also gives charged particles.
* I found no statement up to the critical point. I did not search systematically.

## 6. Order of the work

1. Claims 1 to 3: done in Lean.
2. Claim 4: on paper in `static_charge_sectors.md`, and partly in Lean; see the table there.
3. Claim 5 only if the spectral flow is wanted for other reasons as well.
