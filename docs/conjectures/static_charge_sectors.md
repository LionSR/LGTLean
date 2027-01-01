# Static charges: a gap in every charge sector, and one state for every set of charges

**Status.** December 2026. *Checked by one independent AI reader; no human expert.* The reader found no error that breaks a statement; the repairs are included, and have not been read again. **In Lean:** Lemma 1 in the form of section 2 (e), Theorem 1 (section 4), Corollary 0, the gap for all static charges in the gauge theory, and, by a proof that the reader has not seen, Theorem 2 and Corollary 1 (section 5): one limit state on the plane for every set of charges; and Theorem 3 (section 6): the energy of two or more distant charges, four nearly equal levels for all static charges; and Corollary 2 (section 5): a gap on the plane at fixed charges. **On paper only:** the strong form of Lemma 1 (2.1), Corollary 3, the groups of charges that are close to each other in section 6, and section 7. Lemma 1 is known, and so is Theorem 1 according to the abstract of a recent preprint; see the references there. This note replaces Claim 4 of `isolated_charges.md`. The argument there (cuts and renewal along the world line) is not needed: Lemma 1, a bound of C. M. Newman, is shorter and proves more.

**Result in short.** `h = 0` and `κ < l|β|`, the whole region with topological order.

* *Every* distribution of static charges, also one with a positive density, has in each of the four classes on the torus a simple lowest level and a gap `≥ c`, with one `c > 0` for all tori, classes and charges. On the plane its limit state has the gap `c` at fixed charges. (In Lean.)
* On the plane every distribution of charges has one limit state. At a point it depends on the charges at the distance `r` only by `e^{-c r}`. (In Lean.)
* The energy of a pair converges to `2ε` exponentially fast in the distance, and for every distribution of charges the lowest levels of the four classes are exponentially close to each other. (In Lean.)

## 1. The model

`Λ = (ℤ/L)²`, `b = 2|β| > 0`, `κ > 0`,

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v`.

Let `s : Λ → {±1}` with `Π_v s_v = 1`, and `ℋ_s = {A_v = s_v for all v}`. An operator is *neutral* if it commutes with all `A_v`.

**Dual spins.** In the basis of the `X_e` the space `ℋ_s` is spanned by the `x : links → {±1}` with `Π_{e ∋ v} x_e = s_v`. Two of them differ by a set of links with an even number at every vertex, a cycle of `Λ` modulo two, so there are four classes modulo boundaries of sets of plaquettes. For a class choose one `x = j` in it. Then the class consists of the `x_e = j_e μ_p μ_q`, `p, q` the plaquettes at `e`, with `μ : plaquettes → {±1}` unique up to a global sign. So `ℋ_s` is the sum of four spaces of even functions of `μ`, and `H + J Σ_v s_v` is on each of them

`H_j = κ Σ_e (1 - j_e μ_p μ_q) - b Σ_p F_p`, `F_p` the flip of `μ_p`.   (1.1)

Every `j : links → {±1}` occurs, for `s_v = Π_{e ∋ v} j_e`. Two sign patterns with the same `s` and the same class differ by `j'_e = g_p g_q j_e`, a change of variables. **On a part of the torus that is a disc, `s` alone determines `j` up to such a change.** A neutral operator on a square is a polynomial in the `X_e` and `W_p` of the square: in the basis of the `x` it is a combination of products of `X_e` and of `Z` on cycles, and a cycle in a square is a boundary. So it preserves the class, and acts on the spins of the square and of the plaquettes at its sides.

**Positivity.** `-H_j` has nonnegative matrix elements off the diagonal, whatever the signs `j`, and connects all `μ`. So its lowest level is simple, with a positive vector `ψ_j`, which is even. `⟨·⟩_j` is the expectation in `ψ_j`.

**Space and time.** For the time step `η = 1/(m+1)`, `exp(-H_j)` is the limit of `(e^{-ηV_j} e^{ηb ΣF})^{m+1}`. This is an Ising model on `plaquettes × times`, with the couplings `ηκ j_e` in space, and `K` in time, `e^{-2K} = tanh(ηb)`. The couplings in time are positive. *All signs are in the couplings; the weights are positive.*

**Input (I).** For `κ < l|β|` the ferromagnetic model, all `j_e = 1`, satisfies the finite criterion: there are `M, R` and infinitely many `m` such that in a box of `M + 1` plaquettes and the time `R + 1` there is a set `S` and `x₀ ∈ S` with `Σ (exit weight) ≤ 1/2` (Lean: `LGT.GroupElement.HasFiniteCriterion`, `hasFiniteCriterion_of_lt`, `LGT.Z2.IsGoodStep`). It is used below only for the paper proof of Corollary 3. If the spins of a set `Y` are fixed to `+`, and every point of `Y` has from `z` at least the distance `d` in space or in time, then

`⟨μ_z⟩^{+ on Y} ≤ 2 e^{-c₀ d}`,   (1.2)

`c₀ > 0` independent of `m` in the sequence, of `L ≥ max(L₀, M + 2)` and of `Y`. *Proof.* Replace `Y` by one ghost spin. Translate `S` such that `x₀` is at the current point, first at `z`. As long as the total displacement is less than `d`, the translate is disjoint from `Y`, and the inequality of Simon and Lieb gives `⟨μ_z⟩ ≤ Σ (exit weight) ⟨μ_{z'}⟩ ≤ ½ max ⟨μ_{z'}⟩`, `z'` the ends of the exits. A step goes at most `M + 2` in space and `R + 2` in time. Links that are missing only lower the correlations. The shape of `Y` plays no role. ∎ (Lean has this for a time slice, `LGT.Ising.plusMean_slice_le`, and for boxes, `LGT.Z2.exterior_mean_le`.) In the following `m` runs through this sequence where (1.2) is used.

## 2. The main lemma

`G` is a finite graph with vertices `V`, couplings `0 ≤ K_e < ∞`, signs `σ_e = ±1`, and `Y ⊂ V`. For `τ ∈ {±1}^Y` let `⟨·⟩^τ_G` be the mean of the spins `μ` with the weight `exp(Σ_{e = xy} K_e σ_e μ_x μ_y)` and `μ = τ` on `Y`. A *mean with data on `Y`* is a convex combination of the `⟨·⟩^τ_G` over `τ`. Let `φ_{G,Y}` be the random cluster measure (`q = 2`, `p_e = 1 - e^{-2K_e}`) with `Y` wired; the signs do not enter it.

**Lemma 1.** Let `f` be a real function of the spins in `B ⊂ V`, with `sup f - inf f ≤ 1`. For any two means with data on `Y`

`|⟨f⟩ - ⟨f⟩'| ≤ φ_{G,Y}(B ↔ Y)`.   (2.1)

*Proof.* Induction on the number of edges that are not inside `Y`; edges inside `Y` are constants and are removed. It is enough to take `⟨·⟩^{τ}` and `⟨·⟩^{τ'}`.

*No edge between `Y` and `V \ Y`.* If `B ∩ Y ≠ ∅`, the right side is `1` and the left side at most `1`. If `B ∩ Y = ∅`, `⟨f⟩^τ` does not depend on `τ`.

*There is an edge `e = xy`, `x ∈ Y`, `y ∉ Y`.* Let `G' = G \ e`. From

`e^{K σ μ_x μ_y} = e^{-K} (1 + (e^{2K} - 1) 1[μ_y = σ μ_x])`

we get, with `P^τ` the probability in `G'`, and `⟨·⟩^{τ,y}_{G'}` the mean with `μ_y = σ_e τ_x` as an additional condition,

`⟨f⟩^τ_G = (1 - q_τ) ⟨f⟩^τ_{G'} + q_τ ⟨f⟩^{τ,y}_{G'}`, `q_τ = u/(1 + u)`, `u = (e^{2K_e} - 1) P^τ(μ_y = σ_e τ_x)`.   (2.2)

By Griffiths' inequality `σ_e τ_x ⟨μ_y⟩^τ_{G'} ≤ ⟨μ_y⟩^+_{G'}`, the mean with all signs `+` and `+` on `Y`. (Expand numerator and denominator over the edges; in the form for two copies this is the inequality `|⟨μ_A⟩_J| ≤ ⟨μ_A⟩_{|J|}`.) Since `u/(1+u)` increases with `u`, `q_τ ≤ q`, where `q` is the value for the ferromagnetic model with `+` on `Y`. In the same way (2.2) for that model gives `q = φ_{G,Y}(e is open)`.

Now write `⟨f⟩^τ_G = (1 - q) ⟨f⟩^τ_{G'} + q m_τ`. Here `q m_τ = (q - q_τ) ⟨f⟩^τ_{G'} + q_τ ⟨f⟩^{τ,y}_{G'}`, so `m_τ` is a convex combination of `⟨f⟩^τ_{G'}` and `⟨f⟩^{τ,y}_{G'}`. Both are means on `G'` with data on `Y ∪ {y}`. The same holds for `τ'`, *with the same `q`*. By the induction, for `(G', Y)` and for `(G', Y ∪ {y})`,

`|⟨f⟩^τ_G - ⟨f⟩^{τ'}_G| ≤ (1 - q) φ_{G',Y}(B ↔ Y) + q φ_{G',Y∪y}(B ↔ Y ∪ y)`.

If `e` is closed, `φ_{G,Y}` is `φ_{G',Y}`; if `e` is open, it is `φ_{G',Y∪y}`. So the right side is `φ_{G,Y}(B ↔ Y)`. ∎

**Remarks.** (a) *This is why the frustration does no harm.* Clusters of the model with signs lie inside those of the ferromagnetic model, and beyond the closed boundary of a cluster nothing is remembered, with or without signs.

(b) If two models differ, in graph, signs or couplings, only inside `Y` and on edges inside `Y`, then their restrictions to the rest, conditioned on the spins in `Y`, are means with data on `Y` for one graph. So (2.1) compares them too.

(c) For `B = {z}` the right side is `⟨μ_z⟩^{+ on Y}` of the ferromagnetic model. If `B` is a union of lines `{p} × I`, `I` an interval of time of the length one: all bonds of the line are open with a probability of at least `a = e^{-2b}`, for every `m`: a bond in time whose ends are not connected otherwise is open with the conditional probability `p/(2 - p) = e^{-2ηb}`, `1 - p = tanh(ηb)`, and else with a larger one. By the inequality of Fortuin, Kasteleyn and Ginibre `a φ({p} × I ↔ Y) ≤ φ((p, t) ↔ Y)`, `t ∈ I`. So for a union `B` of `n` such lines, with the distance `d` to `Y`,

`φ(B ↔ Y) ≤ (2n/a) e^{-c₀ d}`.   (2.3)

(d) **The bound is due to C. M. Newman**, *Disordered Ising systems and random cluster representations*, in G. Grimmett (ed.), Probability and Phase Transition, Kluwer 1994, pp. 247–260, Theorem 2 and formulas (3.5), (3.6), read at the source by another session: for any real couplings the influence of the boundary, and the truncated correlations, are bounded by those of the ferromagnetic model with the couplings `|K_e|`. The proof there couples the random clusters bond by bond. For a wider class of models see also K. S. Alexander, L. Chayes, Commun. Math. Phys. 189, 447 (1997), proof of Theorem 3 (the reader saw this passage, not all of its hypotheses). The proof here is by induction over the bonds, for general `f` and `Y`.

(e) *In Lean* (`Net/SignedInfluence.lean`), for finite graphs with fields and couplings of two spins: `LGT.Ising.abs_signedMean_sub_le_magnetization`, which is (2.1) with the larger bound `Σ_{z ∈ B} ⟨μ_z⟩^{+ on Y}` on the right side; and `LGT.Ising.abs_signedMean_mul_sub_le_magnetization`, the bound for `⟨f g⟩ - ⟨f⟩⟨g⟩`. This form is enough for Theorem 1, where `B` is one time slice, and everything in Lean below uses Lemma 1 only through Theorem 1. Corollary 3 uses the strong form with (2.3) for lines in time; it is not in Lean.

## 3. Operators inserted at a time

*Used for Corollary 3 only.*

Let `A` be an operator on the spins of a finite set `Q` of plaquettes, at the time `0`. Take `U = Q × [-1, 1]`, and let `∂U` be the spins at `Q × {±1}` and those of the neighbours of `Q` during `[-1, 1]`: at most `n_Q` lines and points. Given the spins `τ` on `∂U`, the insertion of `A` replaces the weight `⟨a|T₁T₂|a'⟩` by `⟨a|T₁ A T₂|a'⟩`, where `a, a'` are the spins at the times `±1`, and `T₁`, `T₂` are the products over the time steps, on the space of dimension `2^{|Q|}`. With `v` the sum of `κ` over the links at `Q`,

`‖T_i‖ ≤ e^{b|Q| + v}`, `⟨a|T₁T₂|a'⟩ ≥ e^{-2v} (sinh 2b)^{|Q|} > 0`,

for all `τ`, all signs and all `m`. So

`⟨A⟩ = E[g_A(τ)]`, `|g_A| ≤ K_Q ‖A‖`,   (3.1)

with `K_Q` independent of `m`, `L`, `j`; and for operators at two times `t ≥ 2` apart the mean is `E[g_A(τ₀) g_{A'}(τ_t)]`.

## 4. The gap

The following form is due to the independent reader. It needs neither (1.2) nor section 3, and holds on every finite graph.

**Theorem 1 (Lean: `LGT.Ising.graphMatrix_gap`).** Let `H_J = Σ_e K_e (1 - J_e μ_x μ_y) - b Σ_x F_x` on a finite graph, `e = xy`, `K_e ≥ 0`, `J_e = ±1`, `b > 0`. The lowest level of `H_J` is simple. Let `E₀` be the lowest level of the ferromagnet `H_1`, and let all its levels with an eigenvector that is odd under the flip of all spins be `≥ E₀ + g`. Then for all signs `J` all levels of `H_J` but the lowest one are at least `g` above it.

In particular **the gap of `H_J` is at least the gap of the ferromagnet** (`LGT.Ising.graphMatrix_gap_of_gap`).

*This comparison is not new.* X. Cao and W. Xiao, *Ferromagnets Minimize the Transverse-Field Ising Gap*, Preprints.org, December 2026, doi:10.20944/preprints202612.1660.v1, state in the abstract that the smallest gap over all signs of the couplings, all strengths up to given bounds, and all real longitudinal fields is that of the ferromagnet without a longitudinal field. This covers more than Theorem 1. Only the abstract was available, through a search engine; the proofs are not compared.

*Proof.* Let `f = 1[μ = u]`, `f' = 1[μ = u']`, on a circle in time of the length `T`, `f` at the time `0`, `f'` at the integral time `t < T`. By Lemma 1, with `Y` the slice at the time `0` and `B` the slice at the time `t`, the truncated correlation of `f` and `f'` in the model with the signs `J` is at most

`Σ_x ⟨μ_x(t)⟩^{+ at the time 0}`, in the ferromagnet.   (4.1)

This holds for every `m`; let `m → ∞`, then `T → ∞`. Let `v > 0` be the lowest vector of `H_1`. (4.1) tends to `Σ_x ⟨u₊| e^{-t(H_1 - E₀)} |μ_x v⟩ / v(u₊)`, `u₊` the configuration `+`. Since `v` is even, `μ_x v` is odd, and (4.1) is at most `D e^{-g t}`. The truncated correlation tends to `e^{-t(H_J - E_J)}(u, u') ψ(u) ψ(u') - ψ(u)² ψ(u')²`, `ψ > 0` the lowest vector of `H_J`. Let `ψ'` be another eigenvector, with the level `E`. Multiply by `ψ'(u) ψ'(u')/(ψ(u) ψ(u'))` and sum over `u, u'`: the result is `e^{-t(E - E_J)}`, since `ψ'` is orthogonal to `ψ`. So `e^{-t(E - E_J)} ≤ C D e^{-g t}` for all integers `t`, hence `E - E_J ≥ g`. ∎

The constants `C`, `D` may be as large as they like: only the rate counts.

**Corollary 0 (a gap for all static charges; Lean: `LGT.Z2.exists_chargeClass_gap`).** Let `0 < κ < l|β|`. There are `c > 0` and `L₀` such that for all `L ≥ L₀`, all real `J`, every distribution `s` of static charges with `Π_v s_v = 1`, and each of the four classes the lowest level of `H` is simple, with a gap `≥ c` inside the class.

*Proof.* (1.1), Theorem 1, and the gap of the ferromagnet on the torus, which is uniform in `L` (Lean: `LGT.Ising.exists_low_spectrum`, `LGT.Ising.exists_uniform_signed_gap`). In Lean (1.1) is the conjugation with `Π Z_e` over the links with `j_e = -1`, followed by the duality without charges. The classes are given there by the values of the two 't Hooft loops around the torus (`LGT.Z2.chargeClass`); they span the states with the charges `s` (`LGT.Z2.iSup_chargeClass`). ∎

## 5. Only the charges nearby matter

**Theorem 2 (Lean: `LGT.Z2.exists_inner_sub_le`).** Let `0 < κ < l|β|`. There are `C`, `c₀ > 0` and `L₀` such that the following holds. Let `s`, `s'` be charges on tori of the sides `L, L' ≥ L₀`, with `L, L' ≥ 2m + 5`, that agree in the box `|x_μ| ≤ m`. Let `ψ`, `ψ'` be lowest states in `ℋ_s`, `ℋ_{s'}`, of norm one, for any values of `J`. Then for all finite sets `G`, `F` of links that start in the box `|x_μ| ≤ r`, `r + 1 ≤ m`, and `O = Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`,

`|⟨O⟩_ψ - ⟨O⟩_{ψ'}| ≤ C (2r + 3)⁴ e^{-c₀ (m - r - 1)}`.   (5.1)

The constants do not depend on the charges, also not on their number. If the lowest levels of several classes coincide, `ψ` may be a superposition of them.

*Proof.* It needs neither section 3 nor (2.1) with the connection probability, which an earlier version used; only the gap of Theorem 1 enters.

(a) *A distant coupling.* Let `H_x = b Σ_p (1 - F_p) - Σ_e x_e μ_p μ_q` be the Ising model with *real* couplings, `|x_e| ≤ K_e`. If the ferromagnet with the couplings `K` has a gap `g`, all `H_x` have a gap of at least `g` (Theorem 1, for weaker couplings too). Change one coupling `x_e` along a line inside `[-K_e, K_e]`: the gap stays open. So the mean of an operator `A` on the spins in `Z` changes by at most `C (|Z| + 1) ‖A‖ e^{-c r}`, `r` the distance of `e` from `Z` (`ManyBody.exists_distant_change_le`, `LGT.Ising.exists_update_le`).

(b) *From the torus to a box.* Switch off all couplings outside of a box, one after the other. The number of links at the distance `r` grows like `r`, so the sum of the errors is still exponentially small (`LGT.Ising.exists_change_le`, `LGT.Ising.exists_torus_box_le`). Then the spins outside do not interact with those in the box, and the mean is that in the box with free ends (`LGT.Ising.groundMean_extendMatrix`).

(c) *In the box* the signs `j` are determined by `s` up to a change of variables, and `Π_{e ∈ F} j_e ⟨F_S B_F⟩` does not see this change (`LGT.Ising.exists_boxPotential`, `LGT.Ising.signedLoopMean_gauge`). So the numbers for the two tori agree in the box (`LGT.Ising.exists_two_tori_le`).

(d) *Back to the gauge theory.* If `G` has an odd number of links at some vertex, `O` anticommutes with some `A_v` and both means are zero. Otherwise `G` is the boundary of a finite set `S` of plaquettes, and `Π_{e ∈ G} Z_e = Π_{p ∈ S} W_p` (`LGT.Z2.exists_plaquettes`, `LGT.Z2.prod_eq_prod_plaquetteSign`). So `O` does not connect different classes, and by duality its mean in `ψ` is a convex combination of four numbers as in (c), one for each class (`LGT.Z2.IsLowestChargeEnergy.exists_weights`). ∎

**Where the rate comes from.** An exponential rate needs a word, since the filters in time that carry one ground space to another exactly decay only faster than every power. Here only means in a *unique* ground state are compared, for a change of the Hamiltonian by at most a quarter of the gap `Δ` in each step. The filter is a Gaussian of the variance `h`. It is not exact: the error is `e^{-hΔ²/2}`. Cutting it off at the time `T` costs `e^{-T²/(2h)}`. Up to the time `T` the change of the Hamiltonian spreads by the bound of Lieb and Robinson, which costs `e^{wT - r}`. With `T` proportional to `r` and `h = T/Δ` all three are exponentially small in `r`. The velocity `w` depends on the couplings `x_e` only: terms on single sites can have any size, so the transverse field `b` does not enter. The number of steps is about `8K/Δ`, whatever `r` is. *The method is not new.* That a local change of a gapped Hamiltonian changes its ground state locally is due to Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, by the spectral flow; with an exponential rate it is due to De Roeck and Schütz, *Local Perturbations Perturb -Exponentially- Locally*, arXiv:1501.04571. What is used in addition is that the gap stays open along the whole way, for all signs, and this is the comparison of Theorem 1.

**Corollary 1 (one state for every set of charges; Lean: `LGT.Z2.exists_chargeStates_plane`).** For every `s : ℤ² → {±1}`, also with infinitely many charges, there is a state `ω_s` of the quasi-local algebra of the plane such that: for lowest states on tori whose size goes to infinity, with charges `s_L` that converge to `s` at every vertex, the expectation values of all quasi-local operators converge to those in `ω_s`. If `s = s'` in the box of size `m` around `z`, then for the products `O` in the box of size `r` around `z`

`|ω_s(O) - ω_{s'}(O)| ≤ C (2r + 3)⁴ e^{-c₀ (m - r - 1)}`.   (5.2)

`ω_s` is a ground state among the states with the charges `s`, for every `J`; a translation of the operators is a translation of the charges; `ω_1` is the gapped state of `LGT.Z2.exists_planeState`. In particular (`LGT.Z2.exists_isolatedChargeState`) *every* limit as in `LGT.Z2.exists_isolatedCharge` is one state `ω_v`, without a subsequence, and far from `v` it is exponentially close to the vacuum.

*Proof.* The states on the plane are compact, so one sequence of tori has a convergent subsequence; by Theorem 2 all sequences have its limit on the products `O`, and the finite combinations of these are dense. (5.2) at `z = 0` is Theorem 2 in the limit; the translations of the torus give it for all `z`. ∎

*For a general local operator* `O` in the box of size `r`, not a product, the constant in (5.2) is multiplied by a number that depends on `r` and `‖O‖`, since there are finitely many products. This form is not stated in Lean.

**Corollary 2 (gap at fixed charges; Lean: `LGT.Z2.exists_chargeState_gap`).** In the representation of `ω_s` let `𝒦_s` be the closure of the `O Ω`, `O` local and neutral, that is, commuting with all `A_v`. The Hamiltonian, normalized by `H Ω = 0`, preserves `𝒦_s`; there `0` is a simple eigenvalue, and there is no spectrum in `(0, c)`, with one `c > 0` for all distributions `s` of charges and all `J`. So *every distribution of static charges has a gapped state on the plane*.

*Proof.* On a large torus a neutral local `O` maps the class of the lowest state `ψ` to itself: `O` is a combination of products of `X_e` and of `Z_e` over closed sets of links (`LGT.Z2.mem_span_closed`), and these do not change the class. So Corollary 0 gives `⟨Oψ, (H - E)Oψ⟩ ≥ c (‖Oψ‖² - |⟨O⟩|²)` on the tori, uniformly. The `A_v` commute with `H`, so the dynamics of the plane maps neutral local operators to quasi-local operators that commute with all `A_v`, and these are limits of neutral local ones (`LGT.Z2.starDynamics_neutral`): replace a local operator near it by its mean `(X + A_v X A_v)/2` for the finitely many `v` near its support. The passage to the limit is `ManyBody.ConvergesLocally.isGappedStateOn`, a version of the theorem for gapped limit states for the observables in a space that is invariant under the dynamics. ∎

*Why only at fixed charges.* The whole Hilbert space of `ω_s` also contains states with other charges. If `s` has a charge, a local operator can move it, which may cost no energy, so no gap is expected there. Without charges and for `J > 0` a change of the charges costs energy, and `ω_1` has a gap on the whole space (`LGT.Z2.exists_planeState`).

**Corollary 3 (decay in space).** For neutral `O`, `O'` on squares of side `r` at the distance `d`, `|ω_s(OO') - ω_s(O) ω_s(O')| ≤ C'_r ‖O‖ ‖O'‖ e^{-c₀ d}`, uniformly in `s`. *Proof.* Condition on the spins at `∂U` for `O` and use Lemma 1 and (2.3). ∎

## 6. Energies

Let `E(s)` be the lowest energy in `ℋ_s`, `E₀ = E(1)`, and `h_X` the terms `κ(1 - X_e)` and `-b W_p`. In a class `E_j = Σ_X ⟨h_X⟩_j`. By Theorem 2, for `h_X` far from the charges the summand is that of the vacuum up to an exponentially small error.

**Theorem 3 (Lean: `LGT.Z2.exists_pairEnergy`, `LGT.Z2.exists_chargeEnergy`, `LGT.Z2.exists_chargeLevels`).** Let `0 < κ < l|β|`, and `ε = 2J + Σ_X (ω_v(h_X) - ω(h_X))`; the sum converges absolutely and does not depend on `v`. There are `C`, `c > 0` and `L₀` such that for `L ≥ L₀`, charges at `v ≠ w`, and all `J`, with `|v - w|` the distance on the torus,

`|E(v, w) - E₀ - 2ε| ≤ C e^{-c|v - w|}`.   (6.1)

More generally, for a set `A` of at least two charges `|E(A) - E₀ - |A| ε| ≤ C Σ_{v ≠ w ∈ A} e^{-c|v - w|}`, the sum over the ordered pairs.

For every distribution of static charges with `Π_v s_v = 1` the lowest levels of the four classes differ by at most

`C e^{-cL}`,   (6.2)

with `C`, `c > 0` independent of the charges; with Corollary 0 every `ℋ_s` has four levels that are exponentially close to each other, one in each class, and in each class all others are at least `c' > 0` higher. In one sentence: *the fourfold topological degeneracy is not affected by static charges, at any density.* Moreover `ε ≥ 2J`.

*Proof.* The energy of a lowest state is the sum over the vertices `u` of the means of the three terms at `u`, and `-J Σ_v s_v` (`LGT.Z2.energy_eq_sum`).

(6.2): in Theorem 2, for the lowest states of two classes with the same charges (`LGT.Z2.exists_inner_sub_le_of_hasSignedMeans`), one can take `m = (L - 5)/2` around every `u`, and there are `L²` vertices. The factor `L²` is absorbed in the exponential.

(6.1): the term `-J Σ_v A_v` gives `4J`. For a vertex `u` let `δ_v(u)` be the energy that one charge at `v` on the plane adds to the terms at `u`, and `f(u)` the energy of the terms at `u` with charges at `v`, `w` minus that without charges. Let `w` be at least as far from `u` as `v`, at the distance `d` (the larger one of the coordinates). The charges `{v, w}` and `{v}` agree in the box of size `d - 1` around `u`, and this box fits on the torus up to a few steps, since `d ≤ L/2`. So `|f(u) - δ_v(u) - δ_w(u)| ≤ C e^{-c d}`, where `δ_w(u)` itself is of this order. Now `d ≥ |v - w|/2` and `d ≥ |u - v|`, up to the choice of the norm, so the sum over `u` is at most `C' e^{-c|v - w|/4}`. The parts of the plane that are not on the torus are at least at the distance `L/2 ≥ |v - w|/2` from the charge. For more than two charges the same holds with the nearest charge to `u` for `v`, and the others contribute one term each.

`ε ≥ 2J` (`LGT.Z2.energy_one_le`): let `φ` be a state with charges `s`. The absolute values of its coefficients in the basis of the `Z_e` are those of a state without charges, since a gauge transformation changes `φ` only by signs. The means of the `W_p` are the same, and those of the `X_e` are not smaller. So `E(v, w) - E₀ ≥ 4J` for all `v ≠ w`; let `|v - w| → ∞`. ∎

**Groups of charges close to each other (on paper).** For a finite set `s'` of `k` charges in the plane, `k` even or odd, let `E(s') = 2Jk + E_m(s')`, `E_m(s') = Σ_X (ω_{s'} - ω)(h_X)`; the sum converges absolutely. The same proof gives for charges on a torus in groups at mutual distances `≥ d`: the energy above `E₀` is the sum of the `E(s')` of the groups, up to `C e^{-cd}` with `C` depending on the numbers of charges and the diameters of the groups; the error that depends on `L` is absorbed, since `d ≤ L`. *There is no force between distant charges, up to an exponentially small one.*

## 7. All local operators

`ω_v` minimizes the energy at fixed charges. For local operators that change the charges one more thing is needed: that no other charges are cheaper. Let `ε_m = ε - 2J ≥ 0` be the part without `J`.

**Proposition 4.** If `4J ≥ ε_m`, then `ω_v(O* [H, O]) ≥ 0` for all local `O`.

*Proof.* On a torus let `|v - w| → ∞` with `L`, and `O` be local near `v`. `O ψ` has components with charges `s' ∪ {w}`, `s'` an odd number of charges in a fixed region, so only finitely many `s'` occur. It is enough that `E(s' ∪ w) - E(v, w)` has a limit inferior `≥ 0`. If `s'` is one charge, the limit is `0` by (6.1). Let `s'` have `k ≥ 3` charges. The energy without `J` of `s'` and a distant translate is `≥ 0` relative to the vacuum, as in the proof of `ε ≥ 2J`, and converges to `2E_m(s')`. So `E_m(s') ≥ 0`, and the limit is `E_m(s') - ε_m + 2J(k - 1) ≥ 4J - ε_m`. ∎

For small `J` this is open: one needs `E_m(s') ≥ ε_m` for three charges, a monotonicity that I cannot prove.

## 8. What is not claimed

* Anything at `κ = l|β|`, for `κ > l|β|`, or for `h ≠ 0`. The constant `c` is `|β|` times a function of `κ/|β|`, and goes to zero at the critical point at least for the vacuum.
* That `ω_v` is the only state with one charge that is invariant and satisfies `ω(O*[H, O]) ≥ 0` for neutral `O`. The uniqueness is that of the *limit of lowest states* on tori, with any charges far away. Open boundary conditions are not discussed.
* That on the whole Hilbert space of `ω_v` the value `0` has infinite multiplicity. One expects it, since all positions of the charge have the same energy.
* That the energy `ε_m` is strictly positive. (It is expected.)

## 9. Points that need the most care

1. Lemma 1: the same `q` for `τ` and `τ'`; that `m_τ` is a mean with data on `Y ∪ {y}`, also for the part `⟨f⟩^τ_{G'}` where `y` is not fixed; and the use of Griffiths' inequality with negative data.
2. Section 3 (Corollary 3 only): the bounds are uniform in the time step, and `∂U` has infinitely many points for `η → 0`, which is why (2.3) needs the random clusters and not the sum over the points.
3. The iteration of (1.2) for a set `Y` of any shape, on the torus (Corollary 3 only).
4. Theorem 2: only the charges in the ball matter, not the class. A path of reversed signs may pass through the ball if it is removed by a change of variables. (Checked in Lean.)

## 10. In Lean, and what is missing

| | | |
|---|---|---|
| `\|⟨μ_A⟩_J\| ≤ ⟨μ_A⟩` | `LGT.Ising.abs_signedMean_spin_le` | `Net/SignedInfluence.lean` |
| Lemma 1, with the sum of the magnetizations | `LGT.Ising.abs_signedMean_sub_le_magnetization`, `LGT.Ising.abs_signedMean_mul_sub_le_magnetization` | `Net/SignedInfluence.lean` |
| a rate of decay in time is a bound for the gap | `LGT.eigenvalue_le_of_clustering`, `LGT.exists_fixedMean_le` | `Examples/ClusteringGap.lean` |
| Theorem 1 | `LGT.Ising.graphMatrix_gap`, `LGT.Ising.graphMatrix_gap_of_gap` | `Examples/SignedIsingGap.lean` |
| the gap for all signs on the torus | `LGT.Ising.exists_uniform_signed_gap` | `Examples/SignedIsingGap.lean` |
| (1.1): signs on the links and duality; all charges and classes occur | `LGT.Z2.hamiltonian_signOp_torusDualityMap`, `LGT.Z2.dualFourier_signedDualHamiltonian`; `LGT.Z2.exists_linkSigns` | `Examples/Z2Square/ChargeSectors.lean` |
| Corollary 0 | `LGT.Z2.exists_chargeClass_gap` | `Examples/Z2Square/ChargeSectors.lean` |
| Theorem 2 (a) | `ManyBody.exists_distant_change_le`, `LGT.Ising.exists_change_le` | `Net/DistantChange.lean`, `Examples/SignedIsingLocality.lean` |
| Theorem 2 (b), (c) | `LGT.Ising.groundMean_extendMatrix`; `LGT.Ising.signedLoopMean_gauge`; `LGT.Ising.exists_two_tori_le` | `Examples/SignedIsingBox.lean`, `SignedIsingGauge.lean`, `SignedIsingTorus.lean` |
| Theorem 2 (d) | `LGT.Z2.IsLowestChargeEnergy.exists_weights`; `LGT.Z2.exists_plaquettes` | `Examples/Z2Square/ChargeMeans.lean`, `PlaneLoops.lean` |
| Theorem 2 | `LGT.Z2.exists_inner_sub_le` | `Examples/Z2Square/ChargeStates.lean` |
| Corollary 1 | `LGT.Z2.exists_chargeStates`; `LGT.Z2.exists_chargeStates_plane`, `LGT.Z2.exists_isolatedChargeState` | `Examples/Z2Square/ChargeLimit.lean`, `ChargePlane.lean` |
| Corollary 2 | `LGT.Z2.exists_chargeState_gap`; `LGT.Z2.neutralOperators`; `ManyBody.ConvergesLocally.isGappedStateOn` | `Examples/Z2Square/ChargeGap.lean`, `NeutralOperators.lean`; `Net/NeutralGap.lean` |
| translations of the torus | `LGT.Z2.HasSignedMeans.translate`, `LGT.Z2.twoFieldHamiltonian_translate` | `Examples/Z2Square/ChargeTranslation.lean` |
| Theorem 3 | `LGT.Z2.exists_pairEnergy`, `LGT.Z2.exists_chargeEnergy`; `LGT.Z2.exists_chargeLevels`; `LGT.Z2.energy_eq_sum`, `LGT.Z2.energy_one_le` | `Examples/Z2Square/ChargePairEnergy.lean`, `ChargeLevels.lean`, `ChargeEnergy.lean` |

Missing: Lemma 1 with the connection probability, (1.2) for a general `Y` and section 3, and with them Corollary 3; and section 7.
