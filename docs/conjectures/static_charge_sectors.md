# Static charges: a gap in every charge sector, and one state for every set of charges

**Status.** December 2026. *Checked by one independent AI reader; no human expert.* The reader found no error that breaks a statement; the repairs are included, and have not been read again. **In Lean:** Lemma 1 in the form of section 2 (e), Theorem 1 (section 4), and Corollary 0, the gap for all static charges in the gauge theory. **On paper only:** Theorems 2 and 3 with their corollaries, that is, everything about the infinite plane and about the energies of different charges. Lemma 1 is known, and so is Theorem 1 according to the abstract of a recent preprint; see the references there. This note replaces Claim 4 of `isolated_charges.md`. The argument there (cuts and renewal along the world line) is not needed: Lemma 1, a bound of C. M. Newman, is shorter and proves more.

**Result in short.** `h = 0` and `κ < l|β|`, the whole region with topological order.

* *Every* distribution of static charges, also one with a positive density, has in each of the four classes on the torus a simple lowest level and a gap `≥ c`, with one `c > 0` for all tori, classes and charges.
* On the plane every distribution of charges has one limit state. At a point it depends on the charges at the distance `r` only by `e^{-c r}`.
* The energy of a pair converges to `2ε` exponentially fast in the distance.

## 1. The model

`Λ = (ℤ/L)²`, `b = 2|β| > 0`, `κ > 0`,

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v`.

Let `s : Λ → {±1}` with `Π_v s_v = 1`, and `ℋ_s = {A_v = s_v for all v}`. An operator is *neutral* if it commutes with all `A_v`.

**Dual spins.** In the basis of the `X_e` the space `ℋ_s` is spanned by the `x : links → {±1}` with `Π_{e ∋ v} x_e = s_v`. Two of them differ by a set of links with an even number at every vertex, a cycle of `Λ` modulo two, so there are four classes modulo boundaries of sets of plaquettes. For a class choose one `x = j` in it. Then the class consists of the `x_e = j_e μ_p μ_q`, `p, q` the plaquettes at `e`, with `μ : plaquettes → {±1}` unique up to a global sign. So `ℋ_s` is the sum of four spaces of even functions of `μ`, and `H + J Σ_v s_v` is on each of them

`H_j = κ Σ_e (1 - j_e μ_p μ_q) - b Σ_p F_p`, `F_p` the flip of `μ_p`.   (1.1)

Every `j : links → {±1}` occurs, for `s_v = Π_{e ∋ v} j_e`. Two sign patterns with the same `s` and the same class differ by `j'_e = g_p g_q j_e`, a change of variables. **On a part of the torus that is a disc, `s` alone determines `j` up to such a change.** A neutral operator on a square is a polynomial in the `X_e` and `W_p` of the square: in the basis of the `x` it is a combination of products of `X_e` and of `Z` on cycles, and a cycle in a square is a boundary. So it preserves the class, and acts on the spins of the square and of the plaquettes at its sides.

**Positivity.** `-H_j` has nonnegative matrix elements off the diagonal, whatever the signs `j`, and connects all `μ`. So its lowest level is simple, with a positive vector `ψ_j`, which is even. `⟨·⟩_j` is the expectation in `ψ_j`.

**Space and time.** For the time step `η = 1/(m+1)`, `exp(-H_j)` is the limit of `(e^{-ηV_j} e^{ηb ΣF})^{m+1}`. This is an Ising model on `plaquettes × times`, with the couplings `ηκ j_e` in space, and `K` in time, `e^{-2K} = tanh(ηb)`. The couplings in time are positive. *All signs are in the couplings; the weights are positive.*

**Input (I).** For `κ < l|β|` the ferromagnetic model, all `j_e = 1`, satisfies the finite criterion: there are `M, R` and infinitely many `m` such that in a box of `M + 1` plaquettes and the time `R + 1` there is a set `S` and `x₀ ∈ S` with `Σ (exit weight) ≤ 1/2` (Lean: `LGT.GroupElement.HasFiniteCriterion`, `hasFiniteCriterion_of_lt`, `LGT.Z2.IsGoodStep`). It is used only in sections 5 and 6. If the spins of a set `Y` are fixed to `+`, and every point of `Y` has from `z` at least the distance `d` in space or in time, then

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

(e) *In Lean* (`Net/SignedInfluence.lean`), for finite graphs with fields and couplings of two spins: `LGT.Ising.abs_signedMean_sub_le_magnetization`, which is (2.1) with the larger bound `Σ_{z ∈ B} ⟨μ_z⟩^{+ on Y}` on the right side; and `LGT.Ising.abs_signedMean_mul_sub_le_magnetization`, the bound for `⟨f g⟩ - ⟨f⟩⟨g⟩`. This form is enough for Theorem 1, where `B` is one time slice. It is not enough for Theorems 2 and 3, where `B` contains lines in time; there (2.3) and the random clusters are needed, which are not in Lean.

## 3. Operators inserted at a time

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

**Theorem 2.** Let `0 < κ < l|β|`. For every `r` there is `C_r` such that: let `O` be a neutral operator on a square `D` of side `r`; let `s`, `s'` be charges on tori of the sides `L, L' ≥ L₀`, equal up to the distance `n < min(L, L')/2 - 1` from `D`; and take any classes. Then, for the lowest states,

`|⟨O⟩_{s} - ⟨O⟩_{s'}| ≤ C_r ‖O‖ e^{-c₀ n}`.

*Proof.* The set of the points up to the distance `n` has the side `r + 2n` and need not be a disc in the torus. Take instead the distance `n' = n - r/2 - 3`, for which it is one; the difference is absorbed in `C_r`, and if `n' ≤ 0` there is nothing to prove. After a change of variables `j = j'` in this disc. `O` acts on the spins of a set `Q` of plaquettes, in the same way in both models. Let `Y` be the spins, at all times, that are at a distance of more than `n' - 2` from `D`. So `Y` begins inside the region where `j = j'`, and all links with an end outside `Y` have the same signs in both models. By remark (b), (3.1), (2.1) and (2.3) the two means of `g_O` differ by at most `2 K_Q ‖O‖ (2n_Q/a) e^{-c₀(n' - 4)}`, for free ends at `±N`. Let `m → ∞`, then `N → ∞`; the vector `1` is not orthogonal to the lowest vectors, since all are positive. (`g_O` may be complex: apply (2.1) to `Re(e^{iθ} g_O)`.) ∎

**Corollary 1 (one state for every set of charges).** For every `s : ℤ² → {±1}`, also with infinitely many charges, there is a state `ω_s` of the quasi-local algebra of the plane such that: for charges `s_L` on tori that agree with `s` on balls with radii that go to infinity, the lowest states in any classes converge to `ω_s`. For neutral `O` on a square of side `r`

`|ω_s(O) - ω_{s'}(O)| ≤ C_r ‖O‖ e^{-c₀ n}` if `s = s'` up to the distance `n` from the square.

In particular `|ω_v(O) - ω(O)| ≤ C_r ‖O‖ e^{-c₀ d(v, O)}` for one charge at `v`. *Every* limit as in `LGT.Z2.exists_isolatedCharge` is `ω_v`, without a subsequence. If the lowest levels of several classes coincide, a lowest state may be a superposition; a neutral local operator does not connect classes, so its mean is a convex combination, and the statement holds as well.

*Proof.* For neutral `O` by Theorem 2 the expectations are a Cauchy sequence. A general local `O` is the sum of its neutral part and of parts that anticommute with some `A_v`; these have the expectation `0` in the states of `ℋ_s`. ∎

**Corollary 2 (gap at fixed charges).** In the representation of `ω_s` let `𝒦_s` be the closure of the `O Ω`, `O` local and neutral. The Hamiltonian, normalized by `H Ω = 0`, preserves `𝒦_s`; there `0` is a simple eigenvalue, and there is no spectrum in `(0, c)`.

*Proof.* `O ψ` is in the class of `ψ`. So Corollary 0 gives `⟨Oψ, (H - E)Oψ⟩ ≥ c (‖Oψ‖² - |⟨O⟩|²)` and `‖(H - E)Oψ‖² ≥ c ⟨Oψ, (H - E)Oψ⟩` on the tori, uniformly. For the passage to the plane, `ManyBody.ConvergesLocally.exists_gapped_limitState` does not apply as it stands, since it asks for the bound for all local operators. A version for neutral operators is needed. The argument is the same: the terms of `H` are neutral, so the dynamics maps the closure of the neutral local operators to itself, and the neutral local vectors `O Ω`, smeared in time, are a core of the Hamiltonian in `𝒦_s`. ∎

**Corollary 3 (decay in space).** For neutral `O`, `O'` on squares of side `r` at the distance `d`, `|ω_s(OO') - ω_s(O) ω_s(O')| ≤ C'_r ‖O‖ ‖O'‖ e^{-c₀ d}`, uniformly in `s`. *Proof.* Condition on the spins at `∂U` for `O` and use Lemma 1 and (2.3). ∎

## 6. Energies

Let `E(s)` be the lowest energy in `ℋ_s`, `E₀ = E(1)`, and `h_X` the terms `κ(1 - X_e)` and `-b W_p`. In a class `E_j = Σ_X ⟨h_X⟩_j`. By Theorem 2, for `h_X` far from the charges the summand is that of the vacuum up to an exponentially small error.

**Theorem 3.** Let `0 < κ < l|β|`, and `ε = 2J + Σ_X (ω_v(h_X) - ω(h_X))`; the sum converges absolutely and does not depend on `v`. For `L ≥ L₀` and charges at `v ≠ w`, with `|v - w|` the distance on the torus,

`|E(v, w) - E₀ - 2ε| ≤ C e^{-c|v - w|} + C L² e^{-cL}`.   (6.1)

The lowest levels of the four classes for the same charges differ by at most

`C L² e^{-cL}`,   (6.2)

with `C`, `c > 0` independent of the charges. Moreover `ε ≥ 2J`.

*Proof.* (6.2): in Theorem 2 with `s = s'` one can take `n = L/2 - 3` for every `X`, and there are `3L²` terms.

(6.1): the term `-J Σ_v A_v` gives `4J`. Let `f(X) = ⟨h_X⟩_{vw} - ⟨h_X⟩_1 - (ω_v - ω)(h_X) - (ω_w - ω)(h_X)`, with `X` as a point of the plane near `v`, or `w`. Let `X` be nearer to `v` than to `w`; then `d = d(X, w) ≥ |v - w|/2`. The charges `{v, w}` and `{v}` agree up to the distance `min(d, L/2)`, so the first and the third summand cancel up to `C e^{-c min(d, L/2)}`; the second one and `ω(h_X)` cancel up to `C e^{-cL/2}`; and the last bracket is at most `C e^{-cd}`. The sum over `X` is at most `C' Σ_{d ≥ |v-w|/2} d e^{-cd} + C L² e^{-cL/2}`, and the terms of the plane that are not on the torus are of the same order. Rename `c`.

`ε ≥ 2J`: by Griffiths' inequality `⟨1, e^{-NH_j} 1⟩ ≤ ⟨1, e^{-NH_1} 1⟩`, `H_1` for all `j_e = 1`. So `E_j ≥ E_{j=1}`, that is `E(v, w) - E₀ ≥ 4J`. ∎

**Groups of charges.** For a finite set `s'` of `k` charges in the plane, `k` even or odd, let `E(s') = 2Jk + E_m(s')`, `E_m(s') = Σ_X (ω_{s'} - ω)(h_X)`; the sum converges absolutely. The same proof gives for charges on a torus in groups at mutual distances `≥ d`: the energy above `E₀` is the sum of the `E(s')` of the groups, up to `C e^{-cd}` with `C` depending on the numbers of charges and the diameters of the groups; the error that depends on `L` is absorbed, since `d ≤ L`. *There is no force between distant charges, up to an exponentially small one.*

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
2. Section 3: the bounds are uniform in the time step, and `∂U` has infinitely many points for `η → 0`, which is why (2.3) needs the random clusters and not the sum over the points.
3. The iteration of (1.2) for a set `Y` of any shape, on the torus.
4. Theorem 2: only the charges in the ball matter, not the class. A path of reversed signs may pass through the ball if it is removed by a change of variables.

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

Missing: Lemma 1 with the connection probability, (1.2) for a general `Y`, section 3, and with them Theorems 2 and 3; and the limit state with a gap for neutral operators.
