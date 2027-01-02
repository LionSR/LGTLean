# First-order transitions of the theory with two fields, for gauge groups of large order: a check on paper

**Status.** January 2027. Sections 1 to 7 are proved in Lean, with the declarations named in section 8; section 9 is an outline only. The argument on paper has been read by one independent AI reader, whose corrections to section 6 are included, and by no human expert. The two points marked *(numbers)* were tested on small examples by a program. The background is `large_group_quantum_transition.md`, section 3, which is in Lean; the notation is the one there.

**Question.** On the links of the `L × L` torus, `N = L²`, with **all** states of the links and a finite group `G` with `q` elements, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

`P_e` the projection on the uniform state of the link, `Q_p` that on trivial holonomy, `R_v` that on the states that are invariant under the gauge transformations at `v`, `P'_e` that on `g_e = 1`. Does the proof of a corner of the energy go through?

**Answer.** Yes, also for `R_v`, after a change of the variables. For `K ≥ 1` and `q ≥ q₀(K)`, if the quotients of `a, b, J, h` are at most `K`, there are three phases, and every border between two of them is a corner of the energy. This includes the border between confinement and the Higgs phase near the point where the three meet.

## 1. The vertices get variables

`R_v` moves the four links at `v` at once. This would make the reflections in planes through vertices difficult. Take instead the functions of `g ∈ G^E` and `φ ∈ G^V`, and

`M = a Σ_e P_e + J Σ_v P_v + b Σ_p Q_p + h Σ_e T_e`,

`P_v` the projection on the uniform state of `φ_v`, and `T_e = 1{φ_x⁻¹ g_e φ_y = 1}` for `e` from `x` to `y`. No Gauss law is imposed.

* A function `ψ(g)` gives the gauge-invariant function `ψ(φ⁻¹ g φ)`, and all of these arise in this way. Under this map `R_v` becomes `P_v`, `P'_e` becomes `T_e`, and `P_e`, `Q_p` stay as they are.
* `e^{tM}` has positive matrix elements, so its largest eigenvalue is simple with a positive eigenvector, which is therefore gauge invariant. Hence **the largest eigenvalue `λ` of `M` is that of the model with the links alone**, and `E₀ = (2a + b + J + 2h) N - λ`. *(numbers: equal to twelve digits for `ℤ₃` on one square and for `ℤ₂` on a square with a double link.)*

Now every variable, a link or a vertex, is updated alone, and `Q_p`, `T_e` are diagonal. So the `φ_v` can be read as links to one more vertex, and the `T_e` as triangles: *a flat plaquette and a true `T_e` each fix the value of their last variable.* This is the only property of the group that section 3 there uses.

## 2. Reflections

A cell is a plaquette and a slab, and sees four links and four vertices. The planes of the reflections contain links and vertices, or are at two times. Given the histories of the links **and of the vertices** in the planes, the two halves are independent with the same law, since each update belongs to one variable, each plaquette lies on one side, and each `T_e` lies on one side or in a plane. So the chessboard estimate holds, for the reflections of 3.2 there. A link that is reversed gets the inverse value, and `T_e` does not change.

## 3. Good cells

| kind | links in the slab | vertices in the slab | `p` | the four `T_e` | largest `λ/N` |
|---|---|---|---|---|---|
| topological order | constant | all changed at the end | flat | never true | `b + J` |
| confinement | all changed at the end | all changed at the end | never flat | never true | `2a + J` |
| Higgs | constant | constant | flat | true | `b + 2h` |

All other cells are bad. Two neighbours in space have a link and its two vertices in common, two neighbours in time a plaquette at a time. So good cells of different kinds are never neighbours: **between them there is a bad cell.**

## 4. The energy

A plaquette contains its four links, since `Q_p` depends on the links only; its four vertices belong to its `T_e`. A run of a variable is of the type `O` if at some time in it a plaquette or a `T_e` that contains the variable is satisfied, and of the type `D` if not. At a fixed time let a plaquette have `i` links and `j` vertices of the type `O`, and let `t` of its `T_e` be true. Its share of the energy is at most

`b 1{flat} + (h/2) t + (a/2)(4 - i) + (J/4)(4 - j)`, with `t ≤ i`, `t ≤ j`.

**Lemma.** *Let `m = max(b + J, 2a + J, b + 2h)`. If `(i, j)` is not one of `(4, 0)`, `(0, 0)`, `(4, 4)`, the share is at most `m - min(b, J)/4`.* *Proof.* `m` is at least the mean of `b + 2h`, `2a + J`, `b + J` with the weights `t/4`, `(4 - i)/4`, `(i - t)/4`. This mean is `(h/2) t + (a/2)(4 - i) + (J/4)(4 - j) + b i/4 + J (j - t)/4`. For `1 ≤ i ≤ 3` the plaquette is not flat, and `b i/4 ≥ b/4` is left. For `i = 4` what is left is `J (j - t)/4`, and for `1 ≤ j ≤ 3` at most `j - 1` links of a square have both ends among `j` vertices, so `t ≤ j - 1`. For `i = 0` we have `t = 0`, and `J j/4` is left. ∎ *(numbers: no violation for 3000 random couplings and all 256 types, and the constant `1/4` is attained.)*

In the three types that remain, a plaquette that is not flat although all its links are of the type `O` costs `b`, and in `(4, 4)` each `T_e` that is not true costs `h/2`. This holds for all couplings, not only near the meeting point.

## 5. Bad cells

A bad cell has one of these reasons, as in Lemma 3.5 there: a marked cut (the variable is of the type `O` before or after it); no marked cut, and the wrong types or an unsatisfied plaquette or `T_e` during the whole slab; a variable of the type `D` without a cut in the slab; or one that returns to its value at the beginning of the slab. Their weights are, in the same order:

* a power of `1/q`. Lemma 3.3 there holds with other constants: of the variables of a satisfied plaquette or `T_e` the last one that was updated had a special value. A link has at most `4` special values (two plaquettes, one `T_e`, the old value) and a vertex at most `5`. A link and its neighbours are `9` variables, a vertex and its neighbours too, so `#marked ≤ 18 #special + 3N`;
* `exp(-τ min(b, J, 2h)/4)`, `τ` the length of a slab;
* `exp(-τ a)` or `exp(-τ J)`;
* a power of `1/q`.

With `τ = 4 log q / min(a, b, J, h)` all are powers of `1/q`. The rest of the sum gives `exp(C N T (a + J) q^{-c})`, and `aτ ≤ 4K log q`; this is harmless for `q ≥ q₀(K)`. The values at the time `0` cost `q^{3N}`, small against the number `L³/4` of the cells if `L` is large. One uses the plaquettes with both coordinates even: they have no links and no vertices in common. The lower bound `Z ≥ e^{mNT}` holds by the three trial states. So `P(all cells in X are bad) ≤ u^{|X|}`, `u = q^{-c}`, and by Peierls' argument for each set of kinds against the others: **two plaquettes at any two times are in good cells of the same kind, except with the probability `q^{-c'}`.**

## 6. The borders

Let `F` be the density of the flat plaquettes and `W` that of the true `T_e`, both in `[0, 1]`. By section 5 `⟨F(1 - F)⟩` and `⟨W(1 - W)⟩` are small, and `b`, `h` are the couplings of `F` and `2W`. So Lemma 3.2 there applies on every line on which only `b`, or only `h`, moves; more than two phases do not matter.

* At fixed `a, J, h` with `2h < 2a + J` the slope of the energy in `b` falls from at least `1 - ε` to at most `ε` at **one** `b_c`, near `b* = min(2a, 2a + J - 2h)`, if also `b*` is not small against `a` and `J`. For `2h > 2a + J` there is no jump: the Higgs phase holds for every `b > 0`.
* At fixed `a, b, J` the slope in `h`, the density of the links with `g_e ≠ 1`, falls from at least `2 - 2ε` to at most `2ε` at **one** `h_c`, near `(max(2a, b) + J - b)/2`.
* The places follow from the two-sided bound of the energy, `(1 - 1/√q) min(2a + 2h, b + 2h, 2a + J) ≤ E₀/N ≤ min(…)`, up to `C_K/√q`. This bound is `LGT.GroupElement.exists_groundEnergy_two_fields`.
* For `2a > b` the phase before `h_c ≈ (2a + J - b)/2` is confinement and the one after it is the Higgs phase. This holds for all `h` up to `h_c`, without a strip of topological order: let `0 < s ≤ b, J, 2a - b`. Going from `(b, h)` to `(b + s, h - s/2)` changes neither `b + 2h` nor `2a + J`, and `2a + 2h - s ≥ b + 2h`. So the energy per vertex falls by at most `m/√q`, `m ≤ 2a + J`. It is concave, so its slope `V - W'` along this line, `V` the density of the plaquettes with nontrivial holonomy and `W'` that of the links with `g_e ≠ 1`, is at least `-(2a + J)/(√q s)`. For `2h < s` one takes `(b + s, h)` instead, and in the other direction `(0, h + b/2)`. Hence `|V - W'| ≤ (2a + J)/(√q s)` for every `h ≥ 0` (`LGT.GroupElement.eventually_abs_vortex_sub_field_le`). **So near the meeting point there is a transition of first order between confinement and the Higgs phase**, for every finite group with `q ≥ q₀(K)`, on the line `2(a - h) = b - J`, `a` up to `K b`.

**The quotients may grow with the group.** All this holds for `q ≥ q₀(ε)` with `K = q^{1/200}`: the conditions on `K` are `K log q ≤ c q^{1/128}` and `K ≤ c √q`. So the theorems are stated for `max(a, J) ≤ q^{1/200} min(a, b, J)`, and a fixed `K` is a special case (`LGT.GroupElement.exists_confinement_higgs_rpow`). The exponent comes from the constants of section 5 and is not the best one.

**Two states at the corner.** Let `2a > b`, with `max(a, J)` at most `K` times the least of `a`, `b`, `J`, `2a - b`. The limits of ground states of tori with `h → h_c` from the two sides are two ground states of the dynamics of the infinite plane at `h_c`, both translation invariant. In the first one every plaquette has nontrivial holonomy and every link a value `g_e ≠ 1`, up to a probability `ε`; in the second one neither, up to `ε`. So a confined and a Higgs state coexist (`LGT.GroupPlane.exists_confinement_higgs_states`). That these are pure, or the only ones, is not proved.

## 7. The line ends

**A uniform gap excludes a corner.** Let the gap be at least `γ` on every torus, on an interval of couplings with the term `t V`, `V = Σ V_x`; let `Ω` be the ground state at `t`, `v = ⟨V⟩`, and `N = L²`.

* `γ ‖(V - v) Ω‖² ≤ ⟨(V - v)Ω, (H - E₀)(V - v)Ω⟩ = ½ ⟨[V, [H, V]]⟩ ≤ D N`, since the terms are local.
* Write a state as `c Ω + g`, `g ⊥ Ω`, and complete the square: `E₀(t + s) ≥ E₀(t) + s v - 2 D N s²/γ²` for `|s| ≤ s₀(N)`. How small `s₀(N)` is does not matter: adding small steps gives `v(t) - v(u) ≤ 4 (D N/γ²) (u - t)` for all `t ≤ u` in the interval.
* So the slopes of `E₀/N` are Lipschitz, uniformly in `L`, and the limit is differentiable. ∎

That the limit is differentiable is `LGT.GroupElement.exists_hasDerivAt_energy`, for every finite group and along every line in the plane of `a` and `h`.

**The region of strong fields.** One link has the gap `δ(a, h) = √((a - h)² + 4 a h/q)`. For `160 e max(b, J) ≤ δ(a, h)` every torus has one ground state, and all other energies are higher by at least `(4/5) δ(a, h)`, for every finite group: the plaquettes and the stars are a small perturbation of the product of the ground states of the links (`LGT.GroupElement.IsStrong.hasOneLevel`, `Examples/StrongFieldTorus.lean`, from `LGT.GroupElement.hasOneLevel_twoFieldHamiltonian`, `Models/PureGauge/StrongFields.lean`). Let `C = 160 e`. The region `C max(b, J) < δ(a, h)` is everything outside a strip around `a = h` that ends at a distance of the order `√q max(b, J)`. With `m = max(b, J)`, `a = K m`, `K > 2C`, the points `(a, a/2)` and `(a, 2a)` are in it. They are joined in it by a path: along `h = a/2` to `a = (K + C√q) m`, across to `h = 2a`, and back.

**So the straight segment between these points crosses one first-order transition with a jump of the slope of more than `2ε`, from confinement to the Higgs regime, while the path has a uniform gap and an energy that is differentiable in every direction.** Smaller corners on the segment are not excluded. This is `LGT.GroupElement.exists_line_ends`, for every finite group with `q ≥ q₀(K, ε)`, abelian or not. **How large `q₀` is:** it is not computed, and the numbers of the proof need more than `10^22000` elements. Nothing in the picture suggests that such orders are necessary.

**How long the line is.** For `2 max(b, J) ≤ a ≤ q^{1/200} min(b, J)` there is a corner in `h`. On the other side `δ(a, h) ≥ a/√q` for every `h`, so for `a > C √q max(b, J)` every `h > 0` is a strong field and there is no corner. So for `b = J` the line reaches at least to `a = q^{1/200} b`, and at most to `a = C √q b`, `C = 160 e` (`LGT.GroupElement.exists_line_length`). That the couplings `a` with a corner form an interval is not proved.

Between these bounds, where the line ends is not determined, and nothing is said on the end point. For `2a < b` or `2h < J` the borders are those of topological order; they are not concerned.

## 8. What is in Lean

| section | file | declarations |
|---|---|---|
| 1 | `Examples/UnitaryGauge.lean` | `LGT.MatterCells.op_dress`, `LGT.MatterCells.lowest_eq` |
| 2 | `Examples/MatterReflections.lean`, `Examples/CellChessboard.lean` | `LGT.MatterCells.isReflective` |
| 3, 4 | `Examples/MatterCells.lean` | `LGT.MatterCells.share_le`, `LGT.MatterCells.weight_mul_le` |
| 5 | `Net/CellHistories.lean`, `Net/CellHistorySum.lean`, `Examples/MatterBadCells.lean`, `Examples/MatterPhases.lean` | `LGT.LinkHistory.sum_badCells_le`, `LGT.MatterCells.total_true_le_pow`, `LGT.MatterCells.phase_eq` |
| 6 | `Examples/MatterPressure.lean`, `Examples/MatterEnergyDensity.lean`, `Examples/LargeGroupHiggsLine.lean` | `LGT.MatterCells.exists_jump_aligned`, `LGT.MatterCells.exists_jump_flat`, `LGT.GroupElement.exists_corner_field`, `LGT.GroupElement.exists_corner_plaquette`, `LGT.GroupElement.exists_confinement_higgs` |
| 6, two states | `Examples/GroupPlane/TwoFieldPotential.lean`, `Examples/LargeGroupHiggsStates.lean` | `LGT.GroupPlane.twoFieldPotential`, `LGT.GroupElement.exists_invariant_lowest`, `LGT.GroupPlane.exists_twoFieldState`, `LGT.GroupPlane.exists_confinement_higgs_states` |
| 7 | `Net/GapCurvature.lean`, `Examples/GapDifferentiable.lean`, `Models/PureGauge/StrongFields.lean`, `Examples/StrongFieldTorus.lean`, `Examples/LargeGroupLineEnds.lean` | `LGT.GapCurvature.le_inner_of_gap`, `LGT.GroupElement.curvature_le`, `LGT.GroupElement.exists_hasDerivAt_energy`, `LGT.GroupElement.hasOneLevel_twoFieldHamiltonian`, `LGT.GroupElement.hasGap_of_mem_strongRegion`, `LGT.GroupElement.joinedIn_strongRegion`, `LGT.GroupElement.exists_line_ends`, and in `Examples/LargeGroupLineLength.lean` `LGT.GroupElement.exists_line_length` |

The jumps in `Examples/MatterPressure.lean` are for the theory with matter variables in `G` on the vertices, with no Gauss law; the theorems of `Examples/LargeGroupHiggsLine.lean` are for the links alone.

Not proved: gaps and the number of the low levels near the line (an outline is in section 9), and where the line ends.

## 9. A gap right up to the line: a check on paper

**Status.** January 2027. An outline by one AI author. Not in Lean, not read by a second reader, no step tested by a program.

**Claim.** Let `2a > b`, `q ≥ q₀`, quotients at most `K`. There is `g = c min(a, b, J) > 0` such that for every `h ≠ h_c` with `h ≥ J/4` and every `L ≥ L₀(h)` there is one ground state, with a gap of at least `g`. So `g` does not go to zero at the line; only `L₀(h)` diverges there.

**Idea.** The cells give at most two low levels for every `h`, one for each phase, and the slopes of the energies exclude the second one for `h ≠ h_c`. No expansion is used.

1. **One sea.** Take the history in infinite time for the ground state of `M` (section 1) on the `L`-torus. `P(all cells in X are bad) ≤ u^{|X|}` by section 5. So, up to a probability `C L² t (Cu)^{cL}` in a time `t`, all connected sets of bad cells have a diameter below `L/4`. Then the good cells outside them are of one kind: a Higgs sea or a confinement sea. Topological order does not occur, by section 6. The sea changes only through a wall of at least `c L²` bad cells.
2. **The sea separates.** In a good Higgs cell the links in the unitary gauge have the value one. For the confinement sea expand `exp(b ∫ 1{flat})` and `exp(h ∫ 1{true})` into marks, at which the constraint holds. A good cell of this kind has no marks, and each of its variables is renewed. So the weight of renewals and marks, the number of consistent values, factorizes along a closed surface of such cells, for every finite group.
3. **Decay.** Take two independent copies. If a surface of cells that are good in both separates the times `0` and `t`, the exchange of the copies on one side shows that the covariance vanishes. Inside one sea, without such a surface, there is a chain of bad cells of length `t/τ`. So covariances in one sea are at most `C_f u^{c t/τ}`, a rate of the order `log q/τ ~ min(a, b, J)`. The functions `f(g)` times the positive ground state `Ω` span all states of the links. Hence **at most two levels lie below `E₀ + g`**, and a state `ψ ⊥ Ω` in the second one is `fΩ` with `f` nearly a function of the kind of the sea.
4. **The slopes.** Let `h > h_c`, and choose `h_c < h' < h`. For `L ≥ L₀(h')` the density of the links with `g_e ≠ 1` in the ground state is at most `2ε` at `h'` (section 6), and so at all couplings above `h'`, as `E₀` is concave. So the confinement sea has a probability of at most `3ε`, and since `f` has mean zero, `ψ` is mostly in that sea: its density is at least `1 - Cε`. So where `E₁ - E₀ < g`, this difference grows with `h` at a rate of at least `L²`. Going down from `h`, it would vanish before `h - g/L² > h'`, with the ground state still in the Higgs sea; but the ground state is unique for every coupling. So `E₁ - E₀ ≥ g` at `h`. For `h < h_c` exchange the two seas.

**The first step that could fail** is the third one, in two places. (i) The covariance has to be bounded although the sea can change: for a fixed `L` and `t → ∞` walls do occur, and "inside one sea" is an event for the whole time. One has to cut the time into pieces, treat the walls as rare events with a weight `u^{cL²}`, and compare this with the unknown, perhaps smaller, probability of the other sea. (ii) The estimate of bad cells holds for the whole measure, and not for the measure restricted to the improbable sea; the bound for `ψ` in step 4 needs it there. If (ii) fails, one needs lower bounds for restricted partition functions, which is the main part of the theory of Pirogov and Sinai. Away from a window `|h - h_c| ≤ q^{-c} max(a, J)` the energy lemma alone should exclude the other sea, and then neither (i) nor (ii) is needed. That weaker statement would be the one to prove first.

**What exists in Lean.** The bad cells and the phases for two times: `LGT.MatterCells.total_true_le_pow`, `LGT.MatterCells.phase_eq`. The densities on both sides up to `h_c`: `LGT.GroupElement.exists_confinement_higgs_rpow`. Concavity, and the move of a coupling for a given state: `LGT.GroupElement.IsLowest.energy_le_add`. The number of low levels from two times in the ground state: `LGT.GroundStateLevels.card_levels_le_of_twoTime`, for every symmetric matrix with a positive ground state. If the functions that have the mean zero in each of `n` phases have two-time correlations of at most `C_f e^{-gt}` at arbitrarily large `t`, there are at most `n` levels below `E₀ + g`; `C_f` may depend on `L`. With traces, as in `LGT.TraceSpectrum.weight_mul_norm_sub_le`, the states with static charges would enter. For the ordered side of the Potts model the whole chain from separating cells to a gap is there, but it uses the order of the random clusters, which is missing for two fields and for nonabelian groups. Missing: the contours on the torus for three kinds of cells, the marks of step 2, and the exchange of two copies.

## 10. Earlier work

The picture is not new; what is added is a proof, for every finite group of large order and in the Hamiltonian formulation.

* P. Ginsparg, Y. Y. Goldschmidt, J.-B. Zuber, *Large q expansions for q-state gauge-matter Potts models in Lagrangian form*, Nucl. Phys. B 170 [FS1], 409 (1980) (introduction, section 4 and conclusions read). They treat Euclidean Potts gauge models with matter in three and four dimensions by expansions in powers of `q^{-1/d}` and Padé approximants. Their phase diagram has a free-charge region, a confinement and a Higgs region, which meet at a triple point. The line between confinement and the Higgs region is of first order for large `q`; at `q = ∞` it does not end, and for finite `q` in three dimensions it ends, since the latent heat across it vanishes. This is a calculation of series, not a proof. By the authors the Hamiltonian form is a strongly anisotropic limit, and where the transitions are of first order it is a different theory, so their numbers do not carry over.
* J. B. Kogut, Phys. Rev. D 21, 2316 (1980) (not read; as described in the paper above): the Hamiltonian version of the `q`-state model, solvable at `q = ∞`, with corrections in powers of `1/q`. This is the closest predecessor of the two-sided bound and of the three regimes.
* E. Fradkin, S. H. Shenker, Phys. Rev. D 19, 3682 (1979) (abstract read): confinement and Higgs couplings are connected without a transition, in the Euclidean formulation.
* R. Kotecký, S. B. Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract read): a proof of first-order transitions for classical Potts models with many states, and for pure Potts gauge models with a large finite group.

Three web searches (December 2026) found no proof of a first-order transition between the confinement and the Higgs regime, and none that such a line ends. That is weak evidence.
