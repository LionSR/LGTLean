# First-order transitions of the theory with two fields, for gauge groups of large order: a check on paper

**Status.** January 2027. Sections 1 to 7 are proved in Lean, with the declarations named in section 8; section 9 is proved there as far as it says so. The argument on paper has been read by one independent AI reader, whose corrections to section 6 are included, and by no human expert. The two points marked *(numbers)* were tested on small examples by a program. The background is `large_group_quantum_transition.md`, section 3, which is in Lean; the notation is the one there.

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

**No local observable jumps on the way around.** Let `C = 480 e` and `K > 2C`. In the region `C m < δ(a, h)` the expectation of every local operator in the ground state converges as the torus grows, with an exponential rate, for every finite group. For an operator `A` on `n` links the limit `ω_p(A)` satisfies `|ω_p'(A) - ω_p(A)| ≤ 4 · 2^{n/2} e^{n/4} ‖A‖ |p' - p|/m`, `p = (a, h)`. On every torus the two densities, of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1`, are Lipschitz continuous with constants that do not depend on the size. On the straight segment between the same two points both densities drop from at least `1 - ε` to at most `ε` at `h_c`. So no local observable separates the two regimes: this is `LGT.GroupElement.exists_smooth_path_around_jump`. *Proof:* the ground state is analytic in the couplings of the plaquettes and the stars (`LGT.ProductVacuum.exists_dressed_product` and its expansion); treat a change of `a` and `h` as a further small term on each link, and use the lemma of Schwarz in its coupling. Nothing is said on loops that grow with the system, and the limits are those of the ground states on tori; the plane may have other ground states.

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
| 7 | `Net/GapCurvature.lean`, `Examples/GapDifferentiable.lean`, `Models/PureGauge/StrongFields.lean`, `Examples/StrongFieldTorus.lean`, `Examples/LargeGroupLineEnds.lean` | `LGT.GapCurvature.le_inner_of_gap`, `LGT.GroupElement.curvature_le`, `LGT.GroupElement.exists_hasDerivAt_energy`, `LGT.GroupElement.hasOneLevel_twoFieldHamiltonian`, `LGT.GroupElement.hasGap_of_mem_strongRegion`, `LGT.GroupElement.joinedIn_strongRegion`, `LGT.GroupElement.exists_line_ends`, in `Examples/LargeGroupLineLength.lean` `LGT.GroupElement.exists_line_length`, and for the observables `Reduction/ProductVacuum/SiteExpectation.lean`, `Models/PureGauge/StrongFieldExpectation.lean`, `Examples/StrongFieldPlane.lean` and `Examples/LargeGroupSmoothPath.lean` with `LGT.GroupElement.exists_smooth_path_around_jump` |
| 9, part A | `Examples/TwoFieldLevels.lean`, with the files named in section 9 | `LGT.GroupElement.exists_two_levels`, `LGT.GroupElement.exists_two_levels_and_no_gap` |
| 9, part B-I | `Examples/TwoFieldRegimes.lean`, `Examples/TwoFieldGap.lean` | `LGT.GroupElement.exists_gap` |

The jumps in `Examples/MatterPressure.lean` are for the theory with matter variables in `G` on the vertices, with no Gauss law; the theorems of `Examples/LargeGroupHiggsLine.lean` are for the links alone.

That there is only one low level on each side of the line is proved in section 9, part B. Not proved: where the line ends.

**Other dimensions.** The two-sided bound holds on `(ℤ/L)^d` for every `d ≥ 2` (`LGT.GroupElement.exists_groundEnergy_two_fields_dimensions`). The corners in `h` and in `b` for every `d ≥ 2` are `LGT.Hypercubic.exists_corner_field` and `LGT.Hypercubic.exists_corner_plaquette` (`Examples/CubeCorner.lean`), for the limit of the energy per vertex, which exists by `LGT.Hypercubic.exists_energyDensity` (`Examples/CubeCornerLimit.lean`); see section 3.10 of `large_group_quantum_transition.md`.

## 9. The low levels near the line

**Status.** January 2027. **Part A is proved in Lean**, `LGT.GroupElement.exists_two_levels` (`Examples/TwoFieldLevels.lean`): *for every `K ≥ 1` there is `q₀` such that for every finite group with at least `q₀` elements, abelian or not, all couplings `a, b, J ≥ s > 0` with `a, J ≤ K s` and `2a - b ≥ s/K`, every `h ≥ 0` and every torus of even size `L ≥ 2`, a space of states with energies below `E₀ + s/(2¹⁸ K)` has dimension at most two.* **Part B-I is proved in Lean**, `LGT.GroupElement.exists_gap`: one ground state with a gap for all fields `h` outside of a window of the width `s q^{-1/200}` around `(2a + J - b)/2`. **Part B-II is proved in Lean**, `LGT.GroupElement.exists_gap_of_ne` (`Examples/TwoFieldOneLevel.lean`): for every `h ≠ h_c` there is `L₀(h)` such that on every torus of even size `L ≥ L₀(h)` there is one ground state with the gap `s/(2²² K)`. So for no `h ≠ h_c` does the gap close as `L` grows. **Part C is proved in Lean**, `LGT.GroupElement.exists_exponential_gap`: on every large torus of even size there is a field near `h_c` at which two levels are at most `C L⁴ e^{-L/16}` above the lowest energy.

An independent AI reader found a gap in the first version, which used two copies of the history and the sea of each one, and proposed the argument of part A. What the first version did wrong: the improbable phase is not controlled by the estimate of bad cells, which holds for the whole measure only. The exchange was also tested by a program. No human expert has read the argument on paper; the proofs in Lean are complete.

Let `L` be even, `q ≥ q₀`, quotients at most `K`, and `2a - b ≥ min(a, b, J)/K`. Let `τ` be the length of a slab, `u = q^{-c}`. The history is the one of the ground state, as a limit of tori `L × L × m`, `m → ∞`.

**Cells.** The weight of "all cells are topologically ordered" is at most `q^{3N} e^{(b+J)NT}`, and `Z ≥ e^{(2a+J)NT}`. So by the chessboard estimate such a cell costs `e^{-τ(2a-b)}`, and is counted as bad. Two kinds are left.

* *Higgs*: in the links `u_e = φ_x⁻¹ g_e φ_y` all values in the cell are one. The updates of `φ_v` move the four links at `v`. The variables `g`, `φ` themselves are not good enough: the `φ_v` on the two sides of a surface may differ.
* *Clean*, for confinement: every link of the cell is renewed in the first half of the slab and again in the second half, each time with a value other than one, and no constraint at one of its links or at its plaquette is used. "Used" refers to the marks of the expansion of `exp(b ∫ 1{flat})` and `exp(h ∫ 1{true})`; one takes the joint law of the values, the renewals and the marks.

A cell that satisfies one of these conditions is good, unless one of the neighbours satisfies the other condition; then both are bad. Neighbours share at least a corner in space and are at most one slab apart. All other cells are bad. So on a connected set of good cells there is one kind.

### Part A: at most two low levels, for every `h`, also at `h_c`

**Claim.** There is `g = c min(a, b, J) > 0` such that for every even `L` and every `h ≥ 0`, with the bounds above, at most two eigenvalues of `H` are below `E₀ + g/2`. In Lean, with `c` a constant divided by `K`.

1. **An identity.** Take three independent copies `x₁, x₂, x₃` of the history, and for eigenstates `fΩ`, `f'Ω` with the energies `E₁`, `E₂` the function `F = det(1, f, f')(x₁, x₂, x₃)`. For orthonormal states `E[F(0) F(t)] = 6 e^{-t(E₁ + E₂ - 2E₀)}`. In Lean for any number of copies and every symmetric matrix with a positive ground state: `LGT.CopyLevels.sum_twoTime_det`.
2. **The exchange.** Call a cell good if it is good in all three copies. Suppose that a connected surface of good cells separates the times `0` and `t`. On it each copy has one kind. There are two kinds, so **two of the three copies agree**. Exchange these two on the side of the time `0`. This preserves the law, since the weight factorizes along the surface; `F(0)` changes its sign and `F(t)` does not. So these histories contribute nothing.
3. **The rest.** Without such a surface a chain of bad cells connects the two times, where neighbours may share a corner only. So `|E[F(0) F(t)]| ≤ C_F L² (C u)^{c t/τ}` for all `t`. `C_F` may depend on `L`. Hence `E₁ + E₂ - 2E₀ ≥ g`. A minimal separating set in (torus) `×` (time) is connected, since every loop of the torus can be moved to a time where it does not meet the set. ∎

Nothing is conditioned on a phase, and no corner of the energy is used. In general, `n` kinds and `n + 1` copies give at most `n` levels below `E₀ + g/n` (`LGT.CopyLevels.card_levels_le_of_antisymmetric`).

**The surface.** Let `𝒢` be the set of the cells that are good in all three copies, `B` the cells that are connected with the time `0` outside of `𝒢`, `T` the component of the time `t` in the complement of `B`, and `S ⊂ T` the cells with a neighbour in `B`. All cells of `S` are good, and the cells below `S`, that is outside of `T`, have no neighbour in `T` but in `S`. Exchange the first pair of copies, in a fixed order, that has the same kind on `S`.

**The exchange** is made for each line in time, of a link or of a vertex, and not for each cell: where the surface steps in time, one cell of `S` contains lines of both sides. In a slab a line is *below* if it is in a cell below `S`, *above* if it is in a cell above `S`, and *on* `S` if all its cells in this slab are in `S`; the first two exclude each other, since cells with a common line are neighbours. Lines below are exchanged, lines above are not, and between them the change is in the middle of the first slab on `S`. The marks of a plaquette are exchanged if its cell is below `S`.

**Why it preserves the law.** Describe a history by its events: the renewal of a link `e` by `P_e`, with the new value; the event `(v, s, x)` of `R_v`, which moves the four links at `v` by `x ∈ G`; and the marks. The density is a product over the events, times the condition that a link is constant between its events and that the constraint holds at each mark.

* *Clean cells of `S`.* A line on `S` has a renewal before and after the middle of the slab, and its cells have no marks. So its value there enters in no condition, and the exchange only changes which value is forgotten.
* *Higgs cells of `S`.* Both copies have the value one on all links, so the lines fit, and the events of `R_v` at the corners have `x = 1`.
* *The good cells do not change.* In a cell of `S` the conditions are for each line alone, or say that there are no marks; so they hold after the exchange, with the same kind. A cell below `S` has the old data of the other copy, and its neighbours are below `S` or in `S`, where the two copies have the same kind. So also the condition on neighbours is exchanged with the copy. Hence `𝒢`, `S` and the pair are the same, and the map is an involution.

One renewal in a slab is not enough: after the exchange a cell of `S` may have none in one of the copies. The argument for the surface is by the coordinator of this work, the one for the lines by the author.

That the new value in a clean cell is not one was added in the Lean proof: a mixture of lines of two clean cells could otherwise by accident be a Higgs cell. It costs a power of `1/q`. The renewal of the vertices is not needed.

**In Lean**, for abstract histories of links with renewals, moves and marks, with cells over any connected graph, and more than two copies: `LGT.EventHistory.abs_sum_surface_le` (`Net/SurfaceRule.lean`). *The mean of `F₀ F₁`, `F₀` antisymmetric in the copies and a function of the values at the beginning, `F₁` a function of those at the end, is at most `sup |F₀ F₁|` times the weight of the families of histories in which a chain of cells that are not good joins the first slab with one of the last two.* This is step 2 and the first sentence of step 3. The parts are

* the surface is connected: `LGT.Surface.eq_of_locally_constant` (`Net/SeparatingSurface.lean`). The proof uses no topology: the indicator of a part of the surface is a closed cochain mod 2 that vanishes at the time `0`, and is summed along the lines in time;
* the exchanged histories are valid: `LGT.EventHistory.fits_surface`, `LGT.EventHistory.Fits.valid_exchange` (`Net/SurfaceFlags.lean`, `Net/SurfaceExchange.lean`, `Net/EventHistory.lean`);
* the good cells do not change: `LGT.EventHistory.isGoodCell_exchange`;
* the cancellation: `LGT.EventHistory.sum_rule_eq_zero` (`Net/CopyExchange.lean`).

**The levels, in Lean.** Let `M` be the sum of the operators of the events with their rates, symmetric, with a positive eigenvector for the eigenvalue `l`.

* The sum over the histories with short steps converges to `e^{tM}`: `LGT.EventHistory.tendsto_sum_weight` (`Net/HistorySum.lean`).
* If the weight of three histories with a chain from the first slab to one of the last two is at most `C e^{3tl} e^{-gt}`, for arbitrarily large `t` and all short steps, then at most two eigenvalues of `M` are larger than `l - g/2`: `LGT.EventHistory.card_levels_le_of_chainBound` (`Net/HistoryLevels.lean`), with `n + 1` copies and `n` levels in general.
* The theory of section 1, for every finite group on every connected finite lattice with plaquettes, in any dimension, has this form with `M = C - H`: `LGT.GroupElement.twoFieldHamiltonian_ofReal`. So if the weight of the chains is small, then a space of states with energies below `E₀ + g/2` has dimension at most two: `LGT.GroupElement.finrank_le_of_chainBound` (`Models/PureGauge/TwoFieldHistory.lean`). Here there is one cell for each plaquette and one for each link, and two cells are neighbours if each has a link at the same vertex.

That the weight of the chains is small (`LGT.EventHistory.ChainBound`) is a hypothesis of the last two theorems. **On the square torus it is proved**: `LGT.MatterCells.chainBound_torus` (`Examples/TwoFieldChains.lean`), see the list below. On `(ℤ/2ℓ)^d` it is proved for every `d ≥ 2`: `LGT.Hypercubic.chainBound_cube` (`Examples/CubeChains.lean`). On other lattices it is not.

**Test.** `scripts/numerics/check_copy_exchange.py`, for `G = S₃` on the `4 × 4` torus with 7 slabs of 4 steps: 2000 exchanges of random histories with a band of good cells that is not flat, about half of them for each kind, with cells of both kinds elsewhere. In all of them the surface is connected, the histories after the exchange are valid, the events are kept, the good cells and the kinds on `S` are the same, and the map is an involution. With one renewal in a slab, or without the condition on neighbours, the script finds failures. This is a test of the map, not of the estimate in step 3.

**Consequence, in Lean** (`LGT.GroupElement.exists_two_levels_and_no_gap`). At most two levels below `E₀ + s/(2¹⁸ K)` for every `h ≥ 0`. In every neighbourhood of `h_c` one level is not enough: for every `g > 0` there are couplings `h` there and arbitrarily large tori on which there is not one ground state with a gap `g`. Otherwise the energy would be differentiable at `h_c` (section 7), where it has a corner (section 6). In the second statement the size of the torus may be odd.

### Every dimension

Let `d ≥ 2`, `D = d(d-1)/2` and `h* = (d a + J - D b)/d`. Let `a, b, J ≥ s > 0`, `a, J ≤ K s` and `d a - D b ≥ s/K`: the topologically ordered state has a larger energy per vertex than the confined one. This is `2a - b ≥ s/K` for `d = 2`. **In Lean** (`Examples/CubeLevels.lean`), for every finite group with at least `q₀(d, K)` elements, abelian or not, and every torus `(ℤ/2ℓ)^d`, `ℓ ≥ 1`, with a number `c > 0` that depends on `d` only:

* `LGT.Hypercubic.exists_gap`: *for every `h ≥ 0` with `|h - h*| ≥ s q^{-1/10}` there is one ground state, with a gap of at least `c min(s/K, |h - h*|)`;*
* `LGT.Hypercubic.exists_two_levels`: *for every `h ≥ 0` a space of states with energies below `E₀ + c s/K` has dimension at most two.*

So there is a gap on both sides of the line, outside of a window that shrinks with the order of the group. No convergence of the energy per vertex is used. The numbers `c` and `q₀` are not computed.

The steps are those of the list below, with these differences.

* The boxes are cubes in half slabs. A cube is off if it is in no allowed phase. There are four classes of such cubes: bad for all three phases, and one for each phase. They are estimated separately: bad cubes as for the corner (`LGT.Hypercubic.sum_bad_le`), and a phase that is not allowed by the chessboard estimate for the property "the cube is in this phase" (`LGT.Hypercubic.sum_phase_le`, `Examples/CubeTwoKinds.lean`). If all cubes are in one phase, the variables that are constant in it never change, so each slab has the weight `e^{σ E}` with the rate `E` of the phase, and an allowed phase with a larger rate is a lower bound for the whole sum. Of `n` cubes that are off at least `n/4` are of one class (`LGT.Hypercubic.sum_off_le`). So the energy inequality E1 for each choice of the allowed phases is not needed.
* The length of a slab is `T/μ`, `μ = min(s/K, |h - h*|)`, with `T` depending on `d` only. The order of the group enters through `(max(a, J)/μ)^8 ≤ c₀ q` only, which gives the window.
* B1 and B3 hold on every finite lattice: `LGT.MatterVariables.isKind_of_hasRegime` (`Examples/MatterRegimes.lean`), `LGT.MatterVariables.sum_weight_le_closed` (`Examples/MatterLift.lean`). B2 is `LGT.Hypercubic.exists_off` (`Examples/CubeGoodCells.lean`), and the chains are in `Examples/CubeChains.lean`.

**The corner and the levels together** are `LGT.Hypercubic.exists_phase_diagram` (`Examples/CubePhaseDiagram.lean`): one corner `h_c` of the energy in `h`, one ground state with a uniform gap for every `h ≠ h_c` on large tori, the gap outside of the window on every torus, at most two low levels for every `h`, and in every neighbourhood of `h_c` couplings and arbitrarily large tori without one ground state with a given gap. **The line of these transitions ends** for strong fields, `LGT.GroupElement.exists_line_ends_dimensions`, as in section 7.

**The curve.** `LGT.Hypercubic.exists_transition_line` (`Examples/TransitionLineDimensions.lean`): for `m = max(b, J)` and `d m/2 ≤ a ≤ K m` the field `h_c(a)` is Lipschitz continuous in `a`, and the two sides of the curve are joined by a path in the region of strong fields. At `h_c` the density of the plaquettes with nontrivial holonomy jumps together with that of the links with `g_e ≠ 1` (`Examples/CubeDensities.lean`). The reason: the lower bound of the energy, for the couplings `(a, b, J, h) = (1/d, 1/D, 0, 0)`, `(1/d, 0, 0, 1/d)` and `(0, 0, 1, 1/d)`, says that in every state the densities of flux and of nontrivial plaquettes have a sum of at least `1 - 1/√q`, and so have those of flux and of links with `g_e ≠ 1`, and those of charges and of such links. With the upper bound of the lowest energy this gives the plaquettes from the links, for `d a - D b ≥ s/K`.

**One level for every `h ≠ h_c`** is `LGT.Hypercubic.exists_gap_of_jump` (`Examples/CubeOneLevel.lean`): *there is `c > 0`, which depends on `d` only, such that for `q ≥ q₀(d, K)` and every `h ≥ 0`, `h ≠ h_c`, all tori `(ℤ/2ℓ)^d` with `2ℓ ≥ L₀(h)` have one ground state with a gap of at least `c s/K`.* The proof is that of part B below, with these differences.

* Each column of cubes meets each of the `M₀/4` layers, so the layers have `(2ℓ)^d M₀/4` places. At each of them a box is off, or one of the two copies is in the phase that is not that of the ground state (`LGT.Hypercubic.card_layers_le`, `Examples/CubeStuck.lean`).
* For the cost of a cube in this phase only the `d` links at its lowest vertex are counted (`LGT.Hypercubic.sum_inPhase_le`, `Examples/CubeTilt.lean`). They are different for different cubes, so the number of the cubes that share a link does not enter.
* The weight `u` of a box that is off is a number that depends on `d`, in place of a power of `1/q`. The length of a slab is `T K/s` with `T` depending on `d` only, so `log q` does not enter either.
* The slope of the energy has to be known up to `d/256`. This is the corner with a small error, and the convergence of the energy per vertex gives the finite tori. So there is no bound for `L₀(h)`.

**Two levels near `h_c` are exponentially close**, as in part C below: `LGT.Hypercubic.exists_close_levels` (`Examples/CubeExponential.lean`). *For every `δ > 0` and every even `L ≥ L₀(δ)` there is a field `h` with `|h - h_c| < δ` at which two levels are at most `E₀ + 6 (da + Db + J + dh) L^{2d+1} e^{-L^d/16}`.* The exponent is proportional to the volume of space. In space-time a passage from one phase to the other needs a wall transverse to time, which has this area. The steps are those of part C. Only the estimate of the intermediate densities is new (`Net/{TorusPotential,TorusClusters,SliceClusters}.lean`, `Examples/CubeWindow.lean`):

* Take the cubes in `ℓ` consecutive half slabs, and run this window forward and back. This gives the cells of the torus `(ℤ/L)^{d+1}`. Let `K` be the cells whose cube is off in its half slab or in the next one. Outside of `K` two cells of one box are in the same phase. Given cells `A` belong to `K` with at most the probability `(2 u^{1/4})^{#A}`, `u` the number for the cubes that are off.
* The change of the phase is a field on the links of the dual lattice with values in `ℤ/2`. Each component `γ` of `K` has its own part of it, without flux through the squares. If `#γ < L^d`, then `γ` misses a line in each direction, so its part is the gradient of a function `ψ_γ` with values in `ℤ/2`.
* *If `γ` does not meet the first half slab, then `ψ_γ` is constant there. Otherwise it has one of its values on at most `(2d + 1) #γ` cubes of it.* Some half slab contains at most `#γ/L` cells of `γ`. In it use the isoperimetric inequality `2 #S #Sᶜ ≤ L^d L Σ_i #∂_i S`, which follows from `D(v + w) ≤ D(v) + D(w)` for the number `D(v)` of the points `x` such that one of `x`, `x + v` is in `S`. So `ψ_γ` has one of its values on at most `2d L (#γ/L)` cubes there. In the first half slab it is the same, except in the at most `#γ` columns with a cell of `γ`.
* So one phase fills the first half slab up to `Σ_γ (2d + 1) #γ` cubes, the sum over the components that meet it. This sum has an exponential moment, whose logarithm is at most a small constant times `L^d`. So it is at least `L^d/(4N)` with at most the probability `e^{-L^d/(8N)}`, and a component with `#γ ≥ L^d` has a smaller one.

A bound with only one half slab gives the exponent `L^{d-1}`, which is too small. The steps after this hold on every finite lattice (`Models/PureGauge/TwoFieldCut.lean`).

**A lower bound with the same power of `L`**: `LGT.Hypercubic.hasGap_torus` and `LGT.Hypercubic.IsTransition.splitting` (`Examples/CubeSplitting.lean`). *On every torus and for all `a > 0`, `b, J, h ≥ 0` there is one ground state with a gap of at least `a e^{-(R/a + d log q) L^d}`, `R = da + Db + J + dh`.* So at the field above the distance of the two levels is between `e^{-C L^d}` and `e^{-c L^d}`, and the constants are different. This holds on every finite lattice with `N` links (`LGT.TwoFieldSplitting.hasGap`, `Models/PureGauge/TwoFieldSplitting.lean`): `M = C - H` has entries that are not negative, and `M^N` has entries of at least `N! (a/q)^N`, since one electric term renews one link. So the entries of `e^{M/a}` are at least `q^{-N}`. If `Ω` is the positive eigenvector with the norm one, then `e^{M/a} - q^{-N} ΩΩᵀ` is still not negative, so the other eigenvalues of `e^{M/a}` are smaller by at least `q^{-N}` (`Net/SplittingLowerBound.lean`).

**The transition on a finite torus**: `LGT.Hypercubic.exists_rounding` (`Examples/CubeRounding.lean`), a clause of `LGT.Hypercubic.IsTransition`. *For every `δ > 0` and every even `L ≥ L₀(δ)` there is a field `h_L` with `|h_L - h_c| < δ` at which two levels are as close as above, and at every field `h ≥ 0` with `|h - h_L| ≥ s/(d L^d)` there is one ground state with a gap of at least `c s/K`.* Here `L₀` does not depend on `h`. The steps are those for `d = 2` (`Examples/TwoFieldRounding.lean`) and hold on every finite lattice, `LGT.TwoFieldCut.exists_slope_of_crossing`.

**Each regime persists at `h_L`**: `LGT.Hypercubic.IsTransition.persistence` (`Examples/CubePersistence.lean`). *Let `f` be the lowest state of one of the two parts at `h_L`, `ε = 3 (da + Db + J + dh_L) L^{2d+1} e^{-L^d/16}` and `g = c s/K`. If the field at the time `t` is `η(t)`, continuous, and `ψ` solves the Schrödinger equation with `ψ(0) = f`, then `‖ψ(t) - e^{-iE₀t} f‖ ≤ 2 √(ε/g) + 2 ε t + d L^d ∫₀ᵗ |η - h_L|`, and the weight of the other part in `ψ(t)` is at most the square of this.* So at `h_L` the system stays in its regime for all times much shorter than `1/ε`, which is exponentially large in the volume `L^d`. The argument is given below, at the end of section 9. It holds on every finite lattice at a field at which the two parts have the same lowest energy: `LGT.TwoFieldCut.IsCrossing.persistence` (`Models/PureGauge/TwoFieldPersistence.lean`).

Not proved: a value for `L₀(δ)`, and the tension of a wall as the constant in the exponent.

**Two ground states of `ℤ^d` at `h_c`**: `LGT.Hypercubic.IsTransition.exists_two_states` (`Examples/GroupLattice/TwoStates.lean`). *At `h_c` the dynamics of the infinite lattice has two different ground states, both translation invariant. In the first one every link has a value other than one with a probability of at least `1 - dε`, and every plaquette nontrivial holonomy with at least `1 - Dε`. In the second one these probabilities are at most `dε` and `Dε`.* They are limits of the ground states of tori of even size with fields `h_n → h_c`, `h_n < h_c` for the first one and `h_n > h_c` for the second. The general part is `LGT.GroupLattice.exists_limitState` (`Examples/GroupLattice/{ShiftLattice,LimitStates}.lean`, `Models/PureGauge/{LatticePotential,TwoFieldSymmetry}.lean`, `Net/{CoverPotential,PlacedStates}.lean`): for `h_n → h` and `L_n → ∞` a subsequence of the ground states of the tori converges to a translation invariant ground state of `ℤ^d` at `h`. Not proved: that these two are the only ones. The matter field is in the unitary gauge, so there is no gauge symmetry for `h > 0`.

**Exponential clustering at every field other than `h_c`**: `LGT.Hypercubic.IsTransition.exists_clustering_state` (`Examples/GroupLattice/Clustering.lean`). *For every `h ≥ 0`, `h ≠ h_c`, there is a translation invariant ground state `ω` of `ℤ^d` such that `|ω(BX) - ω(B) ω(X)| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κn}` for all operators `B` and `X` on finite sets of links at the distance `2n`, `|Z|` the number of the links of `X`. `C` and `κ > 0` are the same for all `h ≠ h_c`.* It holds for every limit of ground states of tori of even size. The reason is the gap of the tori, which is the same number for all these fields, and the bound for the propagation (`ManyBody.exists_clustering_onsite`, `Models/PureGauge/TwoFieldClustering.lean`, `Net/PlacedMatrices.lean`).

**The two states at `h_c` are pure and have a gap**: `LGT.Hypercubic.IsTransition.exists_pure_phases` (`Examples/GroupLattice/PureStates.lean`). *The two ground states of `ℤ^d` at `h_c` are pure, they have the gap `g` of the tori, and their correlations decay exponentially. At every other field `h ≥ 0` there is a translation invariant ground state with the same properties, the same `g` and the same constants.* On the tori at `h_c` itself the distance of the two lowest levels is exponentially small. But the two states are limits for fields `h_n → h_c` from below and from above, where the tori have the gap `g`, the same for all `n`. This gap passes to the limit: in the representation of the state the Hamiltonian has no spectrum in `(0, g)`, and zero is a simple eigenvalue (`ManyBody.ConvergesTermwise.hasGap`, `Net/LimitGap.lean`, in the form of `ManyBody.HasGap`). A state with a gap is pure (`ManyBody.HasGap.mem_extremePoints`, `Net/GappedPure.lean`): up to a small error split `X` with smooth filters into `F + G`, where `F` raises the energy by less than `g`, or lowers it, and `G` raises it. Then `FΩ = ω(X)Ω` and `G*Ω = 0`, so `|F - ω(X)|²` and `|G*|²` have the mean zero in `ω`, hence in every state `ω'` with `t ω' ≤ ω`, `t > 0`, and `ω'(X) = ω(X)`. Not proved: that every ground state at `h_c`, or every translation invariant one, is a mixture of these two.

### Step 3 as a list of inequalities

For the square torus with `L = 2ℓ`. The last column names the proofs. `ℓ` is fixed and the time goes to infinity, so constants may depend on `L`, but the rate must not. Divide each slab of the surface argument into two halves, and call a plaquette in a half slab a *box*. A box is *value-good* if in `(g, φ)` it is in the confinement or in the Higgs regime, as in section 3, and *value-bad* otherwise; the boxes with topological order are value-bad here.

| | statement | in Lean |
|---|---|---|
| A1 | **Energy.** A configuration with the types of the variables has at most the weight `Λ^{L²} w^{-k}`, `k` the number of the plaquettes of the wrong type. | yes, also with topological order as a wrong type: `LGT.MatterCells.share_twoKind_le`, if `β w ≤ A²` for the weights of a step. This is where `2a > b` enters |
| A2 | **Counting, open in time.** The weight of the histories that are value-bad in a family of boxes without common variables. | yes, for any kinds of good cells: `LGT.LinkHistory.sum_badCells_le` |
| A3 | **Reflections.** The factors of the boxes are reflection positive in space and time. | yes: `LGT.MatterCells.isReflective_off` |
| A4 | **Chessboard, closed in time.** `P(all boxes in S are value-bad) ≤ u^{#S}`. | yes, on `L × L × 2m` for every even `L` and `2m ≥ 3120`, `u = 18 q^{-1/1024}`: `LGT.CellChessboard.longTotal_le_pow_mul`, `LGT.MatterCells.sum_off_le` (`Examples/LongChessboard.lean`, `Examples/MatterTwoKinds.lean`) |
| B1 | **Events and values.** If a plaquette is in the confinement regime in both halves of a slab, the cell of each of its constraints is clean; if it is in the Higgs regime in both halves, the cell is fixed. | `LGT.MatterCells.isKind_of_hasPhase` (`Examples/TwoFieldGoodCells.lean`) |
| B2 | **Not good means value-bad nearby.** If a cell is not good for three copies, then in one copy there is a value-bad box at a bounded distance. | `LGT.MatterCells.exists_off` |
| B3 | **Lift.** The links `u` with moves at the vertices, as links `g` and matter `φ` that are renewed alone. The weight is the same, and the sum over the events for given values is the weight of the closed histories. | `LGT.MatterCells.sum_step`, `LGT.EventHistory.sum_weight_path_le` (`Examples/TwoFieldLift.lean`, `Net/HistoryPaths.lean`) |
| C1 | **Chains.** A chain of cells that are not good over `M₀` slabs gives a self-avoiding chain of at least `M₀/κ` pairs (copy, value-bad box) with bounded steps. | `LGT.MatterCells.exists_chain_off`, `LGT.ChainCount.exists_isChain_of_below`; `κ = 7/2` |
| C2 | **Sum over the chains**, for three independent copies: at most `C_L (Δu)^{M₀/κ}`. | `LGT.ChainCount.sum_chains_le` (`Net/ChainCount.lean`), `LGT.MatterCells.badWeight_le`; `Δ = 2205` |
| D1 | **From open to closed.** One more slab joins the end with the beginning with a weight of at least `c₀ > 0`, for all short steps; `c₀` may depend on `L`, `q`. | `LGT.MatterCells.sum_weight_le_closed`; `c₀` is the product of `τa/q` over the links and `τJ/q` over the vertices |
| D2 | **The total weight** of the closed histories of the length `t` is at most `C_L e^{tl}`, with `l` the largest eigenvalue. | `LGT.MatterCells.eventually_total_le` |

So `LGT.EventHistory.ChainBound` holds with `g = log(1/(Δu))/(κτ)`. By A4 `u` is a power of `1/q`, and `τ` is a multiple of `K log q/min(a, b, J)`. So `g` is a constant times `min(a, b, J)/K`, independent of `L`, `q` and `h`.

A cube is not enough in A4, since the time has to be long for a fixed `L`. A version for the trace of closed histories of the length `L` fails: without a Gauss law the Higgs regime has nearly `q^{L²}` states with almost the same energy, one for each gauge copy, and the trace counts them.

### The constants of part A

**The counting lemma (in Lean).** Let runs be the time intervals in which a line keeps its value, and let the constraints that are satisfied at some time be conditions on the values of the runs. Each constraint determines the value of any one of its runs from the others. *If `ξ_x ≤ 1` are numbers for the runs with `1/q ≤ Π_{x in c} ξ_x` for each constraint `c` of a family, then the part of the values that satisfy the family is at most `Π_x ξ_x`, over all runs that occur in it* (`LGT.ConstraintCount.card_sat_le`). So a cluster of constraints is never worse than one constraint. *Proof.* Add the constraints one after the other; one with a new run costs a factor `1/q`, and its new runs are paid for by this. ∎ The order is not the order in time: one value may satisfy three constraints at once, and the count in section 5, with up to 9 new runs for one special value, allows this. This is why it has the exponent `1/72`.

**What one constraint spoils.** An end of a run of a link is in 2 cells, and one of a vertex in 4. A true `T_e` has a link and two vertices with 6 ends, in at most `2·2 + 4·4 = 20` cells; a flat plaquette has 4 links with 8 ends, in at most 16 cells.

**The estimate that follows** is by hand and not proved. Let `μ` be the least of `a`, `b`, `J`, `2a - b`, `τ` the length of a slab, `r = Kμτ` a bound for the rate of the ends of runs for a line and a slab, and

* `z` the cost of a bad cell that is needed: `3 · 342 · z ≤ 1/2`. The 3 is for the copies. A cell that is bad only by a neighbour of the other kind has an end of a run at a distance of at most one, so one counts chains of the other bad cells with steps of at most 3, which are `7³ - 1 = 342`;
* `y` the factor for a cell with an end of a run, and `η` that for a cell with a line without renewal or with wrong types for half a slab, `η ≈ 16 e^{-μτ/8}`. Then `z ≤ e^s (y + η)`, where `s` is the next sum;
* `ξ_l`, `ξ_v` the factors that pay for the place of an end of a run, and for the choice of the constraints that begin there, at most `2³` and `2⁴` subsets: `s = 2 · 8 r ξ_l + 16 r ξ_v`, for two links and one vertex for each cell in a slab.

By the lemma it is enough that `1/q ≤ y^{20} ξ_l² ξ_v⁴` and `1/q ≤ y^{16} ξ_l⁸`. With `s = 1` and `ξ_l = 1/(48r)`, `ξ_v = 1/(24r)`:

> `q ≥ max( y^{-20} (48r)² (24r)⁴, y^{-16} (48r)⁸ )`.

With `μτ = 100`, `y = 1.6 · 10⁻⁴`: **`q ≈ 10^{97} K⁶`**, from the first term; the second one is `10^{90} K⁸`, which is larger only for `K > 10^{3.5}`. The present proof of the corner needs more than `10^{22000}`.

* The length of the slab need not grow with `q`; the choice `τ ~ log q/μ` of section 5 was made to have powers of `1/q` everywhere.
* **The step that costs it**: 76 of the 97 digits are `y^{-20}`, one power of `q` for 20 cells, each of which has to cost `10^{-3.8}`. The other 21 are for the places of the ends.
* What would change the numbers: fewer spoiled cells for one `T_e`, as its two vertices have 16 of the 20; a better count than 342 for the chains; fewer copies. The corner uses the same bad cells and needs a cost of the same size.
* **The proof in Lean** uses the older count with its weaker exponents: `u = 18 q^{-1/1024}`, and it needs `39690 ≤ q^{1/2048}`, that is `q` above `10^{9400}`, and `408 K² log q ≤ q^{1/128}`.
* A first version of this estimate, without the places of the ends, gave `10^{95} K`.

### Part B: one level for `h ≠ h_c`

Write `h* = (2a + J - b)/2` for the field where the two simple states have the same energy; `|h_c - h*| ≤ (2a + J)/√q` (section 6). There are two regions.

**B-I. Outside of a small window: proved in Lean**, `LGT.GroupElement.exists_gap` (`Examples/TwoFieldGap.lean`). *For the groups and couplings of part A with `q ≥ q₀(K)`, every even `L ≥ 2` and every `h ≥ 0` with `|h - h*| ≥ s q^{-1/200}` there is one ground state with a gap of at least `g(h) = min(s/K, |h - h*|)/2¹⁷`.* There is no `L₀`.

Take **two** copies and count as good only the cells of the kind `κ` that has the lower energy: Higgs for `h > h*`, confinement for `h < h*`. Two good copies always agree, so they may be exchanged. The other kind is now a bad cell like any other: it costs energy. Nothing is needed on free energies, their convergence, or `h_c`.

| | statement | conditions | in Lean |
|---|---|---|---|
| E1 | The energy inequality of one plaquette with `κ` as the only good type. For Higgs: `β B w⁴ ≤ Λ`, `A² B w⁴ ≤ Λ`. For confinement: `β w⁴ ≤ A²`, `β η² w⁴ ≤ Λ`. `w` is the gain for one step, `w^r = q`. | for short steps, if `τ \|h - h*\| ≥ 4 log q`, and for confinement also `τ (2a - b) > 8 log q` | `LGT.MatterCells.share_higgs_le`, `LGT.MatterCells.share_confinement_le`, `LGT.MatterCells.hasEnergy_higgs`, `LGT.MatterCells.eventually_hasEnergy_confinement` |
| E2 | `P(all boxes in S are not of the kind κ) ≤ u^{#S}`, `u = 18 q^{-1/1024}`, by the chessboard estimate as in A4. | `51 M ≤ q^{1/128}`, `M` a bound for `τa/2` and `τJ/2` | `LGT.MatterCells.sum_off_le` |
| E3 | The exchange of part A with a set of allowed kinds that is smaller than the number of copies. | every connected lattice | `LGT.EventHistory.abs_sum_surface_le`, `LGT.EventHistory.card_levels_le_of_chainBound` |
| E4 | The chains, the closing and the total weight as in C1 to D2, for two copies. | every even `L` | `LGT.MatterCells.chainBound_torus` |
| E5 | `τ` is a multiple of `log q · max(K/s, 1/\|h - h*\|)`. So `g(h)` is a multiple of `min(s/K, \|h - h*\|)`, and E2 allows `\|h - h*\| ≥ s q^{-1/200}`. | `q ≥ q₀(K)` | `LGT.GroupElement.exists_order_gap` |

**B-II. Every `h ≠ h_c`: proved in Lean**, `LGT.GroupElement.exists_gap_of_ne` (`Examples/TwoFieldOneLevel.lean`). *For the groups and couplings of part A with `q ≥ q₀(K)` there is `h_c > 0` with `|h_c - h*| ≤ (2a + J)/√q` such that for every `h ≥ 0`, `h ≠ h_c`, there is `L₀(h)` with: for even `L ≥ L₀(h)` there is one ground state with a gap of at least `s/(2²² K)`. For every `g > 0` there are fields arbitrarily near `h_c` and arbitrarily large tori without a gap `g`.* `q₀` is not that of part A. `L₀(h)` is not explicit, since the convergence of the energy per vertex has no rate. It depends also on the group and the couplings. In the last statement the tori may have an odd size.

Two copies, and both kinds are allowed; a cell is good if it is good in both copies, in the sense of part A. There are `T` slabs, and `k₀ = T/4`.

1. **Layers.** Let `B_k` be the cells that are reached from the first slab by a path of neighbours with at most `k` good cells after its first cell. Let `T_k` be the cells joined with the last slab outside of `B_k`, and `S_k` the cells of `T_k` with a neighbour in `B_k`. This is the surface of part A for the predicate "not in `B_k`". So `S_k` is connected, if the last slab does not meet `B_k`. Its cells are good: a cell that is not good and has a neighbour in `B_k` is in `B_k`. `S_k ⊂ B_{k+1}`, so the `S_k` are **disjoint**. Every vertical line meets each `S_k`, so `S_k` has at least as many cells as one slab.
2. **Exchange** along the first `S_k`, `k < k₀`, on which the copies have the same kind. The good cells do not change, as in part A, and so the layers do not. For `j < k` the layer `S_j ⊂ B_k` is below, so its two kinds are interchanged and still differ. So the map is an involution. It remains to bound the histories for which the last two slabs meet `B_{k₀}`, or the two kinds differ on all `S_k`, `k < k₀`.
3. **A path with few good cells.** In the first case there is a simple path of at least `T` cells from the first slab, with at most `T/4` good cells. Cut it after `T` cells. At least `3T/4` of them have a value-bad box near them, and a box is near to a bounded number of cells. The sum over the paths with these boxes gives at most `C_L (C u^c)^T`, with a rate `~ log(1/u)/τ`.
4. **Two kinds on all layers.** Then at least `k₀` times the number of cells of a slab are clean in one copy and fixed in the other one. The layers are disjoint, so this is a **fixed fraction of the space-time volume**. Up to a part `(C u^c)^{T L²}` of the weight these boxes are not value-bad, so in one copy a fixed fraction of the boxes is in the confinement regime, and in one copy a fixed fraction is in the Higgs regime.
5. **Another field.** Let `h > h_c` and `h_c < h' < h`. The weight of a closed history at `h` is that at `h'` times `exp((h - h') · A)`, `A` the time integral of the number of the links with the value one. With a fraction `c₁` of confined boxes `A ≤ (1 - c₁) 2L² t`. So these histories have at most the weight `C_L e^{t l(h)} exp(t (E₀(h) - E₀(h') - 2 c₁ (h - h') L²))`, `l(h)` the largest eigenvalue. As the slopes of the energy per vertex after `h_c` are at most `2ε`, this is `C_L e^{t l(h)} e^{-c t (h - h') L²}` for `ε < c₁` and `L ≥ L₀(h)`. For `h < h_c` take `h < h' < h_c` and the Higgs boxes, where `A ≥ c₁ 2L² t`, and the slopes before `h_c`, at least `2(1 - ε)`.

The rate in step 3 does not depend on `h` and `L`, and those in steps 4 and 5 grow like `L²`.

| step | in Lean | file |
|---|---|---|
| 1 | `LGT.Surface.Within`, `LGT.Surface.IsLayer.isGood`, `LGT.Surface.IsLayer.eq`, `LGT.Surface.exists_isLayer` | `Net/SurfaceLayers.lean` |
| 2 | `LGT.EventHistory.isRule_surfaceRule`, `LGT.EventHistory.IsStuck.kind_ne`, `LGT.EventHistory.card_levels_le_of_stuckBound` | `Net/SurfaceRule.lean`, `Net/HistoryLevels.lean` |
| 3 | `LGT.ChainCount.exists_path_of_within`, `LGT.ChainCount.sum_paths_le`, `LGT.MatterCells.sum_within_le`: with at most `k` good cells on the way, the weight is at most `3L² · 109 · 8829^{M₀} v^{M₀ - k} Z²`, `v⁸¹ ≥ 18 q^{-1/1024}` | `Net/LayerPaths.lean`, `Examples/TwoFieldLayerPaths.lean` |
| 4 | `LGT.MatterCells.card_layers_le`: for each regime, `L² k₀` is at most the number of the boxes that are off, plus that of the cells in this regime in both copies | `Examples/TwoFieldStuck.lean` |
| 5 | `LGT.MatterCells.circleWeight_tilt`, `LGT.MatterCells.sum_phase_le`: `N` cells in the other regime cost `e^{-τ λ N}`, `λ = \|h - h'\|`, apart from the change of the energies | `Examples/TwoFieldTilt.lean` |
| all | `LGT.MatterCells.stuckBound_torus`, `LGT.GroupElement.hasGap_of_slope` | `Examples/TwoFieldStuck.lean`, `Examples/TwoFieldOneLevel.lean` |

In Lean there are `M₀ + 2` slabs with `M₀ = 16 j` and `k₀ = 4 j` layers. Of the `4 j L²` pairs of a plaquette and a layer at least `2 j L²` belong to boxes that are off, or at least `j L²` to cells of one copy in the other regime. This is enough if the difference of the lowest energies for `h` and `h'` agrees with the slope `0` or `2` of the ground state up to `λ L²/32`. The corner of section 6 gives this with `ε = 1/128`.

An older argument used the seas of the two copies in windows of time. It had a gap: one surface with different kinds is not improbable enough, since there are too many of them near `h_c`. The disjoint layers avoid this, since no surface has to be counted.

### Part C: near `h_c` the gap is exponentially small

**Proved in Lean**, `LGT.GroupElement.exists_exponential_gap` (`Examples/TwoFieldExponential.lean`). *For the groups and couplings of part B, with a `q₀` that may be larger, and for every `δ > 0` there is `L₀` such that for every even `L ≥ L₀` there is a field `h ≥ 0` with `|h - h_c| < δ` and a plane of states with energies at most `E₀ + 6 (2a + b + J + 2h) L⁴ e^{-L/16}`. A space of states with energies below `E₀ + s/(2¹⁸ K)` has dimension at most two. At every `h ≠ h_c` there is the gap of part B, with the same `h_c`.* `L₀` is not explicit. Not proved: that the field can be `h_c` itself, and a lower bound for the distance of the two levels.

Let `V = L²`, so that there are `2V` links, and let `n(g)` be the number of the links with `g_e = 1`. Let `f > 0` be the ground state, normalized, and `w(h)` the weight in `f²` of the configurations with `V/2 ≤ n ≤ 3V/2`.

1. **The intermediate densities are improbable**: `w(h) ≤ 3 V e^{-L/16}` for `q ≥ q₀(K)`, every `h ≥ 0` and every even `L`. Take a half slab of the closed histories. Each box is off, confined or Higgs, and two boxes that share a corner and are not off are of the same kind. Let `K` be the set of the boxes that are off, with the connected components `γ`.
   * *If `2 #γ < L` for all `γ`, then the boxes outside of `K` are of one kind, up to at most `Σ #γ²` boxes.* The change of the kind between neighbours is a field with values in `ℤ/2`. Each component has its own part of it, the changes at its boxes, without flux, since in a `2 × 2` square there are boxes of at most one component. The component misses two adjacent columns and a row, so its part is the gradient of a potential, which vanishes outside of (the columns of `γ`) × (the rows of `γ`).
   * If `V/2 ≤ n ≤ 3V/2`, then at most `3V/4` boxes are confined and at most `3V/4` are Higgs. So `Σ #γ² ≥ V/8`, or some component has `2 #γ ≥ L`.
   * Given boxes `A` are all off with at most the probability `u^{#A}`, `u = 18 q^{-1/1024}`. There are at most `V 81^k` connected sets of `k` boxes. So a component with `2 #γ ≥ L` has at most the probability `2 V (81 u)^{L/2}`. For the other case use the mean of `Π_γ e^{2 #γ²/L}`. Since `2 #γ²/L ≤ #γ`, it is at most `exp(C u L)`, and the probability at most `e^{-L/4 + C u L}`. There is no factor `log L` in the exponent.
   * The time of the closed histories goes to infinity. This gives `w(h)`, since the largest eigenvalue is simple.
2. **Two parts of the configurations.** Let `A` be the configurations with `n ≤ V`, `B` the others, and `E_A(h)`, `E_B(h)` the lowest energies of the states supported in `A` and in `B`. Cutting `f` costs little: `E_A ≤ E₀ + R w/(2 μ_A)`, `μ_A` the weight of `A` in `f²`, `R` a bound for the sums of the rows of the matrix of `-H` without the constant. A term of `H` changes `n` by at most four, so only configurations with `V - 4 ≤ n ≤ V + 4` are cut. The same holds for `B`. One of the weights is at least `1/2`.
3. **If `E_A, E_B ≤ E₀ + ε`, then there are two levels below `E₀ + 2ε`.** The two lowest states are orthogonal. Let `m` be the matrix element of `H` between them. The lowest energy in their span is at least `E₀`, so `|m| ≤ ε`, and the highest one is at most `E₀ + 2ε`.
4. **The crossing.** At `h_c + δ/2` the density of the links with `g_e ≠ 1` is small in the ground state (section 6), so `μ_B ≥ 1/2` and `E_B ≤ E₀ + R w`. If also `E_A ≤ E_B`, then step 3 contradicts the gap of part B for `L ≥ L₀`. So `E_B < E_A`. At `h_c - δ/2` it is the other way round. `E_A` and `E_B` are continuous in `h`, so they are equal at some `h_L` between. There one of the weights is at least `1/2`, both energies are at most `E₀ + R w`, and step 3 gives the claim. No continuity of the ground state is needed.

| step | in Lean | file |
|---|---|---|
| 1, one kind up to `Σ #γ²` boxes | `LGT.PlanarClusters.part_flux`, `LGT.PlanarClusters.exists_potential_part`, `LGT.PlanarClusters.exists_sea` | `Net/PlanarClusters.lean` |
| 1, the components | `LGT.RandomClusters.sum_large_cluster_le`, `LGT.RandomClusters.sum_sq_clusters_le` | `Net/ClusterMoments.lean` |
| 1, closed histories and ground state | `LGT.MatterCells.sum_window_le`, `LGT.CircleLaw.weight_le_of_circle`, `LGT.MatterCells.window_le` | `Examples/TwoFieldDensity.lean`, `Examples/CircleState.lean` |
| 2 | `LGT.CutLevels.form_cut_ge`, `LGT.CutLevels.le_cutTop`, `LGT.GroupElement.oneCard_le_of_ne_zero` | `Net/CutLevels.lean`, `Examples/TwoFieldClosing.lean` |
| 3 | `LGT.CutLevels.exists_two_levels`, `LGT.GroupElement.exists_plane` | the same |
| 4 | `LGT.CutLevels.exists_crossing`, `LGT.GroupElement.hasGap_contra`, `LGT.GroupElement.exists_crossing_field` | `Net/CutLevels.lean`, `Examples/TwoFieldExponential.lean` |

**The transition on a finite torus: proved in Lean**, `LGT.GroupElement.exists_rounded_transition` (`Examples/TwoFieldRounding.lean`). *For every `δ > 0` there is `L₀` such that for every even `L ≥ L₀` there is a field `h_L ≥ 0` with `|h_L - h_c| < δ` and:*

* *for every `h ≥ 0` with `|h - h_L| ≥ s/(2¹⁶ K L²)` there is one ground state with the gap `s/(2²² K)`;*
* *at `h_L` a plane of states has energies at most `E₀ + 6 (2a + b + J + 2h_L) L⁴ e^{-L/16}`, and at most two levels are below `E₀ + s/(2¹⁸ K)`.*

`L₀` does not depend on `h`. Proof: let `E_A = E_B` at `h_L`, and let `h'` be the field in the middle between `h_L` and `h > h_L`. By the estimate of step 1 for the densities between `1/128` and `127/128`, a part with half of the weight in the ground state at `h'` is a trial state at the other fields, whose energy has a slope near that of its regime, `2V` for `A` and `0` for `B`. The slope of `E_A` is always at least `V`, and that of `E_B` at most `V`. So if `A` had half of the weight at `h'`, then `E_A < E_B` at `h_L`. Hence it is `B`, and `E₀` changes between `h'` and `h` at most by `V (h - h')/32` and the cost of a cut. This is the condition of part B-II for these two fields, if `(h - h') V ≥ 32 g`. For `h < h_L` it is the same with the parts interchanged. Not proved: that the gap is small for all `h` with `|h - h_L|` much less than `1/L²`, which one expects, and a rate for `h_L → h_c`.

**The passage through `h_c` in time: not proved.** One would like to say that an evolution with a field `h(t)` from `h₁ < h_c` to `h₂ > h_c` in a time less than `e^{cL}` leaves the ground state. For *fixed* `h₁`, `h₂` this is not expected to be true. After `h_c` the confined state decays through droplets of the Higgs regime. A droplet of the radius `R` costs an energy of the order `R` at its boundary and gains one of the order `(h - h_c) R²` inside. So the radius of a critical droplet is of the order `1/(h - h_c)`, and the time of the decay does not grow exponentially with `L`. One can expect such a statement only for `|h_i - h_c|` at most a small constant times `1/L`, where a critical droplet does not fit into the torus.

**Persistence at `h_L`: proved in Lean for every `d ≥ 2`**, `LGT.Hypercubic.IsTransition.persistence` (`Examples/CubePersistence.lean`); the statement is given above, under "Every dimension". On any finite lattice the same holds at every field at which the two parts have the same lowest energy, `LGT.TwoFieldCut.IsCrossing.persistence`. The general part is in `Net/LevelPersistence.lean`: two levels are close together, a third one is not, so `f` is near their span, and a solution moves away from a nearly stationary state at most with the speed of the error.

*The weakest point for a true passage.* One needs the weight of the intermediate densities in the evolved state. Part C gives it for the ground state only. For the lowest state of the part `A` at a field after `h_L` there is no estimate, and for states with an energy `E₀ + κ` the closed histories give nothing, as they are closed in the links and the matter variables (see part D).

### Part D: at `h_c` itself (a paper argument, not in Lean)

*Claim.* For the groups and couplings of part C there are `c > 0` and `L₀` such that at `h_c` itself, on every torus of even size `L ≥ L₀`, exactly two levels are within `e^{-cL}` of the lowest energy, and the others are at least a constant above it, which does not depend on `L`. *Status: a sketch on paper, whose logic was checked by a second reader, given the estimate of the boxes that are off for these tori and this trace. Nothing of it is in Lean.*

`LGT.AbelianPotts.exists_critical_spectrum` is such a statement for the pure theory of an abelian group. Its proof uses monotone random cluster measures, which are not available here. Comparing a torus with one of twice the size replaces them, and no absolute normalization of the weights is needed.

Let `Λ` be a space-time torus with sides of the order `L`, also in time, and `Z(Λ) = Tr e^{-TH}` on the states of the links. Let `Z_A`, `Z_B` be the weights of the histories in which more than `3/4` of the boxes are confined, or Higgs.

1. *One of the two kinds fills the torus.* `Z - Z_A - Z_B ≤ e^{-cL} Z`. This is the argument of part C in three dimensions; for the contours see `LGT.ContourField.IsTwoPhase.not_sea_le_sq`.
2. *Doubling.* Let `2Λ` be the torus with one side doubled. Then `|Z_A(2Λ) - Z_A(Λ)²| ≤ e^{-cL} Z(Λ)²`, and the same for `B`. A history on `2Λ` is a pair of histories on half of it. Cut both along the same connected surface of good cells of one kind, transverse to the doubled side, and join them the other way: this gives two histories on `Λ`. The good cells do not change, so the map and its inverse use the same surface, and the weights agree. If there is no such surface, then bad cells, or cells of the other kind surrounded by them, form a chain of a length of the order `L`. For the time direction this is the exchange of part A.
   * The surface is a function of the cells that are good in both histories, at positions modulo `L`. This set does not change, so the map is a bijection. The estimate of the chains needs the joint bound for the boxes that are off in both halves: on `2Λ` it is the bound for one history, and for pairs the product.
   * Two histories in `A` give one in `A`. Conversely, a history in `A` on `2Λ` can give a half with less than `3/4` confined boxes. This half has a transverse surface of confined cells, so it is not in `B`. It has a long chain of boxes that are off, or belongs to the remainder of step 1.
   * The exceptional histories on `2Λ` are bounded by `e^{-cL} Z(2Λ)`. The other ones are mapped injectively into pairs, so `(1 - e^{-cL}) Z(2Λ) ≤ Z(Λ)²`, and the error is at most `2 e^{-cL} Z(Λ)²`.
3. *The ratio at `h_c`.* Let `r(Λ) = log (Z_A/Z_B)` at `h_c`, and `8Λ` the torus with all three sides doubled.
   * *If `|r(Λ)| ≤ 10`*, then `r(8Λ) = 8 r(Λ) + O(e^{-cL/2})` for `L ≥ L₀`. So if `|r(Λ)|` is larger than `C e^{-cL/2}`, it grows by nearly the factor eight in each step, until it is larger than ten.
   * *If `r(Λ) > 10`*, of any size, let `ρ = Z_B/Z_A` and `δ = e^{-cL}`. Step 2 and `Z ≤ (1 + ρ + 2δ) Z_A` give `ρ(2Λ) ≤ (ρ² + Cδ)/(1 - Cδ)`. So `ρ` stays small on all larger tori of the sequence. On the fixed torus where this begins, `r > 10` holds also at some field `h_c + η`, `η > 0`, by continuity. The constants do not depend on `h`, so confinement fills the large tori at `h_c + η`, against the slopes of the energy after `h_c`.
   * For `r(Λ) < -10` take `h_c - η`. So `|r(Λ)| ≤ C e^{-cL/2}`.
4. *The spectrum.* Let `y = Z_A(Λ)` at `h_c` for the length `T = L` in time. By the steps 1 to 3, and the same gluing of three pieces, `Tr e^{-kTH} = 2 y^k (1 + O(e^{-cL/2}))` for `k = 1, 2, 3`. So the numbers `x_i = e^{-T E_i}/y` have the sums of their first three powers equal to 2 up to small errors. This forces exactly two of them to be near one and the others near zero, since `Σ x_i (1 - x_i)²` is small. So two levels are within `e^{-c'L}`. The constant above them is part A. It follows also from here, since the third number `x_i` is exponentially small in `L` and `T` is of the order `L`.

*The same argument away from `h_c`* gives a rate for the energy per vertex on tori of even size, and so the order of `L₀(h)` in part B: `L₀(h)² |h - h_c|` bounded, up to logarithms. This has not been written out.

*What is missing in Lean.*

* The estimate of the boxes that are off for tori with different sides, and for the trace on the states of the links. The closed histories of `Examples/MatterBadCells.lean` are closed in the links and the matter variables. In the Higgs regime they count every configuration `q^{L²}` times, by gauge transformations that do not depend on the time. For part C this does not matter, since there the time goes to infinity first. Here the histories have to be closed up to a gauge transformation `k`, with a mean over it, and the reflection positivity has to be proved with these variables. Each `k_v` is one more variable at the vertex `v` that does not depend on the time. For reflections in planes through vertices one fixes also the `k_v` in the planes. For reflections in time, the mean over `k` is a projection that commutes with the evolution, so it can be put at both times of the reflection.
* The cutting and joining of step 2 along a surface transverse to a direction of space. In Lean there is the exchange below a surface that separates two times.
* The comparison of the tori in step 3, and the count of step 4, which is short.

### Part E: the lifetime of the false vacuum

**Proved in Lean for every power of `1/η` and every `d ≥ 2`**, `LGT.Hypercubic.exists_false_vacuum` (`Examples/CubeLifetime.lean`). *Let `h_c` be a transition (`LGT.Hypercubic.IsTransition`) with the gap `g > 0` and the error `ε`. For every `n` there is a number `C` such that for every `0 < η ≤ min(1, 2h_c)` and every large torus of even side there is a unit vector `Φ` with the property: in the evolution at the field `h_c + η/2`, started in `Φ`, the density of the links with `g_e ≠ 1` is at least `1 - ε - Cη` for all times `t ≤ η^{-n}`. In the ground state at this field it is at most `ε`. The same holds with the two sides exchanged.* `C` depends on `n`, `d`, the couplings, `h_c` and `g`, but not on `η` and not on the torus. The side from which on this holds depends on `η`; it is that of the gap at `h_c ∓ η/2` and is not explicit. For one torus and all local observables the statement is `LGT.Hypercubic.exists_long_lived`.

*The proof does not use droplets.* By part B-II there is one ground state `Ω` at `h₁ = h_c - η/2` with a gap `g` that does not depend on `η`, and `H(h_c + η/2) = H(h₁) + η N`, where `N` is the sum of the local terms `1 - [g_e = 1]`. So the false vacuum is the ground state of a gapped Hamiltonian that is changed by a small sum of local terms. The general theorem is `ManyBody.DressedState.exists_long_lived_state` (`Net/DressedState`):

1. A filter in the energy, for a sum `V` of quasi-local terms, gives a quasi-local sum `G` such that `V + i[H₀, G]` has `Ω` as an eigenvector.
2. The unitary operator generated by `η^j G` removes the part of `η^j V` that moves `Ω`, up to terms of the order `η^{j+1}`. After `j` steps `U (H₀ + ηN) U* = H₀ + ηB + η^{j+1} R` with `BΩ` proportional to `Ω`. The operators `B` and `R` are sums of terms on balls, which decay faster than every power of the radius, with bounds independent of the volume.
3. In the state `Φ = U*Ω` the mean of a local observable changes at most with the speed `η^{j+1}` times the norm of a commutator of `U*RU` with the evolved observable. This grows at most like `(1+t)^{d+2}`. So the time `η^{-n}` needs about `n(d+3)` steps; one step does not give the time `1/η`.

*What is not proved.* The constants after `j` steps are not estimated as functions of `j`, so there is no exponential. Nothing is said on the evolution of `Ω` itself, which differs from `Φ` by a unitary operator that changes each local observable by at most a constant times `η`. There is no upper bound of the lifetime.

*Known results.* Yin and Lucas (arXiv:2209.11242) prove the lower bound `exp((Δ/ε)^a)`, `a < 1/(2d-1)`, for the time in which a perturbation of the local size `ε` of a Hamiltonian with a gap `Δ` stays ineffective in this sense, and they name the false vacuum as an application. Teufel (arXiv:1708.03581) has all powers for lattice fermions. So with the gap of part B-II the exponential for the false vacuum follows from the first of these papers, if its assumptions hold here (they are formulated on a simplicial lattice); this was not checked, and it is not formalized.

*The power of the droplets* is not expected from this way. Their critical radius is of the order `1/η`, and the action in space and time of the order `1/η²` for `d = 2`. Yin, Surace and Lucas (arXiv:2408.05261) prove a lower bound of the lifetime of the order `exp(ε^{-d})`, `ε` the relative energy density of the false vacuum, for certain models in `d` dimensions. By the parts of the paper that were read, this uses terms that commute without the perturbation; here they do not.

### Part F: one limit for `h ≠ h_c` (a paper argument, not in Lean)

**Claim.** Let `h ≥ 0`, `h ≠ h_c`, and let the order of `G` be large, depending on `d` and `K`. Then the means of every local operator in the ground states of the tori of even size converge for `L → ∞`, without the choice of a subsequence. In Lean there is a convergent subsequence, and every limit of even tori is a pure state with a gap.

*The path.* The pair `(a, h)` is moved with `b` and `J` fixed, such that all even tori with `L ≥ L₀` have a gap of at least one number `g₀ > 0` on the whole path, and such that the path ends in the region of strong fields. There `|h - a|` is larger than a constant times `max(b, J)`, and the means converge for all tori: `LGT.GroupElement.strong_region_dimensions`.

* *For `h > h_c`*: raise `h` at fixed `a`. Near the beginning the gap is that of the clause `rounding` of `LGT.Hypercubic.IsTransition`, which has one `L₀` for all fields at a distance of at least `δ` from `h_c`. Farther away it is `LGT.Hypercubic.exists_gap_far`.
* *For `h < h_c`*: first move `h` at fixed `a` to `h₁ = s/(2d)`, with the gap of `rounding` as before. This is below the transition, because its place is `a + (J - Db)/d`, up to a small error, and `da - Db > 0`, `J ≥ s`. Then raise `a` at fixed `h₁`. The place of the transition moves up with `a` and stays at a distance of at least `s/(2d)` from `h₁`, so `LGT.Hypercubic.exists_gap` applies to all these `a`, with a ratio `K' = C(K, d)` in place of `K`. The path ends at `a - h₁ = C_d max(b, J)`, so `K'` is finite, and it determines how large the order of `G` must be.

*The transport.* Let `H(u)`, `0 ≤ u ≤ 1`, be the Hamiltonians of a torus on a piece of the path, with the ground state `ω_{L,u}`. With the generator `D_L(u) = ∫ W(t) e^{itH(u)} H'(u) e^{-itH(u)} dt`, where `W` is odd and integrable, decays faster than every power and has the Fourier transform `1/E` up to a factor `i` for `|E| ≥ g₀`, the flow `α_{L,u}` of `D_L` satisfies `ω_{L,u} = ω_{L,0} ∘ α_{L,u}` exactly. This is the spectral flow of arXiv:1102.0842. `H'(u)` is a sum of terms on single links, so `D_L(u)` is a sum of terms which are local up to fast decaying tails, uniformly in `L` and `u`. Hence `α_{L,u}` has a propagation bound that does not depend on `L`, and `α_{L,u}(X) → α_u(X)` in the norm for every local `X`. So the convergence of `ω_{L,0}` gives that of `ω_{L,u}`, and the limit is `ω_0 ∘ α_u`.

*Which filter.* With a Gaussian filter in place of `W`, as in `Reduction/QuasiAdiabatic`, the transport has an error that grows with the volume unless the width of the filter grows like `√(log L)`. Then the generators of two tori differ, and the comparison needs a rate at the starting point that beats a power of `log L` in the exponent. There is such a rate, `LGT.GroupElement.IsStrongUpTo.norm_mean_sub_mean_le`. But with the exact filter no rate is needed, only convergence, and the generator is the same for all `L`. So the exact filter is the better one. What it needs in Lean and what the library does not have in this form is the propagation bound for a generator whose terms have tails that decay more slowly than exponentially, and the convergence of its flow in the infinite volume.

*Consequences, on paper.* For `h < h_c` all these limit states are related by quasi-local automorphisms, and the same for `h > h_c`. The argument does not show that the limit is the only ground state of `ℤ^d`, or the only translation invariant one: the transport starts from the limit of the tori. The gap is the same number for all `h ≠ h_c`. So the derivative in `h` of the mean of a local operator in the limit states is bounded up to `h_c`, and these states converge for `h → h_c` from each side. Therefore the two states at `h_c` do not depend on the sequence `h_n`, if `L_n` grows fast enough with `n`.

### Part G: a fixed compact group, and a bound for the gap from above

For a compact group the condition `g = 1` is replaced by `g ∈ B`, and a finite group by labels for which a condition allows the part `κ/q` of the values (`Gauge/SquareMatter.lean`). The question is which constants of the gap above depend on the order `q`.

**What carries over.** In `LGT.Hypercubic.exists_offBound` the length `T/μ` of a half slab depends on `d` only. The order enters through `K⁸ ≤ c₀ q`, which becomes `K⁸ ≤ c₀ q/κ`, and through `d T K ≤ q`. The factors `q^{d+1}` are taken to a power `1/m`, and `m → ∞` at fixed `q`. So *cubes that are off are improbable, uniformly in `q`*. The same holds for the window of improbable densities, hence on paper for the distance `e^{-cL^d}` between the lowest energies with few and with many aligned links. Energies in the limit of fine labels are no problem: the conditional expectation is linear, so it maps a space of low states to one of the same dimension with nearly the same energies.

**What does not carry over: the gap in the Higgs regime.** In the proof, two copies of the history can be exchanged at a surface of good cells. In a good Higgs cell both copies have the value one on every link. For `κ > 1` they can have two different values in `B`, and the exchange is not possible. This is not a defect of the proof:

*Bound from above.* Let `Ω` be a normalized ground state, and let no value of `g_e` have positive probability in it, as for an infinite compact group. Then the gap is at most `a ⟨P_e⟩ + J (⟨R_v⟩ + ⟨R_{v'}⟩)`, `v` and `v'` the ends of `e`.

*Proof.* There is a function `φ = ±1` of `g_e` with `∫ φ |Ω|² = 0`, so `φΩ` is orthogonal to `Ω`. Multiplication by `φ` commutes with all terms but `P_e`, `R_v` and `R_{v'}`. So `⟨φΩ, HφΩ⟩ - E₀ = a (⟨Ω, P_e Ω⟩ - ⟨φΩ, P_e φΩ⟩)` and the same for the two vertices, and the subtracted terms are not negative.

In the Higgs regime the right side is small. A function with values of `g_e` in `B` only is nearly orthogonal to those that `P_e` or `R_v` preserve: the norm of the product of the projections is `√μ(B)`. For a link that is aligned with at least the probability `1 - ε` this gives

`gap ≤ (a + 2J) (√μ(B) + √ε)²`,

and `ε → 0` for `μ(B) → 0`. So *for `h > h_c` there is no lower bound of the gap that holds for all small `μ(B)`*, in contrast to finite groups with the condition `g = 1`, where the value one has a probability near one. The small energies belong to changes of the wave function of a link within `B`. A smoother kernel in place of `P_e` does not help if its density is at most `M`: then `M μ(B)` takes the place of `μ(B)`.

*In Lean*: `Models/PureGauge/CompactGapBound.lean`, `Net/SignChange.lean`. For an infinite compact group the infimum `E₀` of the energy need not be an eigenvalue, so the statements are on vectors. `LGT.CompactGroup.exists_orthogonal_le`: for every `f` and every link there is `f'` orthogonal to `f`, of the same norm, with at most the energy of `f` plus `a ‖P_e f‖² + J (‖R_v f‖² + ‖R_{v'} f‖²)`. `LGT.CompactGroup.exists_low_plane`: if there are unit vectors with energies as near to `E₀` as one wants in which the mean of `1 - P'_e` over the links is at most `ε`, then for every `δ > 0` there is a space of dimension two with all energies at most `E₀ + (a + 2J) (√μ(B) + √ε)² + δ`. That `ε` is small for `h > h_c` on large tori is a hypothesis there.

*Numbers.* For a ring of three links with values in `ℤ_q`, `a = b = J = 1`, `h = 6`, the gap is `5.85` for `κ = 1` and `q = 15`, and `0.460`, `0.461`, `0.459` for `κ/q = 1/5` and `q = 15, 25, 45`. For `h = 0.3` it is `2.25` in the last three cases (`scripts/numerics/two_field_ball_gap.py`).

**What may be true.**

1. *Confinement*, `h` below the corner by a fixed part of `s`: **part I gives a proof on paper, by another way.** In the proof with copies only confined cells are allowed, no value is fixed in them, and the exchange works. So the gap `c s/K` should hold uniformly in `q`, and then for the compact group. For `h < h_c` near `h_c` the proof exchanges also at Higgs cells. Whether a rule that uses confined cells only is enough is not checked.
2. *Higgs regime*: a gap of the order of `μ(B)` times the couplings is possible, and the numbers above are of this kind. The estimates here do not give it, since they see times of the order `1/s` only.
3. *A term for the links with one state.* Replace the multiplication with the indicator of `B` in the field term by the projection on one normalized function `1_B/√μ(B)` of each link. Then a change within `B` costs the energy `h`, and the bound above does not apply. The kernel is still positive. It is another model, and the cells would need a new definition.

### Part H: two ground states of `ℤ^d` at `h_c` for a fixed compact group

**Aim.** Let `G` be an infinite compact group and `B` a ball of small measure. At the corner `h_c` of the energy the dynamics of `ℤ^d` has two different translation invariant ground states: in the first one a link is outside of `B` with a probability of at least `1 - dε`, in the second one with at most `dε`. Nothing is claimed on gaps or purity; part G excludes a uniform gap in the second one.

*Proved*, for any dimension of the states at a site: `ManyBody.ConvergesTermwise.isApproximateGroundState` and `ManyBody.IsApproximateGroundState.exists_isGroundState` (`Net/NearlyLowestStates.lean`, `Net/ApproximateGroundStates.lean`). *Let finite systems converge term by term to an infinite one, and let `ψ_{n,k}` be unit vectors with `‖H_n ψ_{n,k} - e_n ψ_{n,k}‖ ≤ δ_n → 0`, `e_n` a lower bound of the energy. Then the means of their states over `k` have a limit along an ultrafilter, and every such limit is a ground state of the infinite system.* No finite system needs a ground state. Such vectors exist if `e_n` is the infimum of the energy, since `‖(H - e) ψ‖² ≤ ‖H - e‖ ⟨ψ, (H - e) ψ⟩`. The mean over `k` can be that over the translations of a torus.

*Also proved*: the energy of a compact group on an infinite lattice as a potential of finite range on the configurations `𝔼 → κ`, `κ` the index set of a Hilbert basis of `L²(G)`, `LGT.CompactGroup.weightedPotential`. In the region of a finite lattice, for example a torus, its operator is the energy of this lattice: `LGT.CompactGroup.totalOn_weightedPotential` (`Models/PureGauge/CompactPotential.lean`, `Reduction/PlacedL2.lean`, `Reduction/PlacedAmpliation.lean`).

*The criterion, proved*: `LGT.GroupLattice.exists_two_compact_states` (`Examples/GroupLattice/CompactStates.lean`). *Let `G` be a compact group with a countable base and `B` a measurable set. For `h < h₀`, and large tori, let there be unit vectors with energies arbitrarily close to the infimum and a density of links outside of `B` of at least `1 - ε`; for `h > h₀` let there be such vectors with a density of at most `ε`; and let `2dε < 1`. Then the dynamics of `ℤ^d` at `h₀` has two different translation invariant ground states, with the probabilities of the aim at every link.* The same for the pure theory at a coupling `c₀` of the plaquettes, `LGT.GroupLattice.exists_two_pure_states`: there the vectors are gauge invariant, the density is that of the plaquettes with a holonomy outside of `B`, and both states have no charge at any vertex. The factor `d` becomes the number of coordinate planes. The steps are: the tori converge term by term, also if the couplings converge (`Examples/GroupLattice/TorusLimit.lean`, `CompactLimit.lean`); a vector with an energy of at most `E + η` satisfies `‖(H - E) f‖² ≤ C η`, `C` the sum of the couplings of the torus (`Models/PureGauge/WeightedEnergy.lean`); the mean over the translations keeps this and makes the limit translation invariant (`LGT.GroupLattice.exists_weighted_limitState`).

*A general magnetic energy, proved*: `LGT.GroupLattice.exists_two_magnetic_states`. Let `w : G → [0, 1]` be measurable, and replace the condition on the holonomy by the energy `c Σ_p (1 - w(g_p))`. If the mean of `1 - w(g_p)` in gauge invariant vectors with nearly the lowest energy on large tori is at least `1 - ε` for `c < c₀` and at most `ε` for `c > c₀`, then the pure theory on `ℤ^d` has at `c₀` two different translation invariant ground states without charges. With a field for the links the same holds at a jump of the density of the links outside of `B`, `LGT.GroupLattice.exists_two_field_states`. The theorems above are the case of an indicator. `w` need not be invariant under conjugation for this. The jump is again an assumption.

*Missing*: the densities of the vectors with nearly the lowest energy on large tori for `h ≠ h_c`, which are the hypotheses of the criterion, and the assembly.

*Two limits of the statement.* The algebra of the quasi-local operators is not separable, so the limit is along an ultrafilter and not along a subsequence. The limit states are states of this algebra; it is not shown that they are given by density matrices on finite sets of links.

### Part I: the gap on the confinement side for a compact group (a paper proof; in Lean only step 3)

**Claim.** Let `a, b, J, h ≥ 0`, `d ≥ 2`, and let

`δ = a - (d - 1) b/2 - max(0, h - J/d) > 0`.

There is `μ₀ > 0`, which depends on `d`, `δ`, `a`, `b`, `J`, `h` only, such that for every compact group `G` with a countable base, every measurable `B ⊆ G` with `μ(B) ≤ μ₀` and every torus `(ℤ/L)^d`, `L ≥ 3`, the theory in two fields has one ground state, with a gap of at least `δ/2`.

The simple states of confinement and of the Higgs regime have equal energies at `h_c = a + J/d - (d - 1) b/2`, for `μ(B) → 0`. So the condition says: `h` is below this corner by `δ`, and `b` is below the coupling `2a/(d - 1)` of the pure theory by the corresponding amount. For `h = 0` it is the confinement side of the pure theory. A finite group of order `q` with `B = {1}` is a special case, with `μ(B) = 1/q`. There is no window that depends on the group, and the size of the torus need not be even.

*Step 1: a large part that keeps the set of excited links.* `P_e` projects on the functions that do not depend on the link `e`; the link is *excited* where `1 - P_e` is one. Every function is a sum of parts `f_A`, for which the links in `A` and no others are excited. Let `Π_p` be the product of `1 - P_e` over the four links of `p`, and

`D = a Σ_e (1 - P_e) + J Σ_v (1 - R_v) - b Σ_p Π_p Q_p Π_p - h Σ_e (1 - P_e) P'_e (1 - P_e)`.

All terms commute with every `P_e` (`R_v` does, since left and right translations of a link preserve the constant functions of this link). So `D` maps functions with the excited links `A` to such functions, and it vanishes on the constant function. The rest `V = H - b|P| - h|E| - D` is a sum of the terms `-b (Q_p - Π_p Q_p Π_p)` and `-h (P'_e - (1 - P_e) P'_e (1 - P_e))`. The norms of `P_e Q_p`, `e` a link of `p`, and of `P_e P'_e` are at most `√μ(B)`. So these terms have norms of at most `8 b √μ(B)` and `2 h √μ(B)`.

*Step 2: `D ≥ (δ - 3 h √μ(B)) |A|` on functions with the excited links `A`.* First, `Π_p Q_p Π_p ≤ Π_p ≤ (1/4) Σ_{e ∈ p} (1 - P_e)`, and each link is in `2(d - 1)` plaquettes. So these terms cost at most `(d - 1) b/2 · |A|`. Next, let `n_v = 1 - R_v`, and let `v` be an end of `e`. The norm of `P'_e R_v` is `√μ(B)`, so `‖P'_e f‖ ≤ ‖n_v f‖ + √μ(B) ‖f‖`, and `⟨P'_e⟩ ≤ ⟨n_v⟩ + 3 √μ(B)` in every state. Take the mean over the two ends. Each vertex has `2d` links, so with `t = min(h, J/d)`

`h Σ_{e ∈ A} ⟨P'_e⟩ ≤ (h - t) |A| + t d Σ_v ⟨n_v⟩ + 3 t √μ(B) |A| ≤ (h - J/d)₊ |A| + J Σ_v ⟨n_v⟩ + 3 h √μ(B) |A|`.

*Step 3: the small part does not close the gap.* **Proved in Lean**, `LGT.ProductVacuum.IsNearDiagonal.exists_isDressedVacuum` (`Reduction/ProductVacuum/ExcitedSets.lean`), for finitely many states per site. This is a general statement on finitely many sites, each with a vacuum state and any number of other states. *Let `D = Σ_i D_i` and `V = Σ_i V_i` with terms on at most `k` sites, at most `m` terms at a site, `‖D_i‖ ≤ M`, `‖V_i‖ ≤ v`; let each `D_i` keep the set of excited sites and vanish on the vacuum; and let `D ≥ δ |A|` on functions with the excited sites `A`. If `v` is at most a number that depends on `δ, M, k, m` only, then `D + V` has one ground state, with a gap of at least `δ/2`.* For `D_i` that act on one site each this is the theorem on weak perturbations of a product state, `LGT.ProductVacuum.IsWeakPerturbationIn.exists_isDressedVacuum`. The proof is the same. Look for an eigenvector `e^T |o⟩`, `T` a combination of creation operators. Since `D` keeps the excited sites and is at least `δ |A|`, it has an inverse of norm `1/(δ |A|)` on the functions with the excited sites `A ≠ ∅`, and the equation for `T` is

`T = - D⁻¹ (e^{-T} (D + V) e^T |o⟩ - D T)` outside of the vacuum.

The terms from `V` are of the order `v`, and those from `D` are at least quadratic in `T`, because the linear one is subtracted. In the term `i` only the part of `T` near its support occurs. So a ball of a radius `r` of the order `δ/(m k² M)` is mapped into itself if `v` is at most of the order `δ r/m`, and Brouwer's theorem gives a solution. Then `K = e^{-T} (D + V) e^T` satisfies, with `R_i = e^{-T} (D_i + V_i) e^T - D_i`,

`K f = E₀ f + D f + Σ_i [R_i, a†(f)] |o⟩`,

and `‖R_i‖` is of the order `k r M + v`. Only the part of `f` near the support of the term contributes to the commutator, so the last sum is at most `2 m max‖R_i‖` times the norm of `|A| f`. Hence every other eigenvalue is at least `E₀ + δ - 2 m max‖R_i‖`.

*For infinite groups* a link has infinitely many states. The theorem is used for finitely many states per link; the bounds do not depend on their number.

*Limits.* `μ₀` is not computed. The condition does not include couplings with `a < (d - 1) b/2`, and nothing is said about a neighbourhood of `h_c`. In the Higgs regime the statement is false for small balls in an infinite group (part G). `B` is fixed here: these are not the couplings of the Kogut–Susskind Hamiltonian, and the continuum limit is not touched.

## 10. Earlier work

The picture is not new; what is added is a proof, for every finite group of large order and in the Hamiltonian formulation.

* P. Ginsparg, Y. Y. Goldschmidt, J.-B. Zuber, *Large q expansions for q-state gauge-matter Potts models in Lagrangian form*, Nucl. Phys. B 170 [FS1], 409 (1980) (introduction, section 4 and conclusions read). They treat Euclidean Potts gauge models with matter in three and four dimensions by expansions in powers of `q^{-1/d}` and Padé approximants. Their phase diagram has a free-charge region, a confinement and a Higgs region, which meet at a triple point. The line between confinement and the Higgs region is of first order for large `q`; at `q = ∞` it does not end, and for finite `q` in three dimensions it ends, since the latent heat across it vanishes. This is a calculation of series, not a proof. By the authors the Hamiltonian form is a strongly anisotropic limit, and where the transitions are of first order it is a different theory, so their numbers do not carry over.
* J. B. Kogut, Phys. Rev. D 21, 2316 (1980) (not read; as described in the paper above): the Hamiltonian version of the `q`-state model, solvable at `q = ∞`, with corrections in powers of `1/q`. This is the closest predecessor of the two-sided bound and of the three regimes.
* E. Fradkin, S. H. Shenker, Phys. Rev. D 19, 3682 (1979) (abstract read): confinement and Higgs couplings are connected without a transition, in the Euclidean formulation.
* R. Kotecký, S. B. Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract read): a proof of first-order transitions for classical Potts models with many states, and for pure Potts gauge models with a large finite group.

Three web searches (December 2026) found no proof of a first-order transition between the confinement and the Higgs regime, and none that such a line ends. That is weak evidence.
