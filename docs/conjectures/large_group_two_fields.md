# First-order transitions of the theory with two fields, for gauge groups of large order: a check on paper

**Status.** December 2026. A check on paper by one AI author. Not in Lean, and not read by a second reader. The two points marked *(numbers)* were tested on small examples by a program. The background is `large_group_quantum_transition.md`, section 3, which is in Lean; the notation is the one there.

**Question.** On the links of the `L × L` torus, `N = L²`, with **all** states of the links and a finite group `G` with `q` elements, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

`P_e` the projection on the uniform state of the link, `Q_p` that on trivial holonomy, `R_v` that on the states that are invariant under the gauge transformations at `v`, `P'_e` that on `g_e = 1`. Does the proof of a corner of the energy go through?

**Answer.** It seems so, also for `R_v`, after a change of the variables. For `K ≥ 1` and `q ≥ q₀(K)`, if the quotients of `a, b, J, h` are at most `K`, there are three phases, and every border between two of them is a corner of the energy. This includes the border between confinement and the Higgs phase near the point where the three meet.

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

A run of a variable is of the type `O` if at some time in it a plaquette or a `T_e` that contains the variable is satisfied, and of the type `D` if not. At a fixed time let a plaquette have `i` links and `j` vertices of the type `O`, and let `t` of its `T_e` be true. Its share of the energy is at most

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

* At fixed `a, J, h` the slope of the energy in `b` falls from at least `1 - ε` to at most `ε` at **one** `b_c`.
* At fixed `a, b, J` the slope in `h`, the density of the links with `g_e ≠ 1`, falls from at least `2 - 2ε` to at most `2ε` at **one** `h_c`.
* The places follow from the two-sided bound of the energy, `(1 - 1/√q) min(2a + 2h, b + 2h, 2a + J) ≤ E₀/N ≤ min(…)`, up to `C_K/√q`.
* For `2a > b`, at a distance of more than `C_K/√q`, the phase before `h_c ≈ (2a + J - b)/2` is confinement and the one after it is the Higgs phase. **So near the meeting point there is a transition of first order between confinement and the Higgs phase**, for every finite group with `q ≥ q₀(K)`, on the line `2(a - h) = b - J`, `a` up to `K b`.

The same count seems to allow `K = q^{c''}` with a small `c''`; not worked out.

## 7. The line ends

If `160 e max(b, J) ≤ √(2/q) √(a² + h²)`, there is one ground state on every torus, with a gap of at least `(4/5) √(2/q) √(a² + h²)`. This is `LGT.AbelianFields.hasOneLevel_of_strong` (`Examples/AbelianTrivialPhase.lean`, at the time of writing on the branch of the topological order of abelian groups), **for finite abelian groups**. Its proof uses the group only through one link and through terms of norm at most one on four links, so it should hold for every finite group; that is not written. A line that ends at such a radius is expected there too (`abelian_groups_topological_order.md`, section 5.5). A uniform gap excludes a corner. *Proof.* Let `γ` be the gap on an interval of a coupling with the term `V = Σ V_x`, and `Ω` the ground state. Then `γ (⟨V²⟩ - ⟨V⟩²) ≤ ⟨V (H - E₀) V⟩ = ½ ⟨[V, [H, V]]⟩ ≤ C N`, since the terms are local. The second derivative of `E₀` is `-2 Σ_n |⟨n, VΩ⟩|²/(E_n - E₀) ≥ -2CN/γ²`. So the slopes of `E₀/N` are Lipschitz, uniformly in `L`, and the limit has no corner. ∎

**So, for abelian groups at present, the line of first-order transitions between confinement and the Higgs phase begins near the meeting point and does not reach the radius `C √q max(b, J)`, `C = 80 √2 e`.** Where it ends is not determined, and nothing is said on the end point. For `2a < b` or `2h < J` the borders are those of topological order; they are not concerned.

This gives a line that ends in the sense of the energy. That confinement and Higgs couplings near the line are joined by a path with a uniform gap needs more: a gap for `K b ≤ a ≤ C √q b` at small `h`, and the same for `h`.

## 8. What to do in Lean

* The lemmas on histories (`Net/LinkHistories.lean`, `Net/LinkHistorySum.lean`) are for abstract links and plaquettes, but with four links in each plaquette, at most two plaquettes at a link, and one coupling. They have to be stated for variables with their own rates and constraints with their own couplings, where the energy lemma is a hypothesis. The present ones are then an instance.
* The chessboard estimate (`Examples/HistoryChessboard.lean`) has to be done with the vertices. The weight is again a product over closed cells.
* Section 1 is new and short. The passage to the energy (3.9 there) stays as it is.
* Section 7 needs a finite-dimensional lemma on second derivatives and `LGT.AbelianFields.hasOneLevel_of_strong`, for nonabelian groups in a more general form.
* A first theorem would be the corner in `h` at fixed `a, b, J` with `2a > b`.
