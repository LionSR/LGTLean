# A first-order quantum phase transition for gauge groups of large order: an assessment

**Status.** December 2026. **Sections 2 and 3 are proved in Lean**, for every finite group: the main theorem is `LGT.GroupElement.exists_corner_large_group` (`Examples/LargeGroupTransition.lean`). Section 3 is the proof on paper that the Lean proof follows; one independent AI reader has checked it and found one step to repair, which is done below. No human expert has read either. **For finite abelian groups of large order the critical point of the dual clusters is the corner, in Lean**: `LGT.AbelianPotts.exists_corner_eq_critical` (`Examples/LargeAbelianPhases.lean`, section 4.1). So there is topological order at every `b > b_c`, and at no `b < b_c` (`LGT.AbelianPotts.exists_corner_eq_end`, `Examples/LargeAbelianOrder.lean`), and there are one ground state, a gap, a string tension and a linear potential of two static charges at every `b < b_c` (`LGT.AbelianPotts.exists_phase_diagram`, `Examples/LargeAbelianPhaseDiagram.lean`, section 4.2). **At `b_c` itself the infinite plane has two gauge-invariant ground states with different densities of excited plaquettes, for every finite group of large order, in Lean**: `LGT.GroupPlane.exists_two_groundStates` (`Examples/LargeGroupPlaneStates.lean`, section 4.3). For abelian groups the dual clusters have two phases at `b_c`, in Lean: open clusters decay in every box with a free boundary, chains of bad cells in every box with a wired one (`LGT.AbelianPotts.exists_two_phases`, `Examples/LargeAbelianTwoPhases.lean`, section 4.3). For sufficiently large abelian groups the [critical spectrum](../new-results/critical_spectrum.md) is proved in Lean on sufficiently large even tori. Odd sides and nonabelian gaps remain open.

**Result.** *For large `q` the ground-state energy per area is not differentiable at one value of `a/b`, and its slope jumps by nearly its largest possible value.* That both phases with their gaps and degeneracies are stable **up to** the transition is a separate statement; for abelian groups it is proved in sections 4.1 and 4.2, and for the others it is open.

## 1. The model

`G` is a finite group with `q` elements, on the torus `(ℤ/L)²`:

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`,

`P_e` the projection on zero flux (the uniform state of the link), `Q_p` the projection on trivial holonomy. Two trial states: trivial holonomy everywhere has the energy `2a(1 - 1/q)` per plaquette, with `q²` such states on the torus for `G` abelian; zero flux everywhere has `b(1 - 1/q)`, one state. They cross at `a = b/2`. For abelian `G` the model is dual to the quantum Potts model with `q` colours on the sites of the dual lattice, `a Σ_{⟨ij⟩} (1 - δ_{s_i s_j}) + b Σ_i (1 - |u⟩⟨u|_i)`, `u` the uniform state, restricted to the symmetric sector and summed over twisted boundary conditions. The ordered phase of the Potts model is the one where confinement is expected.

## 2. The easy part: the limit of large `q`

**Proposition (Lean: `LGT.GroupElement.exists_groundEnergy_large_group`, `Examples/LargeGroupCrossover.lean`).** For every finite group, `L ≥ 2` and `a, b ≥ 0`, the lowest energy `E₀` of the gauge-invariant states satisfies

`min(2a, b) - √(2ab/q) ≤ E₀/L² ≤ min(2a, b)`,

and the lower bound holds for every eigenvector, gauge invariant or not.

*Proof.* The upper bound is that of the trial states. For the lower one write `H = Σ_p [2a + b - (b Q_p + (a/2) Σ_{e ∈ p} P_e)]`, since each link is in two plaquettes. Let `S = ½ Σ_{e ∈ p} P_e`; the four `P_e` commute, so `0 ≤ S ≤ 2`. Since `Q_p P_e Q_p = Q_p/q`, we have `Q_p S Q_p = (2/q) Q_p`. For positive operators `‖A + B‖ ≤ max(‖A‖, ‖B‖) + ‖A^{1/2} B^{1/2}‖`; with `A = bQ_p`, `B = aS` the last term is `√(ab) ‖Q_p S^{1/2}‖ = √(2ab/q)`. ∎

(Checked numerically for one plaquette and `ℤ_q`, `q = 2, …, 5`: the bound holds, with equality for `b = 2a`. The norm inequality is due to F. Kittaneh, as quoted by D. Popovici and Z. Sebestyén, J. Operator Theory 56 (2006).)

**Corollary (Lean: `LGT.GroupElement.excited_of_lt`, `LGT.GroupElement.excited_of_gt`).** In every gauge-invariant ground state, for every `L ≥ 2`, let `x = Σ_e ⟨1 - P_e⟩/L²` and `y = Σ_p ⟨1 - Q_p⟩/L²`.

* For `2a < b`: `x ≥ 2 - 2b/(√q (b - 2a))` and `y ≤ 2a/(√q (b - 2a))`.
* For `2a > b`: `x ≤ 2b/(√q (2a - b))` and `y ≥ 1 - 2a/(√q (2a - b))`.

*Proof.* `a x + b y ≤ min(2a, b)` in the ground state, and by the lower bound of the form `a' x + b' y ≥ min(2a', b') - √(2a'b'/q)` for **all** couplings. Take `a' = b/2, b' = b` for `x` and `a' = a, b' = 2a` for `y`. ∎

Where the energy is differentiable, `x` is its slope in `a` per plaquette (Hellmann–Feynman; not in Lean, where the statement is on `x` itself). So for a given accuracy `ε` the slope goes from above `2 - ε` to below `ε` in a window of the width `O(b/(ε√q))` about `a = b/2`. **This is a crossover that becomes sharp for `q → ∞`, for abelian and nonabelian groups. It is not a transition at finite `q`**: these bounds do not exclude that the slope is continuous. That it jumps is section 3.

*A sharper form, in every dimension.* With `x`, `y` the densities of the links with flux and of the plaquettes with nontrivial holonomy, near orthogonality gives `x + y ≥ 1 - 1/√q` for every state, so `E₀/L² ≥ (1 - 1/√q) min(2a, b)`, which implies the bound above. In this form the statement is proved for finite graphs on which all links are in equally many plaquettes (`LGT.GroupElement.exists_lowest_pure`, `Models/PureGauge/LargeGroupEnergy.lean`); `d = 2` and every other dimension (3.10) are instances.

### 2.1 Two fields: three regimes that meet

Now all wave functions of the links, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, b, J, h ≥ 0`,

`R_v` the mean over the gauge transformations at `v`, `P'_e` the projection on `g_e = 1`. This is the gauge theory with a matter field with values in `G`, in the unitary gauge: `h` is the coupling of the hops of the matter, `J` the energy of its fluctuations.

**Proposition (Lean: `LGT.GroupElement.exists_groundEnergy_two_fields`, `Examples/LargeGroupTwoFields.lean`).** For every finite group, abelian or not, and `L ≥ 2` the lowest energy satisfies, with `m = min(2a + 2h, b + 2h, 2a + J)`,

`(1 - 1/√q) m ≤ E₀/L² ≤ m`.

*Proof.* In the chain `Q_p`, `P_e`, `P'_e`, `R_v` only neighbours do not commute, and `‖P_e Q_p‖`, `‖P_e P'_e‖`, `‖R_v P'_e‖` are at most `q^{-1/2}`. So `‖A x‖² + ‖B x‖² ≤ (1 + 1/√q) ‖x‖²` for neighbours. Let `y, x, w, z ∈ [0, 1]` be the mean densities of the excitations in a state, in this order. Then `x + y`, `x + w`, `z + w` are at least `t = 1 - 1/√q`, and the energy per vertex `2a x + b y + J z + 2h w` is at least `t m`: take the conditions with the weights `min(2a, b)`, `min(2a - min(2a, b), 2h - min(2h, J))` and `min(2h, J)`. The upper bound is that of three states: trivial holonomy and no charges, zero flux on all links, the value one on all links. ∎

For `b = J = 0`, `a = h` the links are independent and `E₀ = 2a L² (1 - 1/√q)`, so the constant is the best one. For `J = h = 0` the lower bound is better than that of section 2, since `min(2a, b) ≤ √(2ab)`.

**Corollary (Lean: `LGT.GroupElement.IsLowest.three_regimes`).** Let `s > 0` and `ε = m/(√q s)`. In every state of the lowest energy:

* for `2a + s ≤ b`, `2h + s ≤ J`: `y + z ≤ ε`, nearly no excited plaquettes and no charges;
* for `b + s ≤ 2a`, `b + 2h + 2s ≤ 2a + J`, `s ≤ J`: `x + z ≤ ε`, nearly no links with flux;
* for `J + s ≤ 2h`, `J + 2a + 2s ≤ 2h + b`, `s ≤ b`: `y + w ≤ ε`, nearly all links have the value one;

and in each case the two other densities are at least `1 - 1/√q - ε`.

So in the limit `q → ∞` the energy per vertex is the least of three linear functions, uniformly in `L`. They are the energies of the topologically ordered state, of the strongly coupled one and of the Higgs state. The regions meet at `(a, h) = (b/2, J/2)`, and their borders are the half lines `2a = b`, `2h ≤ J`; `2h = J`, `2a ≤ b`; and `2a - 2h = b - J`, `2a ≥ b`. The third one is the border between confinement and Higgs.

*What is expected, and not proved.* At a fixed large `q` the energy should have a corner along the three lines, near `(b/2, J/2)` at least; for `h = 0` this is section 3. A proof on paper that section 3 goes through with the two fields is in `large_group_two_fields.md`. The third line should end where `a` and `h` are of the order `√q b` or `√q J`: far out the terms of the single links dominate, and one link has a gap for all `a, h ≥ 0`, `(a, h) ≠ 0`, with no transition. So the strongly coupled and the Higgs region should be one phase, as in the picture of Fradkin and Shenker, but with a line of first-order transitions between them that ends. Of this, for finite abelian groups the connection of the two regions far out, by a path with a uniform gap, is proved in Lean (`LGT.AbelianFields.exists_two_phases`, section 5.5 of `abelian_groups_topological_order.md`); the line and its end are not.

## 3. A jump at finite `q`, for every finite group

**Status of this section: proved in Lean**, as `LGT.GroupElement.exists_corner_large_group`. The text below is the proof on paper, read by one independent AI reader and by no human expert. The Lean proof is the same up to (3.7); from there it takes the way of 3.9. It replaces an earlier proof for abelian groups, by duality and random clusters, in which a referee found two errors that could be repaired (the reflections of the chessboard estimate, and a case of a line that is cut only once). The present proof follows the link variables themselves in time. It uses no duality, no clusters and no closed time, and `G` need not be abelian.

**Theorem 3.1 (Lean: `LGT.GroupElement.exists_corner_large_group`).** *There are functions `ε(q) → 0`, `q → ∞`, and a number `q₀`, such that for every finite group with `q ≥ q₀` elements, abelian or not, and every `a > 0`, the limit `e(b) = lim_{L→∞} E₀(L)/L²` over all `L` exists, is concave in `b`, and there is a number `b_c` with `|b_c - 2a| ≤ 4a/√q` such that*

*all slopes of `e` before `b_c` are at least `1 - ε(q)`, and all slopes after `b_c` are at most `ε(q)`.*

*Here `E₀(L)` is the lowest energy of the gauge-invariant states on the `L × L` torus.* The slope of `e` in `b` is the density of the excited plaquettes. So `e` has a corner at `b_c`: a first-order transition at zero temperature only in the sense that the energy per plaquette has a corner as a function of the coupling. The theorem in Lean also says that `ε(q) ≤ 1/4` for `q ≥ q₀`, so that `e` is not differentiable at `b_c`, and what this means for the states: for `b < b_c` and `δ > 0`, if `L` is large, **every** gauge-invariant ground state has at least `L² (1 - ε - δ)` excited plaquettes, and for `b > b_c` every one has at most `L² (ε + δ)`. This follows from the slopes, since the energy at another `b'` is at most the mean energy of this state at `b'` (`LGT.GroupElement.IsGroundState.energy_le_add`). The proof gives `ε(q) = C q^{-1/1792}`, and `q₀` is astronomically large: here `C = (4(768e + 2) · 24^{1/4})^{1/2} ≈ 136`, so `ε(q) ≤ 1/4` alone needs `q ≥ (4C)^{1792} ≈ 10^{4900}`.

### 3.1 The law of the histories

Let `N = L²`, `E` the set of the `2N` links. On the functions of `g ∈ G^E`

`H = 2aN + bN - M`, `M = b Σ_p Q_p + a Σ_e P_e`.

`Q_p` is the multiplication with `1{holonomy of p is 1}`; call `p` *flat* in `g` if this is `1`. `P_e` replaces the value at `e` by a uniform one: its matrix element between two configurations that differ at most at `e` is `1/q`.

*Gauge invariance.* `e^{tM}` has positive matrix elements for `t > 0`, so the largest eigenvalue of `M` is simple, with a positive eigenvector (Perron–Frobenius). `M` commutes with the gauge transformations, so this vector is gauge invariant. **Hence `E₀(L)` is the lowest energy on all states**, and the Gauss law plays no role below. The limit `e(b)` exists, since the lowest energies of open boxes are additive up to `O(a + b)` times the length of the cuts.

*Parameters.* `a ≤ b ≤ 4a` (only `a ≤ b` is used, the upper bound fixes the interval), `τ = 4 (log q)/a`, `L ∈ 4ℕ`, `T = Lτ`, `Z(b) = Tr e^{TM}`. Then

`Z ≥ e^{max(b, 2a) N T}` (3.1)

(trivial holonomy everywhere; the uniform state), and `|(NT)⁻¹ log Z - λ_max(M)/N| ≤ 2 (log q)/T → 0`. Let `ρ` be the law of `(g_n)`, `n ∈ ℤ/L`, `g_n ∈ G^E`, with `ρ(g) = Z⁻¹ Π_n ⟨g_n|K|g_{n+1}⟩`, `K = e^{τM}`.

### 3.2 Cells, reflection positivity and the chessboard estimate

A *cell* is a pair `x = (p, n)`, a plaquette and the *slab* of times from `n` to `n + 1`. The cells form the torus `(ℤ/L)³`. The cell `x` *sees* the values of the four links of `p` during the slab. It is

* *ordered* if the four links do not change in the slab, and `p` is flat;
* *disordered* if all four values are different at `n` and `n + 1`, and `p` is never flat in the slab;
* *bad* otherwise.

(An earlier version used only the values at the two ends of the slab. The present definition has more bad cells and the same proof, and it is needed in 4.1.)

*Neighbours.* Two neighbouring cells in space have a link in common, two in time a plaquette at a time. So an ordered and a disordered cell are never neighbours: **between them there is a bad cell.**

*Reflections.* A reflection of the torus of the cells through the common faces of neighbouring cells is `k ↦ 2c + 1 - k` in one coordinate, as in the library (`LGT.reflectVertex`, `LGT.halfTorus`). Its planes contain links and vertices of the lattice in space, or are at two times `n`. A link that is reversed gets the inverse value. This preserves "flat", the `P_e`, and the three kinds of cells. *`ρ` is reflection positive:*

* *Time.* Given `g` at the two times of the planes, the two halves are independent. Since `K` is symmetric, they have the same law up to the reflection.
* *Space.* The law of the whole histories (3.3 for the discrete form, or Feynman–Kac) is a product of factors, one for each plaquette and each link. The planes contain two lines of links, each plaquette is on one side, and each other link too. So given the histories of the links in the planes, the two halves are independent, with the same law up to the reflection.

*For the discrete law of 3.3* the kernel `K_r` is not symmetric. But the `P_e` commute and the factor of the plaquettes is a multiplication, `K_r = (A B)^r` with symmetric `A` and `B`. On the closed circle of time the law of the `g_n` is the same with `B^{1/2} A B^{1/2}` in place of `A B`, since the factors `B^{±1/2}` cancel. So reflection positivity in time holds for it too.

In both cases `⟨F · θF̄⟩ = ⟨|⟨F | planes⟩|²⟩ ≥ 0` for every function `F` of what the cells of one half see, planes included. No positivity of a kernel is needed, because the planes contain the variables that couple the halves.

*Chessboard estimate* (as `ReflectionMaximum.chessboard_torus`): for every set `X` of cells

`ρ(all cells in X are bad) ≤ ρ(all cells are bad)^{|X|/L³}`. (3.2)

**In Lean:** (3.2) is `LGT.HistoryCells.closedSum_pow_le` (`Examples/HistoryChessboard.lean`), for the discrete law of 3.3 with every number `r` of steps, from reflection positivity in all three directions in the form of a Schwarz inequality (`LGT.HistoryCells.sq_closedSum_le`). There each link gives the square root of its factor to each of its two plaquettes, and each plaquette at a time to each of its two steps, so that the whole weight is a product over closed cells and the planes need no factor of their own.

Let the *even* plaquettes be those with an even sum of the coordinates. **Every link is in exactly one even plaquette.** Let `m = L³/2` be the number of the cells over them. **To show: `ρ(all cells over even plaquettes are bad) ≤ v^m`, with `v → 0` for `q → ∞`, uniformly in `L ≥ 480` and `b ∈ [a, 4a]`.** Then every set `X` of cells is bad with a probability of at most `u^{|X|}`, `u = v^{1/2}`.

### 3.3 Histories in discrete time

Let `r ∈ ℕ`, `δ = τ/r`, `R = Lr`, and replace `K` by `K_r = (Π_e (1 + δa P_e) · e^{δb Σ_p Q_p})^r`, the links in a fixed order. `K_r → K`. All bounds below are uniform in `r`, so they hold for `ρ`.

A *history* consists of configurations `g(0), g(1), …, g(R) = g(0)`, and for every link `e` and every *slot* `t = 0, …, R - 1`, from `t` to `t + 1`, of the choice of `1` or of `δa P_e` in the factor. In the second case we say that `e` has a *cut* in the slot. Its weight is

`Π_{t=1}^{R} e^{δb · #{flat plaquettes in g(t)}} · Π_{cuts} (δa/q)`, (3.3)

and without a cut the value at `e` does not change. The time `n` of 3.2 is `t = nr`. **From now on the condition `g(R) = g(0)` is used only to say that the slab `L - 1` ends with `g(0)`; the time is an interval.** A *run* of `e` is a maximal interval of times without a cut of `e`. It is *initial* if it contains `t = 0`.

**Types.** A run of `e` is of the type `O` if at some time in it one of the two plaquettes at `e` is flat, and of the type `D` if not. So the type is a function `σ(e, t) ∈ {O, D}`, constant between cuts. A cut is *marked* if one of the two runs at it is of the type `O`. `J` is the number of the marked cuts.

**Special cuts.** The updates have an order, first by the slot and then by the link. A cut of `e` is *special* if the new value at `e` makes one of the two plaquettes at `e` flat, together with the values that the other links have at this moment, or if it is the value that `e` had at the beginning of the slab. For given values of everything before, there are at most three such values. `S` is the number of the special cuts.

**Lemma 3.3 (order costs; Lean: `LGT.LinkHistory.card_marked_le`, `Net/LinkHistories.lean`).** `J ≤ 14 S + 2N`.

*Proof.* Let `w` be an `O`-run of `e` that is not initial, and let the plaquette `p` at `e` be flat at a time `t` in `w`. Consider the four runs of the links of `p` that contain `t`, and let `w*` be the one that started last in the order of the updates. It is not initial, since `w` is not. At the moment of its start the other three runs have started and not ended, so their links have the values that they have at the time `t`. With the new value `p` is flat. *So `w*` starts with a special cut.* The run `w` contains this moment, or `w = w*`. Since `e` is one of at most seven links (the link of `w*` and the six others in its two plaquettes), and since `e` and the moment determine `w`, at most seven runs `w` lead to the same cut. So there are at most `7S` runs of the type `O` that are not initial. Every marked cut is the start of an `O`-run or the end of one. The number of the ends is at most that of all `O`-runs, `7S + 2N`. ∎

This is where the order `q` of the group enters: *a flat plaquette fixes the value of its last link.* It is true in every group, and it is the only property of the group that is used.

**Lemma 3.4 (energy; Lean: `LGT.LinkHistory.energy_le`, the inequality of the numbers).** *At each time, with `n_D` the number of the links of the type `D`, `n_mix` the number of the plaquettes with links of both types, and `n_ex` the number of the plaquettes that are not flat, although all four links are of the type `O`,*

`b · #flat + a n_D ≤ max(b, 2a) N - (b/4) n_mix - b n_ex`.

*Proof.* A flat plaquette has four links of the type `O`. So `1{p flat}` is at most `1/4` of the number of its links of the type `O`, minus `1/4` if `p` is mixed, minus `1` if `p` is one of the `n_ex`. Each link is in two plaquettes, so `#flat ≤ (2N - n_D)/2 - n_mix/4 - n_ex`. Now `(b/2)(2N - n_D) + a n_D ≤ max(b/2, a) · 2N`. ∎

### 3.4 A bad cell has a reason

**Lemma 3.5 (Lean: `LGT.LinkHistory.cell_cases`).** *Let the cell `(p, n)` be bad. Then one of the following occurs in its slab:*

* **(α)** *one of the four links of `p` has a marked cut;*
* **(β)** *(α) does not occur, and `p` has links of both types during the whole slab;*
* **(γ)** *(α) does not occur, all four links are of the type `O`, and `p` is not flat during the whole slab;*
* **(δ₁)** *one of the four links is of the type `D` during the whole slab and has no cut in it;*
* **(δ₂)** *one of the four links is of the type `D` during the whole slab and has a special cut in it.*

*Proof.* Without (α) the types do not change in the slab, and a link of the type `O` has no cut in it. If both types occur, (β). If all four are `O`, all four values are constant, so `p` is flat always or never. In the first case the cell would be ordered; so (γ). If all four are `D`, then `p` is never flat in the slab, by the definition of the type. Since the cell is not disordered, one link `e` has the same value at the two ends. If it has no cut, (δ₁). If it has cuts, the last one gives it the value that it had at the beginning of the slab; this cut is special: (δ₂). ∎

### 3.5 The sum

**In Lean:** `LGT.LinkHistory.sum_bad_le` (`Net/LinkHistorySum.lean`), for every number of steps `r` and for abstract links and plaquettes. It is the inequality below before the constants are put in, with `s^{56} = q`, `w = e^{δb/4}`, `x = δa/q`, and any `Λ` that bounds the row sums of the table. **(3.5) itself**, divided by the total weight and with `s^{56} = q`, is `LGT.HistoryCells.closedSum_true_le_mul` (`Examples/HistoryBadCells.lean`), and the step from there to sets of bad cells is `LGT.HistoryCells.closedSum_le_pow_mul`. **(3.6)** in the form `(24/t)^{L³}`, `t^{224} = q`, for `L ≥ 464`, `t^4 ≥ 4928 log t^4` and `r ≥ 4 log q`, is `LGT.HistoryCells.closedSum_true_le_pow` (`Examples/HistoryCoexistence.lean`).

Let all `m` cells over even plaquettes be bad. Choose for each of them a case, and in (δ₁), (δ₂) the link: at most `1 + 1 + 1 + 4 + 4 = 11` choices. Fix the choice; `m_α, …` are the numbers of the cells with each case. The sets (four links) × (slab) of different cells over even plaquettes are disjoint.

*The order of the summation.* The types `σ` are determined by the history. The sum over the histories is at most the sum over **all** `σ` that change only at cuts, and over all histories, of the bound with `σ` as an independent variable; `J` depends on `σ` and the cuts only. The weight of a history is bounded by a function of the types `σ`, of the set of the cuts, and of the set of the special cuts. For given sets of cuts and special cuts the number of the histories is at most `q^{2N} q^{#cuts - S} 3^S`: the values at `t = 0`, and then one after the other. So the sum is at most

`q^{2N} Σ_σ Σ_{cuts, special cuts} e^{δb Σ_t #flat} (δa)^{#cuts} (3/q)^S`, (3.4)

where `#flat` is replaced by the bound of Lemma 3.4, `σ` changes only at cuts, and the conditions (α), (β), (γ), (δ₁), (δ₂) and Lemma 3.3 hold. We use:

* `q^{-S} ≤ q^{-S/2} q^{-(J - 2N)/28}`, by Lemma 3.3;
* for (α): `1 ≤ q^{-1/56} q^{J_x/56}`, `J_x ≥ 1` the number of the marked cuts in the cell. Over all cells of the case (α) this is at most `q^{-m_α/56} q^{J/56}`;
* for (δ₂): in the same way `1 ≤ q^{-1/4} q^{S_x/4}`, together at most `q^{-m_{δ₂}/4} q^{S/4}`;
* for (β) and (γ) the energy in Lemma 3.4: factors `e^{-bτ/4} ≤ q^{-1}` and `e^{-bτ} ≤ q^{-4}` for each cell;
* for (δ₁): there is no cut in the slab at this link.

After that a cut that is not marked has the weight `δa (1 + 3 q^{-1/4})`, and a marked one at most `4 δa q^{-1/56}`. *Nothing but a product over links and slots is left.* Distribute `a n_D` and `(b/2)(2N - n_D)` over the links, and take out `e^{δ max(b/2, a)}` for each link and slot. For one link there remains a sum over the sequences of types with the factors

| from `t` to `t + 1` | factor, at most |
|---|---|
| `D → D` | `(1 + δa(1 + 3q^{-1/4})) e^{-δa} ≤ 1 + 3 δa q^{-1/4}` |
| `D → D`, in a slab with the condition (δ₁) at this link | `e^{-δa}` |
| `O → O` | `1 + 4 δa q^{-1/56}` |
| `O → D`, `D → O` | `4 δa q^{-1/56}` |

In a slab with (δ₁) the link is of the type `D` all the time, which gives `e^{-aτ} = q^{-4}`. So the sum for one link is at most `2 exp(11 a T q^{-1/56})` times these factors: *there is no entropy per unit of time besides the ends.* Together, with (3.1),

`ρ(all even cells bad) ≤ 2^{2N} q^{2N(1 + 1/28)} exp(22 N a T q^{-1/56}) · [q^{-1/56} + q^{-1} + q^{-4} + 4 q^{-4} + 4 q^{-1/4}]^m`. (3.5)

Now `2N = 4m/L` and `aT = 4L log q`. The exponential is `exp(176 m q^{-1/56} log q)`, at most `e^m` for large `q`. The first two factors are at most `(2q^{29/28})^{4m/L} ≤ 2^m q^{m/112}` for `L ≥ 480`. Hence

`ρ(all even cells bad) ≤ v^m`, `v = C q^{-1/112}`. (3.6) ∎

The values at the time `0` cost `q^{2N}`; this is a term of the order `L²` against `m ~ L³`, which is why no closed time is needed.

*Check by machine.* Lemma 3.3 with its two steps, Lemma 3.4 and Lemma 3.5 (one of the cases always occurs) held in 6000 random histories for the groups `ℤ₂`, `ℤ₃` and `S₃` on tori with `L = 2, 3, 4`, with about 100000 bad cells of all five kinds. This tests the combinatorics and not (3.5).

### 3.6 Two plaquettes at any two times

By 3.2 and (3.6), sets of bad cells have a probability of at most `u^{|X|}`, `u = C q^{-1/224}`. Between ordered and other cells there is a bad one, so Peierls' argument in the coordinate planes applies as in `LGT.Potts.ordered_disordered_le`. If `p` is flat at the time `n` and `p'` is not flat at `n'`, then one of the cells `(p, n)`, `(p', n')` is bad, or the first is ordered and the second is not. So

`ρ(p flat at n, p' not flat at n') ≤ κ`, `κ = (768 e + 2) u^{1/4} = C q^{-1/896}`. (3.7)

*The exponent `1/4`.* In a plane every wall between an ordered cell and another one has a bad cell at one of its ends, and one bad cell can serve four walls. So a contour with `k` walls has at least `k/4` bad cells, and its probability is at most `(2u^{1/4})^k`. The library assumes `u^{4|X|}` in place of `u^{|X|}` (`LGT.Potts.HasFewMixedCubes`), which is the same after `u → u^{1/4}`.

**In Lean** (3.7) is `LGT.HistoryCells.flat_excited_le`, and the statement for arbitrary times, for the discrete law and any two steps, is `LGT.HistoryCells.flat_excited_le_two` (`Examples/HistoryTwoTimes.lean`). There `e^{tM}` is a power of the symmetric positive semidefinite matrix of a step, and the function of the number of steps is decreasing by the same argument (`LGT.TwoTimes.trace_le`), so no limit of small steps is needed.

*For arbitrary times the same holds with `2κ`.* Let `f_p(t) = 1{p is flat at the time t}` in the law of the histories in continuous time, and `F(t) = ⟨f_p(0) f_p(t)⟩ = Z⁻¹ Tr(Q_p e^{tM} Q_p e^{(T-t)M})`. In a basis of eigenvectors this is a sum of functions `c e^{tx + (T-t)y}`, `c ≥ 0`. So `F` is convex, and symmetric about `T/2`, hence decreasing on `[0, T/2]`. Therefore for `0 ≤ s ≤ τ`

`⟨f_p(0)(1 - f_p(s))⟩ = F(0) - F(s) ≤ F(0) - F(τ) ≤ κ`,

and `⟨f_p(0)(1 - f_{p'}(nτ + s))⟩ ≤ ⟨f_p(0)(1 - f_{p'}(nτ))⟩ + ⟨f_{p'}(nτ)(1 - f_{p'}(nτ + s))⟩ ≤ 2κ`.

### 3.7 From coexistence to the jump

Let `Y = (NT)⁻¹ Σ_p ∫ f_p(t) dt ∈ [0, 1]`. By 3.6 `⟨Y(1 - Y)⟩ ≤ 2κ`, for all `b ∈ [a, 4a]`, `L ≥ 480` (in Lean for the discrete law: `LGT.HistoryCells.sum_density_le_of_large`).

**Lemma 3.2 (Lean: `LGT.PressureJump.exists_jump`, `Net/PressureJump.lean`).** *Let `ν_n` be finite measures on `[0, 1]`, not zero, `V_n → ∞`, `Z_n(b) = ∫ e^{bV_n y} dν_n(y)`, and let `V_n⁻¹ log Z_n(b) → f(b)` for all `b` in an interval `(A, B)`. Let `0 < η < 1/2`, and for every such `b` let `⟨y(1 - y)⟩ ≤ η²/2` in the law `Z_n(b)⁻¹ e^{bV_n y} ν_n`, for large `n`. Then there is `c ∈ [A, B]` such that all slopes `(f(y) - f(x))/(y - x)` with `x < y < c` are at most `η`, and all with `c < x < y` are at least `1 - η`.*

*Proof.* `y(1 - y) ≥ η/2` for `η ≤ y ≤ 1 - η`, so at every `b` the law gives at least the weight `1/4` to `y ≥ 1 - η` or to `y ≤ η`. One of the two happens for infinitely many `n`. In the first case `Z_n(b + s) ≥ e^{sV_n(1 - η)} Z_n(b)/4` for these `n`, so `f(b + s) - f(b) ≥ (1 - η) s` for all `s > 0`: call `b` *up*. In the second case `f(b) - f(b - s) ≤ ηs` in the same way. Since `η < 1 - η`, all points after a point that is up are up. Let `c` be the infimum of these. ∎

In the application `V = NT`, `ν` is the image under `Y` of the measure on the histories without the factor of the plaquettes, and `f(b) = lim (NT)⁻¹ log Z(b) = 2a + b - e(b)`. The hypothesis holds with `η = √(4κ)`, on `(a, 4a)`. So the slopes of `f` are at most `η` before a point `b_c`, and at least `1 - η` after it; for `e` the slopes are `1` minus these. This is the theorem on `(a, 4a)`, with `ε = η`.

*The place of `b_c`.* By section 2, `max(b, 2a) ≤ f(b) ≤ max(b, 2a) + √(2ab/q)`. `f` is convex. So its slopes before `b < 2a` are at most `(f(2a) - f(b))/(2a - b) ≤ (2a/√q)/(2a - b)`, and those after `b > 2a` at least `1 - (2a/√q)/(b - 2a)`. At the distance `4a/√q` from `2a` these bounds are `1/2`, which is more than `η` and less than `1 - η`. So `|b_c - 2a| ≤ 4a/√q`, for `q > 16`, and `b_c` is not an end of the interval. The same bounds extend the statement to all `b > 0`. ∎

### 3.8 Two questions

**What needs `G` abelian?** Nothing. In the earlier proof it was the duality to the Potts model. The same argument for the Potts model with `q` colours (spins in place of links, equal neighbours in place of flat plaquettes) should give the corresponding theorem for every integer `q`; this was checked in outline only. There a site is in two even plaquettes, so one takes the plaquettes with both coordinates even, `m = L³/4` and `u = v^{1/4}`.

**Can one take first `L → ∞` at a fixed temperature and then `T → 0`?** With this proof not directly: the values at the time `0` cost `q^{2N}`, which is small against `v^{-m}` only if the number of the time steps is large, here at least 480. For a fixed number `L₀ ≥ 480` of steps the bound (3.6) holds, but Peierls' argument would have to be adapted to a torus with different sides. `T = Lτ` is shorter for the ground state.

### 3.9 The passage to the energy in Lean

Up to the bound of `⟨Y(1 - Y)⟩` the Lean proof is the one above, for the law in discrete time with `r` steps in each slab. After that it avoids the exponential `e^{tM}` and all uniformity in `b`.

1. *A positive eigenvector.* `M = a Σ_e P_e + b Σ_p Q_p` has an eigenvector `ψ > 0`, `Mψ = λψ` (`LGT.LinkPotential.exists_isTop`). `E₀(L) = 2aL² + bL² - λ` is the lowest energy of the gauge-invariant states (`LGT.GroupElement.IsGroundState.isTop`): the mean of `ψ` over the gauge transformations is gauge invariant and positive, and the absolute value of any eigenvector `φ` with the eigenvalue `μ` satisfies `μ|φ| ≤ M|φ|` pointwise, so `μ ≤ λ`.
2. *Many steps.* The matrix `S` of a step satisfies `e^{(λ-ε)/r} ψ ≤ Sψ ≤ e^{(λ+ε)/r} ψ` for large `r` (`LGT.LinkStep.eventually_step`; time in units of a slab). With nonnegative matrix elements and positivity of `S` this bounds the trace of its powers on both sides, up to the number of the configurations (`LGT.PositiveEigenvector.trace_pow_le`, `LGT.PositiveEigenvector.le_trace_pow`). So `log Z_r = Lλ` up to an error `1 + 2L² log q` (`LGT.HistoryCells.eventually_log_sum`).
3. *The limit `L → ∞`, over all `L`.* Products of the positive eigenvectors of blocks, and `1` on the links that remain, are positive functions `Φ` with `cΦ ≤ MΦ ≤ c'Φ`, so `c ≤ λ ≤ c'` (`LGT.LinkPotential.IsTop.tile`, `LGT.TorusDensity.exists_tendsto`). No boundary terms have to be estimated in a quadratic form.
4. *The jump.* Lemma 3.2 holds along every filter. It is used along the iterated one, first `r → ∞` and then `L → ∞` (`LGT.HistoryCells.iterated`), so pointwise limits in `b` are enough (`LGT.HistoryCells.exists_jump_eigenvalue`).

### 3.10 `d ≥ 3` space dimensions

**Status: proved in Lean for every `d ≥ 2`**: `LGT.Hypercubic.exists_energy_corner_pure`, `LGT.Hypercubic.exists_energy_corner_field` and `LGT.Hypercubic.exists_energy_corner_plaquette` (`Examples/CubePhaseDiagram.lean`). The energy per vertex converges for `L → ∞` by `LGT.GroupElement.exists_energyDensity_dimensions` (`Examples/LargeGroupEnergyDensity.lean`). The steps before this, with the convergence as a hypothesis, are `LGT.Hypercubic.exists_corner_pure` (`Examples/CubeCornerPure.lean`) and, with the matter field, `LGT.Hypercubic.exists_corner_field` and `LGT.Hypercubic.exists_corner_plaquette` (`Examples/CubeCorner.lean`), for all finite groups of at least `q₀(d, ε)` elements, or `q₀(d, K, ε)` with matter. The error is `ε = C q^{-1/(48·2^d)}`, `C` a number that depends on `d`, and on `K` with matter: `LGT.Hypercubic.exists_corner_pure_rate`, `LGT.Hypercubic.exists_corner_field_rate`, `LGT.Hypercubic.exists_corner_plaquette_rate`. For `d = 2` this is `q^{-1/192}`, in place of `q^{-1/1792}` in Theorem 3.1. The text is the older proof on paper; the Lean proof has the same cells and energies, another count of the histories (`Net/{ConstraintCount,RunConstraints,RunSum}.lean`), and obtains the pure theory from the one with matter for `h = 0` (`LGT.GroupElement.IsPhysicalGround.isLowestTwoField`).

On `(ℤ/L)^d` there are `d` links and `D = d(d-1)/2` plaquettes for each vertex, each link is in `k = 2(d - 1)` plaquettes, and `bk/4 = a` at `b* = 2a/(d - 1)`.

*The two-sided bound (Lean: `LGT.GroupElement.exists_groundEnergy_dimensions`, `Examples/LargeGroupDimensions.lean`).* `(1 - 1/√q) m ≤ E₀/L^d ≤ m`, `m = min(da, Db)`, for every finite group and all `d, L ≥ 2`, `a, b ≥ 0`. The densities cross over in a window of the relative width `1/√q` (`LGT.GroupElement.crossover_dimensions`). With the matter field `m = min(da + dh, Db + dh, da + J)` (`LGT.GroupElement.exists_groundEnergy_two_fields_dimensions`).

*Claim.* For every `d ≥ 2` there are `q₀(d)`, `C_d` and `κ_d > 0`, such that Theorem 3.1 holds on `(ℤ/L)^d` for `q ≥ q₀(d)` with the energy per plaquette, `ε = C_d q^{-κ_d}` and `|b_c - b*| ≤ 2b*/√q`.

**Cells.** A cell is a unit cube of the lattice in space, of dimension `d`, times a slab of time. The cells form the torus `(ℤ/L)^{d+1}`. A plaquette in a slab is ordered, disordered or bad as in 3.2. A cube is *ordered* if all its plaquettes are, *disordered* if all its plaquettes are, and *bad* otherwise. A plaquette as a cell is not enough: the reflections do not carry it to the parallel planes.

1. *A bad cube has a bad plaquette.* Two plaquettes with a common link are not one ordered and the other disordered, and the plaquettes of a cube are connected through common links.
2. *Between an ordered and a disordered cube there is a bad one.* Neighbours in space have a face in common, neighbours in time a cube at a time.

**Reflections.** The planes are lattice hyperplanes, or two times. They contain vertices, links and, for `d ≥ 3`, plaquettes. Give each link the share `2^{-(d-1)}` of its factor for each cube that contains it, and each plaquette `2^{-(d-2)}`. Then the weight is a product over closed cells. Given the histories of the links in the planes the two halves are independent, with the same law up to the reflection; a link that is reversed gets the inverse value, which preserves the conjugacy class of a holonomy up to inversion and so "flat". The Schwarz inequality and the chessboard estimate in `d + 1` directions follow as in 3.2.

**The energy of a mixed cube.** This was the step that could fail: a cube with some flat plaquettes, some that are not flat, and no cut on the links of the flat ones. *It does not fail.* At a fixed time and for given types, a flat plaquette has four links of the type `O`, so `1{p flat} ≤ ¼ #(O-links of p) - ¼ 1{p mixed} - 1{p excited}`, and the sum over `p` is

`b · #flat + a n_D ≤ max(bk/4, a) |E| - (b/4) n_mix - b n_ex`, for every `d`. (3.8)

In words: a link without a cut has lost its electric energy `a`, and gets it back only if **all** `k` plaquettes at it are flat. So a mixed plaquette costs at least `b/4` and an excited one, with four constant links, costs `b`. Nothing is gained elsewhere in the cube or outside of it. A cube that is bad without a marked cut, and whose links of the type `D` are all updated, has a mixed or an excited plaquette during the whole slab, and each plaquette is in `2^{d-2}` cubes. The cube therefore costs at least `2^{-(d-2)} b/4` at all couplings, not only near `b*`. For `d = 3`, `a = b = 1` the share of a good cube is `3`, and the exact least costs of a bad one are `1/4` with links of both types (one link of the type `O`), and `1` if all links are of the type `O` (two faces not flat; by the Bianchi identity one alone is impossible). These two numbers are from an enumeration of the `2^{12}` types.

**The entropy.** That for `d ≥ 3` the flat plaquettes are not independent does not matter. Only an upper bound of the sum over the histories is used, and in it only that a flat plaquette fixes the value of its last link. The lower bound `Z ≥ e^{max(Db, da) L^d T}` is that of the two trial states.

**The sum.** A link and its neighbours are `K = 1 + 3k` links, and an update has at most `k + 1` special values. So `J ≤ 2K S + |E|` in place of Lemma 3.3. Lemma 3.5 is about one plaquette and does not change. The cubes at the vertices with even coordinates have no link in common; there are `m = 2^{-d} L^{d+1}` of them in all slabs (`L` even), and if all cells are bad, each of them is. Choosing the bad plaquette in each is a factor of at most `2^{d-2} D` for each cube. With `τ = C log q / min(a, b)` each reason has a weight of at most `q^{-1/(8K)}`, as in 3.5 (there `K = 7`), the link factor is `exp(C_d m q^{-1/(8K)} log q)`, and the values at the time `0` cost `q^{|E|(1 + 1/(4K))}`, `|E| = d 2^d m/L`, which is at most `q^{m/(16K)}` for `L ≥ L₀(d)`, about `17 K d 2^d`. So

`ρ(all cells bad) ≤ (C_d q^{-1/(16K)})^m`, and sets `X` of cells are bad with a probability of at most `u^{|X|}`, `u = (C_d q^{-1/(16K)})^{2^{-d}}`.

For `d = 3`: `K = 13`, `u = C q^{-1/1664}`.

**The rest.** Peierls' argument is made in coordinate planes and holds in `d + 1` directions (`LGT.BadCells.separated_le`, for every dimension). So two plaquettes of any directions, at any two times, are both flat or both not, up to a probability `C_d u^{1/4}`. From there 3.7 and 3.9 apply: the limit `L → ∞` of the energy by blocks with `1` on the links between them, in `d` directions, and Lemma 3.2. *The place of `b_c`:* the energy per plaquette is concave and between `(1 - 1/√q) min(b*, b)` and `min(b*, b)`, so its slopes after `b > b*` are at most `b*/(√q (b - b*))`, and those before `b < b*` at least `1 - b*/(√q (b* - b))`. At the distance `2b*/√q` both bounds are `1/2`. ∎

**With matter.** The inequality of section 4 of `large_group_two_fields.md` is a statement on one plaquette. In `d` dimensions a link gives `1/k` of its terms to each of its plaquettes, and a vertex `1/(4D)` to each of the `4D` pairs of it and a plaquette at it. So the share of a plaquette is that of `d = 2` with `a/(d-1)`, `h/(d-1)`, `J/D` in place of `a`, `h`, `J`, **and the lemma applies word for word**: a plaquette with the wrong types costs at least `min(b, J/D)/4`. The cells are cubes with their vertices. The kinds of good cubes are the three there, and cubes with a common face still have a link with its vertices in common. So the same changes give the corners of section 6 there, for couplings with bounded quotients. Every pair of a mixed cube and a neighbour is covered by the same count; no new case appears.

**What the numerical check covers.** `scripts/numerics/large_group_cubes.py`, `d = 3`: the enumeration above, and for 360 random histories with values in `ℤ₂`, `ℤ₃`, `S₃` and `L = 2, 3` the bound of the marked cuts, (3.8), the five reasons, and points 1 and 2 within a cube. It does not test the sum, and nothing was computed for the case with matter.

**In Lean.**

| step | file |
|---|---|
| counting the histories, and the sum over them | `Net/{ConstraintCount,RunConstraints,RunReasons,RunSum}.lean` |
| reflection positivity and the chessboard for a property of the cells, with a length for each direction | `Net/{SlabTimes,SlabChessboard,ReflectedCells,ClosedSums,ClosedHistories,ChessboardTorus}.lean` |
| the energy of a mixed plaquette, with matter | `Gauge/SquareMatter.lean` |
| cubes, their reflections, and bad cubes | `Gauge/Lattices/{HypercubicCells,HypercubicReflections,HypercubicBadCubes,HypercubicCosts}.lean` |
| two places are in the same phase | `Net/ThreePhaseShare.lean`, `Examples/CubePhases.lean` |
| the jump of the slope | `Examples/CircleJump.lean` |
| matter variables in place of the Gauss law, and the pure theory as a case | `Models/PureGauge/{MatterVariables,PureInMatter}.lean` |
| the place of the corner and the densities | `Examples/{CubeCorner,CubeCornerPure}.lean` |

*Expected and not new as a picture:* for classical pure Potts gauge models with a large finite group in dimension at least three Kotecký and Shlosman prove a first-order transition (Commun. Math. Phys. 83, 493 (1982); abstract read). The claim here is for the ground state of the Hamiltonian.

## 4. What this does not give

Nothing in sections 2 and 3 is on gaps, with one or two fields, on the number of the ground states, or on the string tension. For abelian groups see 4.1 for `b > b_c` and 4.2 for `b < b_c`.

* For groups that are not abelian, the low levels for all `a < a_c` and one gapped ground state for all `a > a_c`; for all large groups, both at `a_c`. Away from the transition by a fixed amount an expansion should do; up to it one needs the theory of Pirogov and Sinai, with metastable free energies, in continuous time. The theorem of C. Borgs, R. Kotecký and D. Ueltschi (Commun. Math. Phys. 181 (1996), abstract read) is of this type, for small quantum perturbations of a classical Hamiltonian. `P_e` and `Q_p` do not commute, but `‖P_e Q_p‖ = q^{-1/2}`, so the two families are nearly orthogonal, and a version of that theory should apply. I did not find it stated for this model.
* The rate at which `a_c(L)` converges, `q₀` of a realistic size.

### 4.1 The levels up to the corner, for abelian groups

**Status: proved in Lean** (`LGT.AbelianPotts.exists_corner_eq_critical`, standard axioms), with both sides: for `G` abelian and `q ≥ q₀`,

* at every `b > b_c` the dual clusters decay (`LGT.SpaceTime.Decays`), and there is topological order (`LGT.AbelianPotts.HasTopologicalOrder`): `q²` levels, a uniform gap, no local operator distinguishes them;
* at every `0 < b < b_c` the clusters do not decay, and with a wired boundary the probability of a connection to the distance `n` is at least some `κ > 0` for all `n`.

So `a = λ b_c`, with the number `λ` of `LGT.AbelianPotts.exists_criticalRatio`: `(a, b_c)` is the critical point of `LGT.AbelianPotts.exists_criticalCoupling`, where `b` is fixed and `a` varies. (`Decays` is a bound for infinitely many numbers of time steps in a unit of time; its negation holds for all large ones.) For `b < b_c` there are one ground state, a gap, a string tension and a linear potential of two static charges (section 4.2), and nothing is said at `b_c`. An earlier version of the argument on paper was checked by one independent AI reader, who found two errors (steps 1 and 6) and several gaps; the Lean proof has the repairs. The text below follows it, except that the paper argument needs "outermost" contours, which the Lean proof does not. `G` is abelian, `q` is large and `b > b_c`, the side with flat plaquettes. *Claim: the connections in the clusters of the dual Potts model decay exponentially, `LGT.SpaceTime.Decays`, at every `b > b_c`.* Then the critical point of the clusters is not on this side of the corner.

Sharpness alone (`Net/SpaceTimeSharpness.lean`) does not give this. Near `b_c` a small density of the excited plaquettes does not exclude clusters that are infinite and thin, and the one small number that `LGT.UniformSharpness.exists_decay` needs has to be smaller than a bound that tends to zero for `b → b_c`. So `θ_N ≤ 1/(K N)` is needed at some large `N`, with `K` depending on `b - b_c`.

**Step 1. The clusters in the gauge theory.** Expand `x + 1{g' = g}` for each link and slot, and `w⁴ = 1 + (w⁴ - 1)` for each flat plaquette and time. This is a joint law of the values `g`, of the *cuts* of the links, and of a set of *marks* on flat plaquettes. A cut of the link `e` is an open bond in space between the two plaquettes at `e`, a mark on `p` is a closed bond in time at `p`; `ω` is the set of the open bonds. **Summed over `g` this is not the law of the random clusters**, since `ρ` is a trace over all states, without the Gauss law. By Fourier transform the weight of `ω` is `Π_{ω} (odds/q) · N(ω)`, `N(ω)` the number of the `G`-valued cycles on `ω`; the random clusters have all cycles, and `ρ` only those that satisfy at most `2L² + 1` further constraints (the total flow through each spatial dual bond, summed over the time, vanishes). See step 5a. Given `g`, all choices are independent: a link that changes has a cut, one that does not has a hidden cut with the probability `x/(1 + x)`, and a flat plaquette has a mark with the probability `1 - w^{-4}`.

**Step 2. Calm and wild cells.** This is the step that was open: *what the clusters do in ordered cells*. A cell `(p, n)` is

* *calm* if in its slab the four links have no cut, `p` is flat, and `p` has a mark at a time strictly inside the slab;
* *wild* if the four values at the two ends of the slab are different, and `p` is never flat in the slab;
* *bad* otherwise.

A path of open bonds that enters a calm cell cannot leave it. It cannot cross a link without a cut, nor pass the mark. So a connection from `0` to the distance `n` goes through a chain of cells that are not calm, up to its two end cells. Calm and wild cells are never neighbours.

*Bad cells are improbable.* A bad cell has one of the reasons of Lemma 3.5, where hidden cuts count as cuts, or the new one: (ε) no cut of the four links and `p` flat during the whole slab, but no mark inside it. If `p` is flat at an end of the slab, any cut of its links in the slab is marked, which is (α). Given the values and the cuts, (ε) has about the probability `q^{-4b/a}` for each cell, independently for all cells. So sets `X` of bad cells have at most the probability `(C u^{c})^{|X|}`, by the sum over the histories and the chessboard estimate, which holds since the kinds of cells are symmetric under all reflections. (The reader tested the list of the six reasons on random histories by machine: no exception in 39000 bad cells.) **In Lean:** the joint law is `LGT.HistoryCells.jointWeight`, and the bound is `LGT.HistoryCells.sum_spoiled_le` (`Examples/HistoryClusters.lean`; the cells called bad here are *spoiled* there): if bad cells of 3.2 in any set `A` have at most the part `v^{#A}` of the total weight, spoiled cells in any set `T` have at most the part `(v + 4√(r x) + w^{-4(r-1)})^{#T}`. The chessboard estimate is used only for the values `g`, with the cells of 3.2. Hidden cuts and missing marks are added afterwards, since given `g` they are independent; `r x` is the bound for a hidden cut of one link in one slab, and the square root is there because a link belongs to two cells. That a connection goes through a chain of neighbouring cells that are not calm is `LGT.HistoryCells.exists_chain` (`Examples/HistoryChains.lean`).

**Step 3. Contours** (Lean: `Net/ContourFields.lean`). A *contour* of a set `X` of cells is a class of faces between `X` and its complement under the relation "both at one square of four cells". As a `ℤ₂`-field on the pairs of neighbours it has no flux, since each square has an even number of faces of the boundary, and they are all in one class. With at most `L/2` faces it lies in a box, and there it is the gradient of a function `ψ_γ` that vanishes far from `γ`. So, if all contours are small, `1_X = c + Σ_γ ψ_γ` with one constant `c ∈ ℤ₂` (`LGT.ContourField.exists_decomposition`). This replaces a statement on inner and outer sides, and the connectedness of the boundary (`LGT.Contour.boundary_connected`, `Net/ContourConnected.lean`), which the Lean proof does not use.

**Step 4. The sea** (Lean: `LGT.ContourField.IsTwoPhase.not_sea_le`, `Net/ContourSea.lean`). Let `A`, `B` be two random sets of cells that are never neighbours, and let given cells `T` be all outside of both with at most the probability `v^{6#T}`. The two sets have the same role. A given set of `k` faces is in the boundary of `A` with at most the probability `(2v)^k`, since each face has a cell outside of both at one side, and a cell has 6 faces. With `w = 13122 v ≤ 1/192000` and `2K ≤ L`, `A` is a *sea* (all contours have at most `K` faces and `c = 1`) up to the probability

`P(#B ≥ 3L³/4) + 4^{-L³} + 6L³ w^{K+1} + exp(-L³/(4000 K³))`.

*Proof.* If `B` has fewer than `3L³/4` cells and fewer than `L³/8` are outside of both, `A` has at least `L³/8` cells. If `c = 0`, each of them has `ψ_γ = 1` for some contour, and `ψ_γ` has at most `125 #γ³` such cells. For `λ ~ K^{-3}` the mean of `Π_γ (1 + κ(#γ))`, `1 + κ(k) = e^{λ k³/2}`, over the histories with small contours is at most `exp(Σ_γ κ(#γ)(2v)^{#γ})`: the product is a sum over the **subsets** of the contours, which are disjoint sets of faces. The exponent is a small part of `λL³`. ∎

*Many cells of one kind* (Lean: `Examples/HistoryTilt.lean`). For `b_c < b' < b` the density `Y` of the flat plaquettes satisfies `P_b(Y ≤ 1/4) ≤ e^{(b - b')V/4} Z(b')/Z(b) → 0`, since the pressure has a slope of at least `3/4` between `b'` and `b`; this is where `b > b_c` is used, and it is needed in full. If three quarters of the cells are disordered, `Y ≤ 1/4`. In the same way `P_b(Y ≥ 3/4) → 0` for `b < b_c`. First the torus is large, then the number of the steps.

**Step 5. The two sides.** *Above `b_c`* the calm cells are a sea. The chain of step 2 crosses no contour, so `ψ_γ` is constant on it for each `γ`, and one contour, with at least a multiple of `n` faces, encloses all of it (`LGT.ContourField.IsTwoPhase.chain_le`, `LGT.HistoryCells.historyProb_le`). So connections in `ρ` to the distance `n` have a probability of at most `C (8w)^{cn} + o(1)`. *Below `b_c`* the disordered cells are a sea. A given one belongs to a connected component that reaches any fixed distance, up to a small probability: otherwise a contour of a few faces encloses it (`LGT.ContourField.IsTwoPhase.not_joined_le`). Neighbouring disordered cells are joined in the clusters: no plaquette is flat, so there is no mark, and all links have a cut (`LGT.HistoryCells.le_historyProb`). The random clusters have more connections than `ρ` (`LGT.HistoryCells.historyProb_le_freeProb`), so they do not decay. This side needs neither step 5a nor step 6.

**Step 5a. From `ρ` to the random clusters (Lean: `LGT.HistoryCells.freeProb_le_of_history`, `Examples/HistoryComparison.lean`).** The random clusters on the same torus dominate `ρ`: adding a bond `e` multiplies the number of the cycles by the number of the values that they can take at `e`, which increases with `ω` and with the group of the allowed cycles. The two partition functions differ at most by the factor `q^{2L² + 1}`. (In Lean `q^{3L²}`, `LGT.HistoryCells.card_cycles_le`: the cycles of histories are the image of the histories under a homomorphism, and only the numbers of the elements are compared, without the list of the constraints.) All odds are proportional to `e^t`, so, as in step 6, at some `t` between `t₁` and `t₂` the random clusters have at most `(2L² + 1) log q/(t₂ - t₁)` more open bonds in the mean than `ρ`, in a volume of the order `L³`. Summed over all vertices, the difference of the probabilities is bounded by a multiple of this (`LGT.RandomCluster.sum_mean_sub_le`), so the probability of a connection from `0` to the distance `n` differs at this `t` by at most `C n³ log q/(L (t₂ - t₁))`, which tends to zero. Both probabilities increase with `t`. (This replaces the wrong identification in an earlier version of step 1. The reader proposed a grid of wired walls that does steps 5a and 6 at once; with 5a the lemma of step 6 can stay as it is.)

**Step 6. From the torus to the wired boundary (Lean: `LGT.SpaceTime.decays_of_freeProb`, `Net/SpaceTimeFree.lean`).** *If at `t₂`, for every `ε > 0`, the connections to some distance `n` have at most the probability `ε` on arbitrarily large tori without a wired boundary, for infinitely many numbers of time steps, then there is decay with a wired boundary, `LGT.SpaceTime.Decays`, at every `t < t₂`.*

*Proof.* Along the curve `(a e^t, b e^{-t})` all odds are proportional to `e^t`, so the mean number of the open bonds is `∂_t log Z`. Wire a shell `B` at the distance `R` from a vertex. `log(Z_B/Z)` is between `-C R^d log q` and `0`, uniformly in the number of the time steps: the cost is one factor `q` for each column of the shell in a unit of time, and one for each closed bond in time. So at some `t` in `[t₁, t₂]` the wiring adds at most `C R^d log q/(t₂ - t₁)` open bonds. The number of the open bonds near a vertex `y`, minus the indicator of a connection from `y` to the distance `n`, is an increasing function. Summed over the vertices `y` inside the shell, more than `c R^{d+1}` per time step, this gives `θ_{2N}(t₁) ≤ P_torus(0 joined to n)(t₂) + C_n/(N (t₂ - t₁))` (`LGT.SpaceTime.curveProb_le_freeProb`). A shell separates, so for the events inside it is as good as everything behind it (`LGT.HomogeneousClusters.mean_eq_of_separates`). If there were no decay at `t < t₁`, `LGT.SpaceTime.exists_longRange_of_not_decays` would bound the left side from below for all `N`. ∎ The order of the choices is `n`, then `N`, then the number of the time steps and the torus. An earlier version of this step used the differentiability of the limit of the pressure, with the limits in a wrong order.

With steps 5 and 5a at couplings between `b_c` and `b` (for `b > 4a` by monotonicity): **there is decay at every `b > b_c`.** ∎

*What follows, in Lean.* The `q²` lowest levels, one in each flux sector, with a uniform gap above them, follow from `Decays` by `LGT.AbelianPotts.exists_criticalCoupling`, and that there are no such levels for `b < b_c` by `LGT.AbelianPotts.exists_criticalCoupling_iff`. Together this is `LGT.AbelianPotts.exists_corner_eq_end`.

### 4.2 String tension, static charges and gap for `b < b_c`

**Status: in Lean, `LGT.AbelianPotts.exists_phase_diagram` (`Examples/LargeAbelianPhaseDiagram.lean`).** *Theorem: for `q ≥ q₀` and `0 < b < b_c` there is one lowest level among the gauge-invariant states, a gap above it that does not depend on `L`, the lowest energy in a sector with flux is higher by at least `σ L`, `σ > 0`, and every energy with two opposite static charges at the distance `r` is higher by at least `σ' r - C`, `σ' > 0`.*

Notation. `P` is the law of the random clusters of the dual Potts model, with the odds proportional to `e^t`; larger `t` is smaller `b`. A cell is *open* if its four links have an open bond in the slab and there is no closed bond in time at `p`. A disordered cell is open. "Open" is increasing. A *bad chain* is a chain of cells that are not open, neighbours if they are at one square. `u_n^ξ` is the probability of a bad chain from the central cell to the distance `n`, in the box of radius `2n` with the boundary condition `ξ`.

**Steps a-d are in Lean**: `LGT.AbelianPotts.exists_badDecays` (`Examples/LargeAbelianBadChains.lean`). For `q ≥ q₀` and every `a > λ b`, that is `b < b_c`, `u_n^free ≤ C e^{-cn}` for all `n`, for all large `m`, on all tori above one size (`LGT.SpaceTime.BadDecays`, `Net/SpaceTimeCells.lean`). A slab is there a unit of time, by a choice of the unit.

**a. On the torus** (Lean: `LGT.HistoryCells.smallOnTori_of_slope`, `LGT.ContourField.IsTwoPhase.square_chain_le`). For every `ε > 0` there is `n` such that at `t₀` (that is, some `b' < b_c`), on every large torus and for all `m ≥ m₀(torus)`, a bad chain from a given cell to the distance `n` has at most the probability `ε`: `LGT.ContourField.IsTwoPhase.chain_le` with the two phases exchanged gives this for the histories `ρ`. (There the neighbours have a common face; for neighbours at one square the same proof works, since a contour with one of the faces of a square has the other ones of the boundary there too.) The random clusters have more open bonds than `ρ` at the same `t` (`LGT.HistoryCells.historyProb_le_freeProb` for one event), so it holds for `P` without step 5a.

**b. The box** (Lean, for general random clusters: `LGT.RandomCluster.boxMean_le_given`, `LGT.RandomCluster.given_le_boxMean`, `Net/FreeBox.lean`). Let `J` be the set of the bonds in a box. Given the bonds outside of `J`, the law in `J` is between that with a free and that with a wired boundary: in the language of `Net/RandomCluster.lean` it is the law of a subgroup of spins, and a smaller subgroup makes increasing events more probable. So the free box is the worst case, whatever is outside, uniformly in `L`, `T` and `m`.

**c. From the torus to a free box** (Lean: `LGT.SpaceTime.badProb_le_of_torus`, `Net/SpaceTimeTiles.lean`; for general random clusters `LGT.RandomCluster.sum_mean_cut_le`, `Net/CutBoxes.lean`). Cut the torus into boxes of side `N`. Given the open bonds in the walls between the boxes, each of them is one constraint for the spins and costs at most the factor `q`. So `0 ≤ Σ_e (P^torus(e) - P^cut(e))`, summed over the bonds that are not in walls, is the derivative of the logarithm of a ratio that is at most `q^W`, `W` the number of the open bonds in the walls. Its mean is at most `C V/N`, `V` the number of the cells: a wall between two times has one bond for each site, and one between two sites has in the mean at most `α e^t` open bonds in a unit of time. For `t₀ < t₁` there is a coupling in between where the sum is at most `C V/(N (t₁ - t₀))`, so for local decreasing events of range `n` the mean over all places `z` of `P^cut - P^torus` is at most `C n³/(N (t₁ - t₀))` at `t₁`. With a this gives one cell in the middle of a box where the free box has the bound `ε + C n³/(N (t₁ - t₀))`. A larger free box around the cell has fewer bad chains, and all cells and all large tori are equivalent (`LGT.SpaceTime.badProb_eq`, `LGT.SpaceTime.badProb_eq_of_large`, `Net/BoxTransport.lean`). Quantifiers: `ε`, then `n`, then `N`, then one torus, then all `m ≥ m₀`. The result is about a fixed box, so it holds for all `L`, `T`. (An earlier version compared a free and a wired box. With walls no boundary has to be wired, and its cost is not needed.)

**d. Exponential decay.** Step c is not enough for a Peierls argument with blocks. The box of side `N` is much larger than the chains of length `n` that are controlled in it, `N ≥ C n³/ε`. Bad blocks of side `n` depend on each other up to the distance `N`, and a sum over chains of blocks converges only for `ε < C^{-(N/n)³}`, which c does not give. With blocks of side `N` one needs that no bad chain of length `N/10` begins at any of the `N³` places, and c bounds the expected number of the bad places by `N³ ε + C n³ N²`, which is not small. A bad sheet across the box is not excluded in this way. This is the known question whether the threshold in slabs is the critical point.

*Sharpness for bad chains* (Lean, for general random clusters and systems of cells: `LGT.BadChains.exists_deriv_farBad`, `Net/FreeBadChains.lean`, and `LGT.BadChains.exists_farProb_decay_of_half`, `Net/FreeBadDecay.lean`; for the clusters in space and time `LGT.SpaceTime.badDecays_of_torus`, `Net/SpaceTimeBadDecay.lean`). "There is a bad chain from the centre to the distance `n`" is a monotone event of connection, and the free boundary is the worst one for it. So the argument of H. Duminil-Copin, A. Raoufi and V. Tassion for open connections with a wired boundary applies, with the exploration of the bad chains from a sphere, all bonds of a cell at once. For `u_n = u_n^free` it gives `-∂_t u_n ≥ c (n/Σ_{k<n} u_k) u_n (1 - u_n)`. The time steps do not enter: all odds are proportional to `e^t`, so the derivative of a mean is the sum of its covariances with all bonds, each with the weight one, and the probability that the exploration asks for a bond is that of its cell. A smaller box inside the box of radius `2n` has more bad chains, so the changing boundary does no harm. The result: **if `u_{n₁}(t) ≤ 1/2` at one distance `n₁`, there is `ε₀ > 0`, dependent on `n₁`, such that `u_{n₀}(t) ≤ ε₀` at one distance `n₀` gives `u_n(t + 2δ) ≤ C e^{-cn}` for all `n`**, with `ε₀` independent of `n₀`, and `C`, `c` independent of the system, so of `m`, `L` and `T`. Step c is used twice, for `n₁` and then for `n₀`. Step c gives the hypothesis, with `N ≥ n` and `u_N ≤ P^free(the chain reaches the distance n) ≤ 2ε`. So `u_n^free ≤ e^{-cn}`, uniformly in `m`, at every `b < b_c`.

**e. Separated bad cells** (Lean: `LGT.BadChains.mean_layers_le`, `Net/SeparatedBadCells.lean`). A bad chain that reaches the distance `n` in each of several boxes with the radius `2n` that do not meet has, by b, at most the product of the bounds as its probability. No blocks are needed: a chain of `k` cells contains `k/C(n)` cells that are far from each other.

**f. String tension** (Lean: `LGT.AbelianPotts.hasStringTension_of_badDecays`, `Examples/AbelianStringTension.lean`; for the clusters `LGT.SpaceTime.BadDecays.exists_tension`, `Net/TwistTension.lean`, for every `d ≥ 2`). *In a sector with a twist, b is false*: the twist forbids the clusters that wind around the torus with a nontrivial holonomy, which is a decreasing event, so the free box is not the worst case. Instead one uses the untwisted law. The ratio of the partition functions `Z_γ/Z_1` of all states of the Potts model, with the twist `γ` in space, is the probability in the untwisted law that the twist is compatible with the open bonds. *If it is, in every one of `T/(4n + 2)` separated slabs a cluster of bad cells meets every row of the torus* (`Net/TwistedBadCells.lean`): let `f` be a function on the cells with `f(p) γ = f(q)` along the open bonds. The defect of `f` along the steps from cell to cell is trivial between two good cells, and it is flat, since the bad cells of one square are neighbours. So each cluster of bad cells carries a flat part of its own, and the holonomy of this part is trivial unless the cluster meets every row. The product of the holonomies is that of `γ`, so it is not trivial. Such a cluster has at least the diameter `L/2`, and by e this costs `e^{-cL}` in each slab, given the others. So `Z_γ/Z_1 ≤ (C e^{-cL})^{c' T}` for all `T`, and the lowest energy with a twist is higher by at least `σ L`.

**g. The gap** (Lean: `LGT.AbelianPotts.hasUniqueGroundState_of_badDecays`, `Examples/AbelianGroundState.lean`).

*(1) The free and the wired box agree* (Lean: `LGT.RandomCluster.mean_le_add_of_exploration`, `Net/WiredExploration.lean`, and `LGT.SpaceTime.BadDecays.exists_rejoined_sub_le`, `Net/RejoinedDecay.lean`). Let `J` be a box with the radius `n` around the cell `x` and `A` an increasing event near `x`, or that two vertices near `x` are joined, through the boundary if it is wired. *Then `0 ≤ wired_J(A) - free_J(A) ≤ C n^d e^{-cn}`.* (In Lean the inequality with the probability of a bad chain on the right is proved for increasing events of general random clusters, and the exponential bound for one event, that the two ends of a bond in time are joined by the other open bonds: it has the same probability on all tori up to `C e^{-cM}`. Only this is used in (2).) In the free box reveal the set `S` of the bad cells that are joined to the outside by bad chains, and the cells next to `S`, which are good, but not the bonds in space between such a good cell and a cell further inside. All cells outside count as bad and as part of `S`. Let `g` be a configuration of spins that fits the revealed open bonds, and `f = g` on the revealed good cells and `f = 1` on all others. As in f, the defect of `f` is the product of the part of `S` and the rest, both flat, since no cell that is not revealed is a neighbour of `S`. A box has no holonomy, so the rest is the gradient of a function `h`, and `h` is constant on `S` and the cells next to it. The function `f/h` is constant on each component of the complement of `S` (steps through common faces). So in the component `U` of `x` the spin `g` is constant on the cells next to `S`: the revealed bonds alone join them. The bonds that are not revealed enter the event only through the condition that each pair of a good cell next to `S` and a cell further inside has an open bond in the slab, an increasing event. Hence, given what is revealed, the law of the other bonds in `U` is the one with a wired boundary under an increasing condition, so by positive association the mean of `A` is at least `wired_U(A) ≥ wired_J(A)`. (If these bonds are revealed too, some of them are closed, and the law is not the wired one.) What is left is the probability that `S` comes near `x`.

*(2) From the means to the levels* (Lean: `LGT.SpaceTime.tendsto_siteMean`, `Net/PottsSiteMeans.lean`, and `LGT.SpaceTime.RejoinedAgree.exists_levels`, `Net/OrderedPottsLevels.lean`, for every `d`). Take the Potts model on all spins on the tori `M × kM`, `k = 1, 2, 3`. Without the site term, `Tr e^{-kM(H - Λ)}` is between `q` and `q (1 + q e^{-kMα})^{dM^d}`, `α` the coefficient of the term for the edges: in the expansion each closed edge adds at most one component. Switch on the site term. Its mean is a limit of `(1/q) P(the ends of a time bond are joined without it) + P(they are not)`, a monotone function, so by (1) and b it differs between the times `kM` and `M` by at most `e^{-c'M}`. All smaller site terms have fewer closed bonds in time, so the constants are the same. Then `LGT.TraceSpectrum.exists_levels_of_mean` gives exactly `q` levels, exponentially close, and a gap that does not depend on `M`.

*(3) The invariant functions* (Lean: `LGT.SpaceTime.BadDecays.exists_trace_globalSum_le`, `Net/TimeTwist.lean`, and `LGT.SpaceTime.exists_invariant_level`, `Net/OrderedInvariantLevel.lean`, for every `d ≥ 1`). The traces `Z_g` with a constant change `g` of the spins after the time `M` satisfy `Z_g/Z ≤ M^{d+1} C e^{-cM/2}` for `g ≠ 1`, by f with time as the direction of the twist. So exactly one of the `q` levels is that of an invariant function. With f there is one lowest level among all gauge-invariant states, with a gap above it that does not depend on `L`.

*h. Two static charges* (Lean: `LGT.SpaceTime.BadDecays.exists_charge_tension`, `Net/ChargeTension.lean`, and `LGT.SpaceTime.HasDecay.exists_charge_bound`, `Net/BoundedChargeCost.lean`; for the gauge theory `LGT.AbelianPotts.hasLinearPotential_of_badDecays` and `LGT.AbelianPotts.hasBoundedPotential_of_hasDecay`, `Examples/AbelianStaticCharges.lean`). The states with a charge `ρ` at `x` and `ρ⁻¹` at `y` are dual to the Potts model with a twist on each spatial bond, whose flux is `ρ^{±1}` at the two squares around `x` and `y` and trivial at all others. The ratio of the partition functions with and without the twists is the probability, in the untwisted law, that the open bonds are compatible with them. *For `b < b_c`* the argument of f applies with one change: the defect of `f` has the flux of the twists, and the product of the fluxes of any function of the bonds over all squares of the torus is trivial. So if the twists fit, a cluster of bad cells joins a corner of the square at `x` to one of the square at `y`, in every slab (`LGT.SpaceTime.exists_bad_between`, `Net/ChargedBadCells.lean`). By e this costs `C e^{-c|x - y|}` for each unit of time, so the energy is at least `E₀ + σ' |x - y| - C`, for every nontrivial `ρ`. *For `b > b_c`* the twists fit if there is no open bond in space at the sites near the charges, and no open connection from another site `p` to a distance `ℓ(p)` that is smaller than that to the charges, since in such a ball the twists are a gradient (`LGT.SpaceTime.fitsTwist_of_small`, `Net/SmallClusters.lean`). These conditions, for all `p` and all times, are decreasing events, so by positive association their joint probability is at least the product, `exp(-T Σ_p w(p))` with `w(p) ≤ C e^{-c dist(p, {x, y})}` up to `C e^{-cL}`, and the sum over `p` is bounded. So there is a state with the two charges and an energy of at most `E₀ + C`, for all distances and all large tori. This part needs the decay of the clusters only, so it holds for every nontrivial finite abelian group at every `a < λ b` (`LGT.AbelianPotts.exists_boundedPotential`).

**i. The upper bound for two static charges** (Lean: `LGT.AbelianPotts.exists_charged_energy_le`, `Examples/AbelianStaticCharges.lean`, for every finite abelian group, all `a, b > 0` and every torus). A string along a path of `n` links from `x` to `y` twists `n` bonds of the dual Potts model. The mean of its matrix in the untwisted eigenvector is lower by at most `a` for each of them (`Net/FewLinkTwists.lean`), so there is a state with the two charges and an energy of at most `E₀ + a n`, and `n ≤ 2 r` if `r` is the larger one of the two distances of the coordinates.

**j. The infinite plane for `b < b_c`** (Lean: `LGT.AbelianPotts.hasConfinedPlaneState_of_badDecays`, `Examples/AbelianPlane/ConfinedState.lean`). Given the clusters, the mean of a local operator is a combination of increasing events with coefficients that do not depend on the torus: which points near it are joined off a slit at the time of the operator, and which bonds in the slit are open (`Net/SlitPattern.lean`). For these events the free and the wired box agree as in g, so the means in `e^{-LH}` converge for `L → ∞` (`Net/OrderedLocalLimits.lean`), and they agree with those in the ground state in the limit (`Net/OrderedGibbs.lean`). With `J Σ_v (1 - R_v)` added there is a gap on all states of the torus, and `ManyBody.ConvergesLocally.exists_gapped_limitState` gives one state of the plane with this gap. Not proved: a rate, and that it is the only ground state.

### 4.3 At `b_c` itself

**Status.** Step 1, the mixed-event estimate of step 4, and the comparison of nontrivial twists for step 5 are in Lean for large abelian groups on even tori. The [finite-size proof note](../new-results/finite_group_critical_window.md) gives the precise cutoffs and hypotheses. For step 2, the [thermal crossover note](../new-results/critical_twist_crossover.md) proves the analogous inequalities with the phase probabilities retained, using compatibility with a twist to separate the two phases. For step 3, `LGT.AbelianPotts.CriticalMeans.trace` gives common coefficients for the two derivatives on comparable sizes, with error measured against the full trace. The [normalization note](../new-results/critical_phase_normalization.md) integrates these estimates from the two ends of the interval. `LGT.AbelianPotts.eventually_twoTraces_of_boundaries` proves the implication from `BoundaryData`. All the inputs now follow in Lean. [The final proof](../new-results/critical_spectrum.md) gives the same-coupling spectrum for sufficiently large even sides in `LGT.AbelianPotts.exists_critical_spectrum`. Odd sides and the proposed thermal quantile shift remain outside the proof. The two plane ground states at the end of this section are also in Lean.

*Claim: for `q ≥ q₀` and `b = b_c`, on the `L × L` torus with `L` large, there are exactly `q² + 1` gauge-invariant levels within `e^{-cL}` of each other, two of them without flux and one in each of the other `q² - 1` flux sectors, and a gap above them that does not depend on `L`.* So both phases have their ground states at the same coupling. Pirogov–Sinai theory would be the usual way to such a statement; here the monotonicity of the clusters replaces the expansions.

Notation as in 4.2; `t_c` belongs to `b_c`. `A_o` is the event that no cluster of bad cells has a diameter of at least `M/4`, and `A_d` the event that no open cluster has.

*Two phases of the dual clusters at `b_c`* (Lean: `LGT.AbelianPotts.exists_two_phases`, `Examples/LargeAbelianTwoPhases.lean`). For every finite abelian group with at least `q₀` elements and `a = λ b`, `λ` the end of the topological order, there is a unit of time such that, in the dual clusters, in every box with a **free** boundary a vertex is joined to the distance `n` with at most the probability `C e^{-cn}`, and in every box with a **wired** boundary a chain of bad cells from the middle reaches the distance `n` with at most the probability `C e^{-cn}`. `C` and `c` depend neither on `n` nor on the box. The number `r` of the time steps in a unit of time has to be large, and how large may depend on `n` and on the box; so first `r → ∞` in a given box and then the box may grow. The box lies in a torus of cells with a large side; that its law does not depend on the torus is clear but not stated. The proof is step 1 below; the continuity in the couplings in a fixed box, uniformly in `r`, is `Net/BoxContinuity.lean`, and the passage to `b_c` is `Net/CriticalBoxes.lean`. With the other boundary neither decay is claimed; on paper it is false, see step 1. Not in Lean: that the two boundaries give the two ground states of the plane at the end of this section.

1. *Both phases decay at `t_c`, each with its own boundary.* On the torus a cell belongs to one of the two phases or to a contour, and given cells are all in contours with at most the probability `v^6` for each (`LGT.ContourField.IsTwoPhase`, in Lean, at all couplings and with constants that do not depend on `t`). For `t < t_c` the disordered phase has all of the large torus, so there `P(x is joined to the distance n) ≤ C e^{-cn}` with `C, c` independent of `t < t_c`. The probability in a free box is smaller, and it is a continuous function of `t`. So **at `t_c` open clusters decay in every free box**. In the same way, from `t > t_c`, bad chains decay at `t_c` in every *wired* box. Neither is true with the other boundary: a bound for bad chains with a free boundary at `t_c` would hold also slightly below `t_c`, by d, against the topological order there.
2. *The conditioned means.* Let `f` be an increasing function of the bonds near `x`. On `A_o` there is a surface of good cells around `x` in the ball of radius `M/4`; reveal the bad chains from outside. Given what is revealed, the law inside is the wired one of the domain `U` that is left, by the argument in g (1). All `U` lie in the ball, and `U` contains the ball of radius `M/8` except with the probability `C M^p e^{-cM}`, since bad chains decay in wired domains by 1. So `E[f | A_o] = E_wired[f] + O(M^p e^{-cM})`, with the wired law of the infinite volume, on **every** torus with sides of at least `M`. In the same way `E[f | A_d] = E_free[f] + O(M^p e^{-cM})`.
3. *The two partition functions.* `Z_o` and `Z_d` are the parts of `Z` with `A_o` and with `A_d`. The events do not depend on the couplings, so the derivative of `log Z_o` is a sum of means as in 2. One integrates from `t = ∞` down to `t_c`, where 2 holds with constants that do not depend on `t`. On `M^d × kM` this gives `log Z_o = log q - kM E_o(M) + O(M^p e^{-cM})` for all spins of the dual Potts model, with one number `E_o(M) = e M^d + O(M^p e^{-cM})` for `k = 1, 2, 3`, `e` the energy per site. In the same way, from `t = -∞`, `log Z_d = -kM E_d(M) + O(M^p e^{-cM})` and `E_d(M) = e M^d + O(M^p e^{-cM})`, with the **same** `e`, since the energy per site is continuous at `t_c`.
4. *Nothing else.* If neither `A_o` nor `A_d` holds, contours have a diameter of the order of `M`, so this has at most the probability `C M^p e^{-cM}`. Hence `Z = e^{-kM E} (q + 1 + O(e^{-c'M}))` for `k = 1, 2, 3`, and the power sums give `q + 1` levels and a gap (`LGT.TraceSpectrum.exists_card_eq_of_powerSums`, in Lean).
5. *The sectors.* A constant change `g ≠ 1` of the spins after the time `M` is compatible with the open bonds on `A_d` and not on `A_o`. So the invariant functions have `1 + 1` levels. With a twist in space, `A_o` is excluded and `A_d` allows it: one invariant level for each of the `q² - 1` twists. Together these are `q² + 1`.

*Corrections after the reading.* In 1 the constants for a box of radius `n` hold for `m ≥ m₀(n)`; this is enough, since `L` is fixed before `m → ∞`. In 2 the exploration gives the lower bound only, `E[f | A_o] ≥ wired_J(f) - small` with `J` the ball of radius `M/4`. The upper bound is separate: whatever is outside of the ball of radius `M/8`, the law inside is below the wired one of that ball; and the two wired means differ by a small number, by the same exploration in the wired law of `J`. That `U` contains the ball of radius `M/8` is not circular: on `A_o` the probability of a bad chain from a given cell to the distance `n` is at most that in the wired law of `J`. In 3 one begins with `β = 0` (no site term) for `Z_o` and with `α = 0` for `Z_d`, and moves one coupling only, so the interval is finite and stays on the right side of the critical ratio; each bond in time needs an error with the factor `1/m`. In 4 one needs the comparison of the histories with the clusters on `M^d × kM`, and that `A_o` and `A_d` exclude each other for large `M`.

*The contour bound for step 4.* Taking `L` slabs that are `k` times as long preserves the cubic geometry. The longer-slab estimates are in `LGT.AbelianPotts.exists_two_phases_and_separation`. The Gauss law comparison now uses a uniform lower bound on every gauge-twisted trace, followed by duality. In `LGT.HistoryCells.eventually_mean_le_history` the cost for every nonnegative observable at the same coupling is at most `4 q³`. Separately, `LGT.GroupElement.IsGroundState.physical_of_lt_chargeCost` gives a positive cost of a violation of the Gauss law also at the corner, without a penalty.

*The points to check first.* In 2, given `A_o`, the inner domain is conditioned on having no large bad cluster. One needs to bound the cost of this conditioning in the wired law and to compare the wired and free laws of the domain with a ball in both directions. The mixed-event estimate alone gives no lower bound for either phase weight.

*Two ground states of the infinite plane* (Lean: `LGT.GroupPlane.exists_two_groundStates`, `Examples/LargeGroupPlaneStates.lean`). This needs the corner only and no clusters, so it holds for every finite group of large order, abelian or not. The dynamics of the plane with the coupling `b_c` has two ground states, limits of the ground states of tori for `b ↑ b_c` and for `b ↓ b_c`; in one of them every plaquette is excited with at least the probability `1 - ε`, in the other with at most `ε`, all gauge transformations at the vertices have the mean one, and both states are invariant under the translations of the plane. On a torus the ground state is unique, so all plaquettes have the same mean and the bounds of the slopes apply to each of them. That a limit of ground states with couplings that converge is a ground state is `ManyBody.ConvergesTermwise.exists_isGroundState` (`Net/LimitGroundState.lean`). Not proved: that there are no others, that these are pure, and gaps above them.

## 5. Literature

Searches in December 2026; abstracts and the passages named here were read, not the whole papers.

* Classical Potts models with many colours have a first-order transition: R. Kotecký, S. B. Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract: also Potts gauge models), by reflection positivity; later by Pirogov–Sinai theory.
* *One* space dimension: the quantum random-cluster model of the quantum Potts chain has a discontinuous transition for every `q > 4`, H. Duminil-Copin, J.-H. Li, I. Manolescu, arXiv:1711.02338, theorem `thm:quantum`. Related are the chains with the interaction `-P^{(0)}`, M. Aizenman, B. Nachtergaele, arXiv:cond-mat/9310009, and the dimerization for large `n` by a contour expansion in continuous time, J. E. Björnberg, P. Mühlbacher, B. Nachtergaele, D. Ueltschi, arXiv:2101.11464 (abstract). The last method is the closest to section 4.
* Classical lattice gauge theory: for Potts lattice gauge theory a sharp change from an area to a perimeter law, for more than two colours up to a conjecture on slabs, P. Duncan, B. Schweinhart, arXiv:2308.07534 (first part read); they refer to L. Laanait, A. Messager, J. Ruiz, Commun. Math. Phys. 126, 103 (1989), for four dimensions and many colours. By its title R. Kotecký, L. Laanait, A. Messager, J. Ruiz, *The q-state Potts model in the standard Pirogov–Sinai theory: surface tensions and Wilson loops*, J. Stat. Phys. 58, 199 (1990), is the nearest classical result to 4.2. Neither was read. So the picture of 4.2 for the classical models is probably known for many colours.
* *Two* space dimensions: the searches found no theorem on a first-order transition of the ground state for the quantum Potts model or for a gauge theory with a finite group of large order. This is no evidence that there is none; the method of section 3 is a standard one, and an expert might regard the result as expected.
