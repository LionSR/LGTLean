# A first-order quantum phase transition for gauge groups of large order: an assessment

**Status.** December 2026. **Section 2 is proved in Lean**, for every finite group. Section 3, a jump of the slope at finite large `q` for abelian groups, is a complete proof **on paper**; no independent reader has checked it, and only its last step, Lemma 3.2, which is independent of the model, is in Lean.

**Result.** *For large `q` the ground-state energy per area is not differentiable at one value of `a/b`, and its slope jumps by nearly its largest possible value.* That both phases with their gaps and degeneracies are stable **up to** the transition is a separate and much larger problem, see section 4.

## 1. The model

`G` is a finite group with `q` elements, on the torus `(ℤ/L)²`:

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`,

`P_e` the projection on zero flux (the uniform state of the link), `Q_p` the projection on trivial holonomy. Two trial states: trivial holonomy everywhere has the energy `2a(1 - 1/q)` per plaquette, with `q²` such states on the torus for `G` abelian; zero flux everywhere has `b(1 - 1/q)`, one state. They cross at `a = b/2`. For abelian `G` the model is dual to the quantum Potts model with `q` colours on the sites of the dual lattice, `a Σ_{⟨ij⟩} (1 - δ_{s_i s_j}) + b Σ_i (1 - |u⟩⟨u|_i)`, `u` the uniform state, restricted to the symmetric sector and summed over twisted boundary conditions. The ordered phase of the Potts model is the confined one.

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

Where the energy is differentiable, `x` is its slope in `a` per plaquette (Hellmann–Feynman; not in Lean, where the statement is on `x` itself). So for a given accuracy `ε` the slope goes from above `2 - ε` to below `ε` in a window of the width `O(b/(ε√q))` about `a = b/2`. **This is a crossover that becomes sharp for `q → ∞`, for abelian and nonabelian groups. It is not a transition at finite `q`**: the slope could still be continuous.

## 3. A jump at finite `q`

**Status of this section: a complete proof on paper for abelian `G`, not read by anyone else, and not in Lean except for Lemma 3.2.** The step where it could fail, the entropy of the interfaces, is 3.4; a reader may start there.

**Theorem 3.1 (paper).** *There are functions `ε(q) → 0`, `q → ∞`, and a number `q₀` such that for every abelian group with `q ≥ q₀` elements and every `b > 0` the limit `e(a) = lim_{L→∞} E₀(L)/L²` exists and is concave in `a`, and there is a number `a_c` with*

`e'(a) ≥ 2 - ε(q)` *for almost all `0 < a < a_c`, and `e'(a) ≤ ε(q)` for almost all `a > a_c`; `|a_c - b/2| ≤ C b/√q`.*

*Here `E₀(L)` is the lowest energy of the gauge-invariant states on the `L × L` torus.* So `e` has a corner at `a_c`: a first-order transition at zero temperature, in the sense of the energy. The proof gives `ε(q) = C (q^{-15/64} log q)^{1/64}`, and `q₀` is astronomically large.

### 3.1 The Potts model

Let `V = (ℤ/L)²`, `N = L²`, and on the functions of `s : V → {1, …, q}`

`H = 2aN + bN - M_a`, `M_a = a Σ_{⟨ij⟩} δ_{s_i s_j} + b Σ_i E_i`,

`E_i` the projection on the constants in `s_i`; all its matrix elements are `1/q`. *For abelian `G` the gauge theory is this model:* the gauge-invariant states are the functions of the fluxes through the links with zero divergence; such a flux is, up to its two winding numbers, the difference of a `Ĝ`-valued spin on the plaquettes. `P_e` becomes `δ` for the two plaquettes at `e`, `Q_p` becomes `E_p`. So the gauge theory is the sum over `q²` twisted boundary conditions of the model on the states that are invariant under the global `Ĝ`. A twist changes at most `2L` terms, each of a norm of at most `a`, so it changes `E₀/L²` by at most `2a/L`. By Perron and Frobenius the lowest state of the untwisted model is invariant. **So the gauge theory and the Potts model on all states have the same `e(a)`.** The limit exists, since for open boxes the lowest energy is additive up to `O(a)` times the length of the cuts. This is the only place where `G` abelian is used, see 3.7.

**Time.** Let `τ = 16 (log q)/b`, `L ∈ 4ℕ`, `L ≥ 8`, `T = Lτ`, `Z(a) = Tr e^{T M_a}`, and `b/4 ≤ a ≤ b`. The time is a circle of the length `T`. By the formula of Feynman and Kac `Z(a)` is a sum over piecewise constant paths `t ↦ s(t)`, and `Z(a)⁻¹` times the weight is a probability `P_a` on the paths, invariant under translations in space and time. Let `ρ` be the law of the spins at the times `nτ`, `n ∈ ℤ/L`: a law on configurations on the torus `(ℤ/L)³`,

`ρ(g) = Z⁻¹ Π_n ⟨g_n| e^{τM_a} |g_{n+1}⟩`.

`|(1/(NT)) log Z(a) - λ_max(M_a)/N| ≤ (log q)/T`, which vanishes for `L → ∞`.

### 3.2 Reflection positivity

*`ρ` is reflection positive for the reflections `x ↦ 2c - x` of each of the three coordinates.* The two planes of the reflection are at `c` and `c + L/2` and consist of vertices.

* *Time.* Given `g` at the two times `c` and `c + L/2`, the two halves are independent, and since `e^{τM_a}` is symmetric they have the same law up to the reflection.
* *Space.* Take the law of the paths. The interaction is between neighbours, and the `E_i` act on single sites. So given the whole paths of the sites in the two planes, the paths in the two halves are independent, with the same law up to the reflection. A function `F` of the grid spins in one half, planes included, has therefore `⟨F · θF̄⟩ = ⟨|⟨F | paths in the planes⟩|²⟩ ≥ 0`.

This is what `LGT.Potts.hasFewMixedCubes` needs. A cube `x + {0,1}³` is *mixed* if among its 12 links there are some with equal and some with different spins at the ends (`LGT.Potts.IsMixedCube`). For each of the 8 classes `σ ∈ {0,1}³` let `A_σ` be the event that all cubes with the corners `2β + σ`, `β ∈ (ℤ/(L/2))³`, are mixed. **To show: `ρ(A_σ) ≤ v^m`, `m = (L/2)³` the number of these cubes, with `v → 0` for `q → ∞`, uniformly in `L` and `a`.** Then the hypothesis of the library holds with `u = v^{1/32}`.

### 3.3 The expansion

Expand `e^{T M_a}` in its two sums. On each link `⟨ij⟩ × [0, T)` there are *bridges* with the rate `a`; at a bridge the two spins are equal. On each line `i × [0, T)` there are *cuts* with the rate `b`; each has a factor `1/q`, and there the spin may change. With `k` the number of the clusters

`Z = Σ ∫ a^{#bridges} b^{#cuts} q^{k - #cuts}`, (3.1)

the integral over the positions; and given bridges and cuts, the clusters have independent uniform colours. A line with `n ≥ 1` cuts is divided into `n` *segments*; a line without a cut is one segment, called *uncut*. A segment is of the type `O` if it has a bridge, and of the type `D` if not. A `D`-segment is a cluster by itself. A cut is *marked* if one of the two segments at it is of the type `O`. Notation:

* `n_O` the number of the `O`-segments that are not uncut, `J` the number of the marked cuts. `J ≤ 2 n_O`.
* `k_D` the number of the uncut `D`-lines, `k_O` the number of the clusters of type `O` that contain an uncut line.
* `|O|`, `|D|` the total lengths, `|O| + |D| = NT`. `ov` the length of the overlaps of `O` with `O` on neighbouring lines, `I` that of `O` with `D`. Since every site has four neighbours, `4|O| = 2 ov + I`.
* `Λ ≤ ov` the length of the overlaps of pairs of neighbouring `O`-segments **in different clusters**.

**(a) The power of `q`.** `k - #cuts` is the sum of `1 - n_c` over the clusters, `n_c` the number of the segments of `c` that are not uncut. For a `D`-segment that is not uncut this is `0`. An `O`-cluster has at least two segments, so if none is uncut, `1 - n_c ≤ -n_c/2`. In all other cases `1 - n_c ≤ 1 - n_c/2`. Hence

`q^{k - #cuts} ≤ q^{k_D + k_O} q^{-n_O/2} ≤ q^{k_D + k_O} q^{-J/4}`. (3.2)

**(b) Many clusters that go around in time are expensive.** *If `k_O ≥ 2`, then `I + 2Λ ≥ 4T k_O`.* Such a cluster `c` contains at each time a set of sites that is not empty and not everything, and this set has at least 4 boundary links in the torus. Each is an overlap of `c` with `D` or with another `O`-cluster. Sum over `c` and integrate; an overlap with `D` is counted once, one of two `O`-clusters at most twice. ∎ Since `aT ≥ (b/4) · 8τ ≥ log q`, in all cases

`q^{k_O} ≤ q e^{aI/4 + aΛ/2}`. (3.3)

**(c) The energy.** The cuts that are not marked are inside of `D`. Integrated over their positions they give at most `e^{b|D|}`, and the bridges at most `e^{a·ov}`. By the identity above

`b|D| + a·ov = b|D| + 2a|O| - aI/2 ≤ max(2a, b) NT - aI/2`. (3.4)

The first term is at most `log Z`, since the largest eigenvalue of `M_a` is at least `max(2a, b) N` (constant configurations; the uniform state).

**(d) The bridges with the factor `e^{aΛ/2}`.** Fix the cuts and the types. The overlap of `O` with `O` on a link consists of intervals `R_1, …, R_r` between consecutive marked cuts on its two lines, and the sum of their number over all links is at most `2N + 4J`. If there is a bridge in `R_j`, the two segments are in the same cluster. So `Λ ≤ Σ_j |R_j| 1{no bridge in R_j}`, and the integral over the bridges of `e^{aΛ/2}` is at most

`Π_j (e^{a|R_j|} + e^{a|R_j|/2}) ≤ 2^{2N + 4J} e^{a·ov}`. (3.5)

*This is the point where the colours of neighbouring `O`-clusters are under control without a sum over the partitions into clusters.*

**(e) Uncut `D`-lines.** For a line of the type `D` everywhere, the sum over its cuts with the factor `q` for no cut is `e^{bT} - 1 + q ≤ 2 e^{bT}`, as `bT ≥ log q`.

### 3.4 Entropy against cost

First without any condition on the configuration, to see the entropy. The types are given by a type for each line without a marked cut, at most `2^N`, and by one of the three types `OO, OD, DO` for each marked cut. So by (3.2)–(3.5) and (e) the sum (3.1) is at most

`q e^{max(2a,b)NT} · 2^N · 2^N · 4^N · Σ_J (3 · 16 · b q^{-1/4})^J (NT)^J/J!` `= 16^N q exp(48 b q^{-1/4} NT) e^{max(2a,b)NT}`, (3.6)

with a factor `e^{-aI/4}` still unused. **All the entropy of the interfaces is in two factors:**

* `exp(48 b q^{-1/4} NT)`: the positions and types of the ends. Since `NT = L³τ = 8mτ`, this is `exp(6144 q^{-1/4} (log q) m)`, at most `e^m` for large `q`. The small power of `q` wins, because the time step `τ` is only of the order `log q`.
* `16^N ≤ 16^m`, as `N = 8m/L ≤ m`: interfaces, once started, are straight lines in time, so there is no entropy per unit of time at all. It is paid at the ends.

And `q ≤ q^{m/64}`, since `m ≥ 64`.

**A mixed cube costs a power of `q`.** Consider a cube of the class, four sites `x + {0,1}²` in the *slab* of times from `nτ` to `(n+1)τ`. For different cubes of the class these sets (four lines times slab) are disjoint. *If the cube is mixed, one of the following occurs in it:*

* **(α)** there is a marked cut on one of the four lines in the slab;
* **(β)** one of its four links has a site of type `O` and one of type `D` during the whole slab;
* **(γ)** one of its four links has both sites in `O`-segments during the whole slab, and no bridge in the slab;
* **(δ₁)** one of the four lines is of type `D` in the whole slab and has no cut in it;
* **(δ₂)** all four lines are of type `D` in the whole slab, and one of the 12 links of the cube joins two *different* `D`-segments with the same colour.

*Proof.* Without (α) the types do not change in the slab. If both types occur, (β). If all are `O`, each site stays in one segment, so the links in time are equal; as the cube is mixed, a link in space has different spins, its two segments are in different clusters, and there is no bridge between them: (γ). If all are `D`, some link has equal spins: either both ends are in the same segment, then it is a link in time and (δ₁), or not, then (δ₂). ∎

Choose for each of the `m` cubes one of these cases, with its line or link: at most `1 + 8 + 4 + 4 + 12 = 29` choices. For a given choice, let `m_α, …` be the numbers of the cubes with each case. We repeat (3.6) with these conditions.

* **(α)** The marked cuts are bounded by Poisson points with the rate `48 b q^{-1/4}` on each line. The probability of a point on four lines in the slab is at most `4τ · 48 b q^{-1/4} = 3072 q^{-1/4} log q`, independently for different cubes.
* **(β)** `I ≥ τ m_β`, so the unused `e^{-aI/4}` is at most `(e^{-aτ/4})^{m_β} ≤ q^{-m_β}`.
* **(γ)** In (3.5) let `g_j` conditions "no bridge in the slab" be in `R_j`, `g_j τ ≤ |R_j|`. The bound becomes `e^{a(|R_j| - g_jτ)} + e^{a|R_j|/2} ≤ 2 e^{a|R_j|} e^{-a g_j τ/2}`. So each such cube costs `e^{-aτ/2} ≤ q^{-2}`.
* **(δ₁)** A slab without a cut on a `D`-line takes `e^{-bτ}` from `e^{b|D|}`. On a line that is `D` everywhere with `g` such slabs the sum in (e) is at most `e^{b(T - gτ)} + q ≤ 2 e^{bT} e^{-bgτ/2}`, as `gτ ≤ T` and `q ≤ e^{bT/2}`. So each costs at most `e^{-bτ/2} = q^{-8}`.
* **(δ₂)** *Equal colours by chance.* The chosen links are the edges of a graph on the `D`-segments, and the probability that all have equal ends is `q^{-r}`, `r` the rank of this graph. It would be `q^{-m_δ₂}` without cycles. Two chosen links in cubes over different squares have different lines. Two in cubes over the same square, in the slabs `n` and `n' = n + 2, n + 4, …`, can have a segment in common only if it covers all slabs between, in particular **all the slabs `n + 1, …` that are between the cubes of the class**. Call such a slab over a square *covered* if a `D`-segment on one of its four lines covers it. Let `g` be the number of the covered slabs. If a slab is not covered, the links before and after it have no segment in common. So over a square the number of the components of the graph is at least the number of the links minus the number of the covered slabs, and `r ≥ m_δ₂ - g`. By (δ₁) every covered slab costs `q^{-8}`; these slabs are different from those of the class. For each slab between there are 5 choices, not covered or one of four lines. So the total factor is at most `q^{-m_δ₂} Π (1 + 4 q · q^{-8}) ≤ q^{-m_δ₂} 5^m`.

**The sum.** Together, and divided by `Z ≥ e^{max(2a,b)NT}`,

`ρ(A_σ) ≤ q^{m/64} 16^m e^m 5^m [3072 q^{-1/4} log q + 8 q^{-1} + 4 q^{-2} + 4 q^{-8} + 12 q^{-1}]^m ≤ v^m`,

`v = C q^{-15/64} log q`, (3.7)

for `L ≥ 8` and `q` so large that `6144 q^{-1/4} log q ≤ 1`, with a number `C`. ∎

*Check.* (3.2) with `J ≤ 2 n_O`, the identity in (c), the number of the intervals in (d) and the inequality (b) were tested on 20000 random configurations of bridges and cuts on the tori with `L = 3, 4`, about 8000 of them with `k_O ≥ 2`, without a violation. This is a test of the counting and not of the integrals.

### 3.5 Two links at any two times

By 3.2, (3.7) and `LGT.Potts.ordered_disordered_le`, for all links `e, e'` in space and all `n, n'`, with `δ_e(t) = 1` if the spins at the ends of `e` are equal at the time `t`,

`P_a(δ_e(nτ) = 1, δ_{e'}(n'τ) = 0) ≤ κ`, `κ = (768 e + 2) v^{1/32}`. (3.8)

*For arbitrary times the same holds with `2κ`.* Let `G(t) = P_a(δ_e(0) = 1, δ_e(t) = 1) = Z⁻¹ Tr(δ_e e^{tM} δ_e e^{(T-t)M})`. In a basis of eigenvectors this is a sum of functions `c e^{tx + (T-t)y}`, `c ≥ 0`. So `G` is convex, and it is symmetric about `T/2`, hence decreasing on `[0, T/2]`. Therefore for `0 ≤ s ≤ τ`

`P_a(δ_e(0) = 1, δ_e(s) = 0) = G(0) - G(s) ≤ G(0) - G(τ) ≤ κ`,

and `P_a(δ_e(0) = 1, δ_{e'}(nτ + s) = 0) ≤ P_a(δ_e(0) = 1, δ_{e'}(nτ) = 0) + P_a(δ_{e'}(nτ) = 1, δ_{e'}(nτ + s) = 0) ≤ 2κ`.

So the finite law `ρ` is enough; no law of paths is needed in the chessboard estimate.

### 3.6 From coexistence to the jump

Let `Y = (1/(2NT)) Σ_e ∫ δ_e(t) dt ∈ [0, 1]`. By 3.5, `⟨Y(1 - Y)⟩_a ≤ 2κ`. Let `g_L(a) = (1/(NT)) log Z(a)`, `g_L → g`, `g(a) = 2a + b - e(a)`.

**Lemma 3.2 (Lean: `LGT.PressureJump.exists_jump`, `Net/PressureJump.lean`).** *Let `ν_n` be finite measures on `[0, 1]`, `V_n → ∞`, `Z_n(a) = ∫ e^{aV_n y} dν_n(y)`, and let `V_n⁻¹ log Z_n(a) → f(a)` for all `a` in an interval `(A, B)`. Let `0 < η < 1/2`, and for every such `a` let `⟨y(1 - y)⟩ ≤ η²/2` in the law `Z_n(a)⁻¹ e^{aV_n y} ν_n`, for large `n`. Then there is `c ∈ [A, B]` such that all slopes `(f(y) - f(x))/(y - x)` with `x < y < c` are at most `η`, and all with `c < x < y` are at least `1 - η`.*

*Proof.* `y(1 - y) ≥ η/2` for `η ≤ y ≤ 1 - η`, so at every `a` the law gives at least the weight `1/4` to `y ≥ 1 - η` or to `y ≤ η`. One of the two happens for infinitely many `n`. In the first case `Z_n(a + δ) ≥ e^{δV_n(1 - η)} Z_n(a)/4` for these `n`, so `f(a + δ) - f(a) ≥ (1 - η) δ` for all `δ > 0`: call `a` *up*. In the second case `f(a) - f(a - δ) ≤ ηδ` in the same way. Since `η < 1 - η`, all points after a point that is up are up. Let `c` be the infimum of these. ∎

Neither convexity nor differentiability is needed. In the application `V = 2NT`, `ν` is the image under `Y` of the path measure at `a = 0`, since `∫ Σ_e δ_e(t) dt = 2NT Y`, and `f = g/2`. By 3.5 the hypothesis holds with `η = √(4κ)`, for `b/4 < a < b`. So the slopes of `g` are at most `2η` before a point `a_c ∈ [b/4, b]`, and at least `2(1 - η)` after it.

*The place of `a_c`.* By the same proof as in section 2, `max(2a, b) ≤ λ_max(M_a)/N ≤ max(2a, b) + √(2ab/q)`, so also `max(2a,b) ≤ g(a) ≤ max(2a,b) + √(2ab/q)`. The convex function `g` has therefore slopes of at most `(g(b/2) - g(a))/(b/2 - a) ≤ (b/√q)/(b/2 - a)` before `a < b/2`, and of at least `2 - (b/√q)/(a - b/2)` after `a > b/2`. This excludes that `a_c` is an end of the interval, extends the statement on the slopes to all `a > 0`, and gives `|a_c - b/2| ≤ C b/√q`. Since `e' = 2 - g'`, Theorem 3.1 follows with `ε = 2η`. ∎

### 3.7 Two questions

**What needs `G` abelian?** Only the duality in 3.1. Sections 3.2 to 3.6 are about the Potts model with `q` colours, for every integer `q`. For a nonabelian group the same expansion can be made in the gauge theory itself, with the projections `P_e` and `Q_p` as points in time. In place of `q^{k}` there is the number of the configurations of the links in space and time that satisfy the conditions, which is a number of homomorphisms from the fundamental group of a two-dimensional complex to `G`. For abelian `G` it depends on the homology only, and (3.2) is a statement on a rank. For nonabelian `G` linked and knotted clusters count more, and I have no bound to replace (a). The rest (energy, ends, reflection positivity, the last step 3.6) does not seem to depend on `G`. *So for nonabelian groups section 2 is proved, and the jump is open here.*

**Can one take first `L → ∞` at a fixed temperature and then `T → 0`?** In principle yes, but it is not easier. The estimate (3.7) holds on `(ℤ/L)² × ℤ/L₀` with `T = L₀τ` for every `L₀ ∈ 4ℕ`, `L₀ ≥ 8`, uniformly: `T` is used only in `aT ≥ log q`, `bT ≥ 2 log q`, `N ≤ m` and `q ≤ q^{m/64}`. But the chessboard estimate and Peierls' argument are in the library on the torus with equal sides; for fixed `L₀` the argument in planes has to be changed, since in a plane `L × L₀` a pair of short walls around the time costs only `v^{O(L₀)}`, with an entropy `O(L)`. (In the planes in space and for two points on one line in time this does not happen, so it can be repaired.) It would give more: a first-order transition at every temperature below a value of the order `b/log q`, with slopes near `0` and `2` uniformly, and the limit `T → 0` of a family of such convex functions has the same property. For the ground state alone `T = Lτ` is shorter, since the two limits are one.

### 3.8 What has to be built in Lean

1. The duality in 3.1 for the energy per area, or first the theorem for the Potts model alone.
2. The expansion (3.1). *In discrete time:* `(1 + Δa δ)` on links and `(1 + Δb E)` on sites with `Δ = τ/r`, `r → ∞`, so that all sums are finite; (3.2)–(3.7) are finite inequalities with constants that do not depend on `r`, and `ρ` is the limit by the product formula. Every `R_j` and every slab consists of steps, and `(1 + Δa)^{|R_j|/Δ} ≤ e^{a|R_j|}` goes in the right direction. For `Z` from below use the trial states for the exact operator.
3. Reflection positivity 3.2 of the marginal: the present `LGT.IsReflectedLaw` is shown for product kernels; here it is the conditional independence of two halves.
4. 3.5 and the place of `a_c`: short. Lemma 3.2 is done.

## 4. What this does not give

* The `q²` levels with exponentially small distances for all `a < a_c`, one gapped ground state for all `a > a_c`, and both at `a_c`. Away from the transition by a fixed amount an expansion should do; up to it one needs the theory of Pirogov and Sinai, with metastable free energies, in continuous time. The theorem of C. Borgs, R. Kotecký and D. Ueltschi (Commun. Math. Phys. 181 (1996), abstract read) is of this type, for small quantum perturbations of a classical Hamiltonian. `P_e` and `Q_p` do not commute, but `‖P_e Q_p‖ = q^{-1/2}`, so the two families are nearly orthogonal, and a version of that theory should apply. I did not find it stated for this model.
* The rate at which `a_c(L)` converges, `q₀` of a realistic size, the jump for nonabelian groups (3.7).

## 5. Literature

Searches in December 2026; abstracts and the passages named here were read, not the whole papers.

* Classical Potts models with many colours have a first-order transition: R. Kotecký, S. B. Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract: also Potts gauge models), by reflection positivity; later by Pirogov–Sinai theory.
* *One* space dimension: the quantum random-cluster model of the quantum Potts chain has a discontinuous transition for every `q > 4`, H. Duminil-Copin, J.-H. Li, I. Manolescu, arXiv:1711.02338, theorem `thm:quantum`. Related are the chains with the interaction `-P^{(0)}`, M. Aizenman, B. Nachtergaele, arXiv:cond-mat/9310009, and the dimerization for large `n` by a contour expansion in continuous time, J. E. Björnberg, P. Mühlbacher, B. Nachtergaele, D. Ueltschi, arXiv:2101.11464 (abstract). The last method is the closest to section 4.
* *Two* space dimensions: the searches found no theorem on a first-order transition of the ground state for the quantum Potts model or for a gauge theory with a finite group of large order. This is no evidence that there is none; the method of section 3 is a standard one, and an expert might regard the result as expected.
