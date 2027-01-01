# Chiral order at positive temperature for massless staggered quarks

**Status, 2026-12-26.** Long-range order at low temperature is proved in Lean **for one choice of the signs**: `LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_nonpos`. For `SU(N)`, `N ≥ 3`, `D ≥ 2`, one species of massless quarks and no truncation of the links, `⟨s_x s_y⟩ ≥ 1 - δ` for all `x`, `y` in the Gibbs state on the gauge-invariant states of the torus `(ℤ/L)^D`, if

* `4 ∣ L` and `L ≥ L₀`;
* the hopping amplitudes are `θ (-1)^{x_1 + ⋯ + x_{μ-1}}` with **antiperiodic boundary conditions in all directions**, `0 < θ ≤ x₀ a`;
* all squares have **one real coefficient `β ≤ 0`**, `|β| ≤ K θ`, the sign of the Wilson action;
* `T ≤ j / y₀`, `j = θ²/(a C_F)`.

`x₀`, `y₀`, `L₀` depend on `N`, `D`, `K`, `δ` only. Under the same conditions the first-order transition in a staggered mass at positive temperature is unconditional (`LGT.YangMills.IsQuarkLinkBasis.exists_thermal_firstOrderTransition_of_nonpos`). The parts of the proof are

* the bound (P) of section 4 on the number of bad links (`LGT.YangMills.IsQuarkLinkBasis.exists_exp_badLink_le_torus`);
* the chessboard estimate and the contours on the torus, that is long-range order of `s_x` for every choice of the signs for which the distribution of the occupation numbers is reflection positive (`LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_reflectionPositive`; the blocks there are cubes, not the pairs of section 3);
* reflection positivity of the Gibbs state on the gauge-invariant states, without a truncation of the links, for a finite lattice with a reflection whose squares have the form that is needed (`LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection`, section 6);
* the torus as such a lattice, and with it the statement of 2.5 for the mass zero, at every temperature and coupling (`LGT.YangMills.IsGaugeGibbs.isTorusReflectionPositive`).

Not in Lean: tori with different lengths, a staggered mass, and periodic boundary conditions for even `N`. The text of sections 1 to 5 is the paper argument from before these proofs. Nothing is proved for `β > 0` or for other products of the signs of `t` around squares, and nothing on the continuum limit.

**Correction (2026-12-26).** The first version of section 4 used the Golden–Thompson inequality in the wrong direction. It says `tr e^{A+B} ≤ tr (e^A e^B)`, so `tr (e^{-βH} e^{sN}) ≤ tr e^{-βH + sN}` does not follow, and the bound `q → 0` as `βJ → ∞` at fixed `a` had no proof. The error was in the proposal, was repeated here, and was found in the parallel work on step 4. That step has been replaced by (P), in which `q` is small because `θ/a` is small.

## 1. Claim

`SU(N)`, `N ≥ 3`, one massless staggered flavour, `D ≥ 2`, no cutoff of the links,

`H = a Σ_e E_e² + Σ_e t_e (ψ†_x U_e ψ_y + h.c.) + Σ_p β_p (tr U_p + h.c.)`, `|t_e| = θ`, `-K θ ≤ β_p = β ≤ 0`, `J = N θ²/(a C_F)`,

on a torus with **all lengths divisible by four** and the boundary conditions of 2.3: antiperiodic for odd `N`, periodic or antiperiodic for even `N`. Let `s_x = (-1)^x (2 n_x/N - 1)`. Let the torus not be too elongated: `V ≤ e^{c₁ L_min}`, `L_min` the shortest length. For `a ≥ a₀ θ` and `1/T ≥ b₀/J` the Gibbs state on the gauge-invariant states satisfies `⟨s_x s_y⟩ ≥ c₀ > 0` for all `x`, `y`, with `a₀`, `b₀`, `c₀`, `c₁` that depend on `N`, `D` and `K` only.

*The condition on the shape cannot be left out.* On a torus `L_1 × L_2` with fixed `L_2` and `L_1 → ∞` the system is one-dimensional and no order is to be expected at `T > 0`. "For all `x`, `y`, uniformly in the volume" is meant for tori with comparable lengths.

**Verdict on the proposed argument.** Steps 1 to 3 work with these changes; step 4 had to be replaced:

1. The reflection exchanges particles and holes, so a full vertex has to be gauge invariant: the matrices need determinant one, or the odd sites a background charge. "Every compact matrix group" is false as stated (2.2).
2. The boundary signs are a real restriction for odd `N` (2.3).
3. The chessboard estimate for single vertices gives nothing for walls between two equal vertices, since each value `s_x = ±1` alone has probability close to 1/2. One needs blocks of two vertices, and lengths divisible by four (3).
4. The event repeated over the lattice has at least `V/2` bad links, and not more in the worst case (3.2).
5. The torus must not be too elongated (above).

## 2. Reflection positivity

### 2.1 The reflection

Transform `ψ_x → i^{|x|} ψ_x`, `|x| = x_1 + ⋯ + x_D`. The hopping amplitudes `(-1)^{x_1 + ⋯ + x_{μ-1}} θ` become `iθ (-1)^{x_1 + ⋯ + x_{μ-1}}`. Let the plane cut the links between `x_1 = 0` and `x_1 = 1`, and let `x ↦ x'` be the reflection. The map `Θ` is antilinear and multiplicative on the operators of the left half, with

`Θ(ψ†_{x,a}) = ψ_{x',a}`, `Θ(ψ_{x,a}) = ψ†_{x',a}`, `Θ(f(U_e)) = f̄(U_{e'})`.

*Links in one half.* `Θ(τ ψ†_x U ψ_y + h.c.) = -τ ψ†_{x'} U ψ_{y'} + h.c.` So links parallel to the plane need `τ_{e'} = -τ_e`: this holds, because their sign contains `(-1)^{x_1}`, which changes under `x_1 → 1 - x_1`. A link in the direction 1 is also reversed, and needs `τ_{e'} = -τ̄_e`, which holds for `τ = iθ`. For a plane in the direction `ν > 1` use `Θ(ψ†_x) = (-1)^{x_1 + ⋯ + x_{ν-1}} ψ_{x'}`; the same check goes through. This is the flux `π` per plaquette of Lieb, arXiv:cond-mat/9410025.

*Mass.* `Θ(n_x) = N - n_{x'}` and `(-1)^{x'} = -(-1)^x`. So `m (-1)^x n_x` goes to `m (-1)^{x'} n_{x'}` plus a constant: a staggered mass is allowed. And `Θ(s_x) = s_{x'}`.

*Cut links.* Put a midpoint on the link, `U = U₁ U₂`. The map `f(U) ↦ f(U₁ U₂)` is an isometry onto the functions invariant at the midpoint, and `E² = E₁² = E₂²` there, so `a E² = (a/2)(E₁² + E₂²)`. With `A_c = Σ_a ψ†_{x,a} (U₁)_{ac}` one has `Θ(A_c) = Σ_b (U₂)_{cb} ψ_{x',b}`, so

`τ ψ†_x U ψ_{x'} + h.c. = τ Σ_c A_c Θ(A_c) - τ̄ Σ_c A_c† Θ(A_c†)`.

For `τ = ± iθ` both terms have the same coefficient. For real `τ` they have opposite signs, and there is no positivity in this form.

*Plaquettes through the plane.* `tr U_p = Σ_{cc'} M_{cc'} Θ(M_{cc'})` with an even operator `M` of the left half, and the same for the adjoint. In `-H` the coefficient is `-β_p`, so `β_p ≤ 0` is needed: this is the sign of the Wilson action.

*Fermionic sign.* `-H = -H_L - Θ(H_L) ± iθ Σ_c A_c Θ(A_c) + Σ_k B_k Θ(B_k)`, `A_c` odd, `B_k` even. In the Jordan–Wigner representation with the left half first, `A Θ(A) = A F ⊗ Ā`, `F` the parity of the left half. **Both signs `±` are allowed, if the sign is the same for all cut links**: a unitary operator on the right half maps `± i A F ⊗ Ā` to `(A F) ⊗ (A F)‾`. This is the theorem in Lean. It is the structure of Jaffe and Pedrocchi, arXiv:1305.1792.

### 2.2 The gauge-invariant trace

The projection onto the gauge-invariant states is the product of the averages over the gauge group at the vertices of the left half, their images, and at the midpoints `∫ dh R(h) Θ(R(h))`. This is a mean of operators `B Θ(B)` with even `B`.

**The condition on the group.** `Θ` maps the gauge transformation `Γ(D(g))` of the quarks at `x` to `det D(g)^{-1} Γ(D(g))` at `x'`. So the Gauss law is reflected to the Gauss law only if `det D = 1`, or if the odd vertices carry the background charge `det^{-1}`, that is the usual staggered Gauss law of `U(1)` and `U(N)`. For `SU(N)` there is no condition.

### 2.3 The second cut and the boundary signs

On a ring the plane has a second intersection, where the left end of a link is in the right half. There the coefficient of `A_c Θ(A_c)` is `-iθ` if it is `+iθ` at the first one. The two have to be equal, so **in the form with `iθ` the fermions have to be antiperiodic**. In the real form this means

* `L ≡ 2 mod 4`: periodic, `L ≡ 0 mod 4`: antiperiodic real amplitudes, in every direction.

A sign on all links through a plane can be moved by a gauge transformation, and commutes with all `n_x`. For even `N` it is absorbed by the center element `-1` of `SU(N)`, so for even `N` there is no condition. For odd `N` it is a twist by the baryon number, and a true condition.

*What this means for `SU(3)`.* The contours need lengths divisible by four (section 3), so the result would be one for antiperiodic real amplitudes on tori with `L ≡ 0 mod 4`. The sign sits on one hyperplane of links in each direction, and a gauge transformation moves it anywhere. So the Hamiltonian near a given region is the usual one, and a limit of these states along `L → ∞` would be a state of the infinite lattice with long-range order for the usual local terms. That it is an equilibrium state (KMS) of the infinite system, and that periodic boundary conditions have the same limit, would have to be proved.

### 2.4 Numerical check

`numerics/reflection_positivity_ring.py`: free fermions on rings with 4 and 6 sites. The matrix `tr(e^{-βH} A_i Θ(A_j))` over all even monomials of the left half is positive for antiperiodic `iθ` (smallest eigenvalues `2.6 · 10⁻³` and `3.0 · 10⁻⁶`, with a staggered mass `1.9 · 10⁻³` and `1.3 · 10⁻⁶`) and not for periodic `iθ` (`-4.6 · 10⁻²`, `-7.4 · 10⁻²`).

`numerics/reflection_positivity_z2_ladder.py`: the `ℤ₂` gauge theory with one colour on a ring of four rungs, 4096 gauge-invariant states, over all functions of the occupations and the electric fields in the left half. With flux `π` for the fermions and `β_p < 0`: positive (`1.4 · 10⁻⁶`, with a mass `6.4 · 10⁻⁷`). With `β_p > 0`, or without the staggering signs: not positive (`-1.0 · 10⁻⁴`). Reversing both gives a unitarily equivalent model, as it must. With the Gauss law without background charge even the symmetry under `Θ` fails; this is the condition of 2.2.

### 2.5 The statement for the torus

This is the target of step 1 for the chessboard estimate. **It is not proved in Lean.** The lattice is the torus `(ℤ/L)^D` with `4 ∣ L` and the squares `μ < ν`, each once.

> **Conditions.** `det D = 1`. Real amplitudes `t(x, μ) = θ (-1)^{x_1 + ⋯ + x_{μ-1}}`, times `-1` for the links with `x_μ = L - 1`, for every direction `μ`. **One real coupling `β ≤ 0` for all squares.** The mass is zero or staggered, `m (-1)^x n_x`.

Let `ϑ` be the reflection `x_i ↦ 2c + 1 - x_i` for a direction `i` and any `c`, which cuts the links in the direction `i` that begin at `x_i = c` and at `x_i = c + L/2`. For a configuration `n` of the occupation numbers let `(ϑn)_x = N - n_{ϑx}`. Then for every complex function `f` of the occupation numbers with `c < x_i ≤ c + L/2`

`E(f(n) f(ϑn)‾) ≥ 0`

in the Gibbs state on the gauge-invariant states. For real `f`, `g` of that half it follows that `E(f(n) g(ϑn)) = E(g(n) f(ϑn))` and `E(f(n) g(ϑn))² ≤ E(f(n) f(ϑn)) E(g(n) g(ϑn))`. The order of the vertices in the Jordan–Wigner representation does not matter, since a change of it multiplies the wave functions by signs.

*The condition on `β` is a restriction of the final theorem.* `β ≤ 0` in `+ β Σ_p (tr U_p + h.c.)` is the sign of the Wilson action. For `β > 0` the argument fails with flux `π`, and in the `ℤ₂` example of 2.4 the positivity is false.

*The signs of `t` are also restricted.* Up to a gauge transformation by signs, the conditions are a product `-1` around every square and around every straight closed line. For even `N` the second one can be dropped by a transformation with the center.

*Numerical check.* `numerics/reflection_positivity_torus.py`, one colour of free fermions on the `4 × 4` torus, two directions with two planes each: positive with these signs for all planes (`4.1 · 10⁻⁶`, with a staggered mass `1.6 · 10⁻⁶`). Not positive with periodic amplitudes (`-1.8 · 10⁻⁴`), nor without the flux `π` (`-7.0 · 10⁻⁵`). If one direction is antiperiodic and the other periodic, exactly the reflections of the first one are positive.

## 3. Chessboard and contours

### 3.1 Blocks

*The defect of the first version.* A link is bad if `(n_x, n_y)` is not `(0, N)` or `(N, 0)`. For the bad pair `(N, N)` one has `s_x = 1`, `s_y = -1`. If the event is written as a product over single vertices, the chessboard estimate bounds it by the probabilities of `s = 1` everywhere and of `s = -1` everywhere, which are both about 1/2. So the link has to stay in one block.

For the links of the direction `μ` that begin at an even `x_μ` take these links as blocks, and in the direction `μ` only the planes between the blocks, in the other directions all planes. These reflections do not cut a block. The antipode of such a plane is one of them only if `L_μ/2` is even. The links that begin at an odd `x_μ` are treated in the same way after a shift. This gives `2D` classes of links, each with `V/2` disjoint blocks, and all lengths have to be divisible by four.

### 3.2 The constant of the repeated events

For a bad pair `(k, l)` let `P_{kl}` be the event that every block has this pair, with the reflections. All `V/2` links in the blocks are bad. The next link in the direction `μ` has the occupations `(l, N - l)`, and the links in the other directions `(k, N - k)` and `(l, N - l)`: they are good if and only if `k`, `l ∈ {0, N}`. So

**at least `c V` links are bad in `P_{kl}`, with `c = 1/2`**, and exactly `V/2` for `(N, N)` and `(0, 0)`. Here `V` is the number of vertices; for the number `D V` of links the same constant is `1/(2D)`. If `k` or `l` is not in `{0, N}`, there are more.

There are `(N + 1)² - 2` bad pairs. The chessboard estimate gives for every set `γ₀` of links in one class

`Prob(all links of γ₀ are bad) ≤ q^{|γ₀|}`, `q = ((N + 1)² - 2) max_{(k,l)} ⟨P_{kl}⟩^{2/V}`.

With (P), `⟨P_{kl}⟩ ≤ e^{-(2 κ c - ε) V} = e^{-(κ - ε) V}`, hence `q ≤ ((N + 1)² - 2) e^{-2(κ - ε)}`.

### 3.3 Contours

All `n_x` commute with each other and with the gauge transformations, so these are probabilities. Let `C` be the set of the vertices that are connected with `x` by good links. On `C` all `s_z` are equal to `s_x`, and `|s_x| = 1` if `C ≠ {x}`. So `s_x s_y = 1` for `y ∈ C`, `y ≠ x`, and

`⟨s_x s_y⟩ ≥ 1 - 2 Prob(y ∉ C)`.

If `y ∉ C`, let `W` be the component of the complement of `C` that contains `y`. The boundary `∂W` consists of bad links, and `W` and its complement are connected. Call two links adjacent if they are in a common plaquette, and take the components of `∂W`. Every component meets every plaquette in an even number of links, so it has a class in `H¹` of the torus modulo two. If a component has the class zero, it is a boundary itself, and is all of `∂W`, since `∂W` is a minimal cut.

* *Small contours*: `∂W` is connected and has `n < L_min` links. It lies in a box that lifts to `ℤ^D`, and encloses `x` or `y`. So it contains one of the first `n` links on a ray from `x` or from `y`. And `n ≥ 2D`.
* *Large contours*: a component with at least `L_min` links. This includes the components with a class different from zero, which have at least `V/L_max ≥ L_min` links. The first link is one of `D V`.

A connected set of `n` links contains at least `n/(2D)` links of one class, so it is bad with probability at most `q^{n/(2D)}`. A link has at most `6(D - 1)` adjacent ones, so there are at most `K^n`, `K = 6 e (D - 1)`, connected sets of `n` links that contain a given one. With `u = K q^{1/(2D)}`

`Prob(y ∉ C) ≤ 2 Σ_{n ≥ 2D} n u^n + D V Σ_{n ≥ L_min} u^n`.

The second term is small for `V ≤ e^{c₁ L_min}`, `c₁ < log(1/u)`, and `L_min` large. For `u ≤ 0.4` the first one is at most `0.40 < 1/2`, for every `D ≥ 2`.

### 3.4 The value of `κ` that is needed

`u ≤ 0.4` holds if

**`κ - ε ≥ (1/2) log((N + 1)² - 2) + D log(15 e (D - 1))`.**

For `D = 2` the contours are closed paths on the dual lattice, with at most `3^{n-1}` for a given first link, and `n` is even for the small ones. Then `(2/3) Σ_{n = 4, 6, …} n v^n < 1/2`, `v = 3 q^{1/4}`, is needed, that is `v < 0.566`, `q < 1.27 · 10⁻³`.

| | `N = 3` | `N = 4` | `N = 5` |
|---|---|---|---|
| `D = 2`, closed paths | 4.7 | 5.0 | 5.1 |
| `D = 2`, formula | 8.8 | 9.0 | 9.2 |
| `D = 3`, formula | 14.6 | 14.8 | 15.0 |

These are the values that `κ - ε` has to exceed, rounded up; they are not optimized. They do not depend on the volume, on `β` or on `a`. So (P) is needed at one fixed `κ(D, N)`, and `x₁(κ, D, N)` and `b₀` are then fixed.

## 4. The input from low temperature

**(P)** *For every `κ`, `ε > 0` there are `x₁(κ, D, N) > 0` and `b₀` such that for `θ ≤ x₁ a` and `βJ ≥ b₀`, on the gauge-invariant states and uniformly in the volume, `⟨P⟩_β ≤ e^{-(2 κ c - ε) V}` for every event `P` in the occupations `n_x` in which at least `c V` links are bad.*

This is a statement of exponential localization, in the sense of Fröhlich and Lieb, and has been proved separately, in the form `LGT.YangMills.IsQuarkLinkBasis.exists_exp_badLink_le_torus`. The bad links are rare because `θ/a` is small, and the temperature only has to be below a fixed multiple of `J`.

`N = 2` is excluded here only, and has to be: the second order is then a Heisenberg antiferromagnet with a continuous symmetry, and there is no order at `T > 0` to be expected for `D = 2`.

The decay of the correlations at high temperature is a separate statement. It is not proved here, so "phase transition" is not claimed.

*Added 2026-12-26.* The decay at high temperature is now proved in Lean, see section 4.1. The conclusion on a phase transition is still not claimed, since the order is not proved.

### 4.1 No order at higher temperature

Written out in `thermal_disorder.md`. There are `ε₀`, `y₀ > 0`, `C`, that depend on `N` and `D` only, such that for `SU(N)`, `N ≥ 2`, massless quarks, even `L`, real `t_e`, `β_p` of any sign with `|t_e|, |β_p| ≤ θ`, and

`θ/ε₀ ≤ T ≤ a/y₀`,

the Gibbs state on the gauge-invariant states satisfies `⟨s_x⟩ = 0` and `|⟨s_x s_y⟩| ≤ C e^{-|x - y|}` for `x ≠ y`, uniformly in the volume (`LGT.YangMills.exists_staggered_correlation_le_torus`). The boundary conditions of 2.3 are included. No reflection positivity is used.

For the signs of 2.5, `4 ∣ L` and `θ/a` below a constant both theorems apply to one Hamiltonian: long-range order for `T ≤ j/y₀'`, uniformly in `L`, and exponential decay for `θ/ε₀ ≤ T ≤ a/y₀`. The behaviour at the temperatures between is not determined. With a staggered mass of any size the connected correlations also decay in this window (`LGT.YangMills.IsLinkBasis.exists_covariance_le_torus_mass`).

## 5. The way to Lean

The states of a link are infinitely many. The restriction to a box of electric energies that is the same on both halves is `p ⊗ p̄`, and it maps `B ⊗ B̄` to `(pBp) ⊗ (pBp)‾`. So the restricted Hamiltonian has the structure of 2 *exactly*, and the theorem is needed for finite matrices only. The limit is the convergence of the Gibbs states of the restricted Hamiltonians, which the library has for thermal networks. Steps, in order:

1. finite matrices, with fermions (done);
2. the isometry `f(U) ↦ f(U₁ U₂)` on the representative functions, with `E²` and the projection at the midpoint (done);
3. the two halves of a lattice with a reflection, the vertices of the left half first in the order, and `H` in the form of 2.1; other orders by the sign of the reordering. The isometry `W` from the states of the lattice to those of the two halves is a product over the sites: the splitting on the cut links, the identity on the left, and on the right the mirror image of a link and the particle-hole transformation at a vertex. Done: the abstract theorem with such a `W`, and the mirror images of a link and of a vertex. Also done: the abstract gluing of two halves with cut sites, with the couplings through the cut, and its hypotheses for one cut link below an energy cutoff. The mirror image of one half with its fermions and links, with the Jordan–Wigner strings, is done. The lattice with cut links in both directions and the hopping terms are done. The terms are put together below the cutoff. The projection onto the gauge-invariant states is done. The reflections of the torus with its squares, amplitudes and an adapted order of the vertices are done;
4. the limit (done);
5. the chessboard estimate in all directions, from the one on a cycle, contours, and (P) (done).

## 6. In Lean

`LGTLean/Net/ReflectionPositivity.lean`:

* `LGT.IsReflectionPositive.exp_add`: `exp (A ⊗ 1 + 1 ⊗ Ā + K)` is a sum of `B ⊗ B̄` if `K` is.
* `LGT.IsReflectionPositive.trace_exp_mul_nonneg`: `tr (e^{-βH} P (B ⊗ B̄)) ≥ 0`.
* `LGT.IsReflectionPositive.trace_exp_fermion_nonneg`: the same with the couplings `± i A_c F ⊗ Ā_c` of odd operators, for even `P` and `B`.

`LGTLean/Realization/SplitLink.lean`, for one link: `LGT.RepFunctions.splitLink` is `f ↦ f(U₁ U₂)` on representative functions, an isometry (`basisInner_splitLink`) onto the functions invariant at the midpoint (`mem_range_splitLink`), with `U = U₁ U₂` (`splitLink_coeff`) and `E² = E₁² = E₂²` (`splitLink_casimir`).

`LGTLean/Realization/MirrorLink.lean`: the mirror image of a link, `f ↦ conj f` or `f(U) ↦ conj f(U⁻¹)` followed by conjugation of the coefficients in the orthonormal basis, is unitary and maps the link variable, the translations and `E²` to the operators with the complex conjugate matrices of the corresponding operators of the left half (`IsMirror.mirrorLink`).

`LGTLean/Realization/MirrorVertex.lean`: the exchange of particles and holes at a vertex, `Θ ψ_a = ± ψ†_a Θ` with either sign, is an isometry and maps the gauge transformation by `D`, `det D = 1`, to the one with the complex conjugate matrix (`mirrorVertex_mul_secondQ`, `conjEnd_secondQ`). This is where the condition on the determinant enters.

`LGTLean/Net/ReflectionTransfer.lean`: `LGT.trace_exp_nonneg_of_intertwines`, reflection positivity with fermions for a system that is embedded in two halves by an isometry `W` with `W W* = Σ Q ⊗ Q̄`.

`LGTLean/Net/GluedHalves.lean`: `LGT.trace_exp_nonneg_of_gluing`, reflection positivity for two parts with the states `X` joined by cut sites, with an exponent of operators of either part, an energy of the cut sites, even couplings `Σ B_α ⊗ Z_{αβ} ⊗ B'_β` and odd ones `± i Σ A_α f ⊗ Z_{αβ} ⊗ A'_β`. The operators `Z_{αβ}` of the cut sites have to be split as `Σ_k z_{αk} ⊗ z̄_{βk}`; products over several cut sites are again split (`LGT.IsSplitBy.pi`).

`LGTLean/Realization/CutLink.lean`: for a link of a compact matrix group, restricted to the states with electric energy at most `r`, the splitting is an isometry `w` without an error of the cutoff (`cutMatrix_conjTranspose_mul_self`), the restricted link variables are split (`isSplitBy_linkU`), `E²` acts on either half, and `w w* = Σ Q ⊗ Q̄` (`exists_cutMatrix_mul_conjTranspose`).

`LGTLean/Realization/MirrorFermions.lean`: for the fermions of the vertices of one half, ordered by a rank, the product `Θ` of the exchanges of particles and holes satisfies `Θ ψ_{v,a} = ψ†_{v,a} Θ` with one sign for all vertices (`mirrorVertices_mul_c`), also for odd `N`, where the strings contribute signs.

`LGTLean/Realization/MirrorHalf.lean`: the mirror image of one half of a lattice below the energy cutoff is unitary (`mirrorHalf_conjTranspose_mul_self`). The relation `B̄ M = M B'` (`LGT.IsReflected`) is compatible with sums and products, and holds for `ψ`, `ψ†`, the link variables, `E²` and the gauge transformations of determinant one, also for reversed links.

`LGTLean/Reduction/ThermalCutoffLimit.lean`: `LGT.IsThermalFamily.nonneg_of_cutoffs`, the limit of the cutoff in general form. If `tr (P_A e^{-β H_A} O_A) ≥ 0` for the matrices of `H` and `O` between finite sets `A` of basis states that contain any given finite set, then `tr (ρ O) ≥ 0` for the Gibbs state `ρ` of the untruncated `H`.

`LGTLean/Models/YangMills/BoxSites.lean`: the matrices of the hopping terms and of the Wilson lines of the library's lattice Hamiltonian between the states below the cutoff, as products over the sites (`siteBox_fermionHopping_forward`, `siteBox_wilsonLine`).

`LGTLean/Realization/CutLinkDirection.lean`, `LGTLean/Realization/MirrorPhase.lean`: cut links that run from right to left, as at the second cut of a torus, and phases `ζ_v` in the reflection, `ψ†_v ↦ ζ_v ψ_v`. With `ζ_v = ± i` real amplitudes are covered without a gauge transformation of the Hamiltonian.

`LGTLean/Models/YangMills/ReflectedLattice.lean`: a finite lattice with a reflection that cuts links in either direction (`LGT.YangMills.LatticeReflection`), the matrices on the configurations as matrices on the left half, the cut links and the right half, the hopping terms in this form, and the mirror image of a hopping term (`isReflected_hopBox`): the amplitudes have to satisfy `t_{e'} = -ζ̄_x ζ_y t_e`, and `t_{e'} = -ζ_x ζ̄_y t̄_e` if the link is reversed.

`LGTLean/Models/YangMills/ReflectedTrace.lean`: `LGT.YangMills.LatticeReflection.trace_exp_nonneg`, **reflection positivity of the lattice gauge theory with fermions below an energy cutoff**, for every compact matrix group with an orthonormal eigenbasis of `E²`, on a finite lattice with a reflection that cuts links in both directions, with real or complex amplitudes that satisfy the conditions of 2.1, one sign for all cut links, and `β ≤ 0`. The form of the squares in the two halves (`W = W_L + W_R +` squares through two cut links, in both orientations) and of the projection onto the gauge-invariant states (`Σ P ⊗ P̄`) are hypotheses of this theorem. `det D = 1` is not needed there; it enters in the hypothesis on the projection. A mass is not included.

`LGTLean/Models/YangMills/ReflectedGauge.lean`: `LGT.YangMills.LatticeReflection.exists_gaugeProjection`, for a gauge group with matrices of determinant one the projection onto the gauge-invariant states below the cutoff is `P_L ⊗ P̄_L` with an even projection `P_L` of the left half. The general statements are in `Net/GroupProjection.lean` (the projection onto the vectors fixed by a group of unitary matrices is a finite combination of the group elements) and `Net/ReflectionProjection.lean`.

`LGTLean/Examples/ReflectedGibbs.lean`: `LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection`, **reflection positivity of the Gibbs state on the gauge-invariant states, without a truncation of the links**, for functions of the occupied modes of the left half, on every finite lattice with a reflection. One species of massless fermions, `det D = 1`, `β ≤ 0`, the conditions of 2.1 on the amplitudes. That the squares have the required form is a hypothesis (`HasReflectedSquares`).

`LGTLean/Models/YangMills/ReflectedSquares.lean`: the mirror images of squares, and the squares through the cut in the required form.

`LGTLean/Models/YangMills/TorusHalves.lean`: the reflections `x_i ↦ 2c + 1 - x_i` of the torus, `L` even, as reflections of a lattice (`LGT.YangMills.torusReflection`), and the division of the links and squares into those of the left half, their mirror images and the cut ones (`cellEquiv`). `LGTLean/Examples/TorusReflectedSquares.lean`: the squares have the required form (`LGT.YangMills.hasReflectedSquares_torus`).

`LGTLean/Models/YangMills/TorusStaggeredSigns.lean`: the staggered amplitudes with antiperiodic boundary conditions (`LGT.YangMills.staggeredHopping`) satisfy the conditions of 2.1 for every reflection of the torus, with the phases `ζ_x = i ε_x`, `ε_x = (-1)^{x_1 + ⋯ + x_{i-1} + k} a(k) a(L - 1 - k)`, `x_i = c + 1 + k`, where `a(k) = ±1` changes the sign at the coordinate `0`. `4 ∣ L` is needed for the cut at `x_i = c + L/2` only.

`LGTLean/Examples/TorusReflectionPositivity.lean`: the change of the order of the vertices, the statement of 2.5 without a mass (`LGT.YangMills.IsGaugeGibbs.isTorusReflectionPositive`), and long-range order (`LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_nonpos`).

`LGTLean/Net/Chessboard.lean`: `ReflectionMaximum.chessboard`, `F(f)^{2ℓ} ≤ ∏_x F(f(x), …, f(x))` for a nonnegative reflection positive function of the configurations of finitely many symbols on a cycle of length `2ℓ`. The estimate for the cubes of a torus is `LGT.IsTorusReflectionPositive.sum_cubes_pow_le` in `LGTLean/Net/TorusReflection.lean`.

## 7. Sources

- arXiv:1305.1792v3 (Jaffe, Pedrocchi), `RP_for_Majoranas.tex`, lines 318–323: `0 ≤ Tr(A ϑ(A) e^{-H})` for `A` in the even algebra of one half, for finitely many Majoranas and restricted signs of the couplings; lines 326–331: it fails for odd `A` and for other signs. The couplings of odd operators across the plane have one common sign, of either kind (lines 206–215), as in 2.1. Statement read, proof not.

Checked by their abstracts only:

- arXiv:cond-mat/9410025 (Lieb): flux `π` minimizes the energy at half filling, also at positive temperature.
- arXiv:2209.06031v7 (Goto, Koma): order of staggered fermions with a strong four-fermion interaction in the Hamiltonian formalism, at low positive temperature for dimension at least three, by reflection positivity and the infrared bound. No gauge field.
- Salmhofer and Seiler, Commun. Math. Phys. 139 (1991) 395: Euclidean, strong coupling limit, `U(N)`, dimension at least four.

The papers of Dyson, Lieb and Simon and of Fröhlich and Lieb on spin systems were not opened; they are named for the method only. Two web searches (2026-12-26) found no statement of the claim of section 1 for the Hamiltonian gauge theory with quarks. That is no claim that it is new.
