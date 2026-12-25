# The infinite-mass limit of the orbifold lattice

Written 2026-12-25. Sources: G. Bergner, M. Hanada, E. Mendicelli, arXiv:2506.00755v4; H. Lamm,
arXiv:2603.29091v3.

## 1. The claim

arXiv:2506.00755v4 replaces the spatial links of `SU(N)` lattice gauge theory by complex matrices `Z`
with the flat measure and the mass terms `eq:deltaS_orbifold`.

- Abstract: the Kogut–Susskind Hamiltonian "emerges naturally as the infinite scalar mass limit of
  the orbifold lattice formulation, even at finite lattice spacing".
- Section 3.3 sends `m²` and `m²_U(1)` to infinity in the Euclidean action `eq:4d_lattice-action` and
  obtains "exactly the same path-integral weight and path-integral measure" as for the Wilson
  action. The argument substitutes `W = 1`, `det U = 1`; it has no error estimate.
- Section 4.1: the extrapolations "are performed as expansions in powers of `1/m²`".
- Section 5: "The constraint term that enforces `det U = 1` may prove less critical than previously
  thought, at least for pure Yang-Mills theory".

arXiv:2603.29091v3 asks how the departure from `SU(N)` propagates to errors of observables.

A web search on 2026-12-24 found formal derivations and Monte Carlo data, and no proof with a rate. It
was not exhaustive.

## 2. Proved in Lean

All in `LGTLean/Models/Orbifold/`, for the action with the constants of the source, any finite set of
sites with arbitrary shifts (`torusLattice` is the periodic lattice), any number of spatial
directions, any `N ≥ 1`, any real `γ` that does not depend on the masses, and any normalization of the
flat measure. Temporal links are in `SU(N)`, as in the source. Observables are functions of the
spatial and temporal links bounded by `C exp (b ∑ ‖Z_l‖²)`: bounded functions, plaquettes, Polyakov
loops.

| Statement | Declaration |
|---|---|
| **Limit.** For continuous observables the orbifold expectation converges to the Wilson expectation with Haar measure on `SU(N)` as `m² → ∞` and `m²_U(1) → ∞`, independently of each other | `LGT.Orbifold.tendsto_orbifoldMean` |
| **Rate.** For `C²` observables and `m²_U(1) = r m²`, `r > 0` fixed, the error is at most `C / m²` for large `m²` | `LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le` |
| **No determinant term.** For `m²_U(1) = 0` the limit, with error `C / m²`, is the same Wilson action with spatial links in `U(N)` and temporal links in `SU(N)` | `LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMeanUnitary_le` |
| That limit is not the `SU(N)` theory: the mean of `Re det` of a link in units of the scale tends to `0`, and is `1` in the `SU(N)` theory | `LGT.Orbifold.tendsto_orbifoldMean_detObservable`, `LGT.Orbifold.wilsonMean_detObservable`, `LGT.Orbifold.not_tendsto_orbifoldMean_wilsonMean` |
| The orbifold action on unitary links is the Wilson action plus a constant | `LGT.Orbifold.restAction_unitary` |
| **Hamiltonian, one `U(1)` link.** For `-½ Δ + (m²/8) (\|z\|² - 1)²` on `ℂ`, the lowest level of angular momentum `ℓ`, as an infimum of Rayleigh quotients, lies above that of angular momentum `0` by `ℓ²/2 + O(1/m)` | `LGT.Orbifold.OneLink.exists_abs_level_sub_le` |
| **Hamiltonian, ground energy, any `SU(N)`, finite lattice with plaquettes.** The infimum of the orbifold form minus the same infimum without the magnetic terms tends to the infimum of the Kogut–Susskind form, at a fixed ratio of the masses | `LGT.Orbifold.tendsto_orbifold_groundEnergy`; for any continuous potential `S ≥ 0`, `LGT.Orbifold.tendsto_groundEnergy_sub` |
| **The same with the Gauss law of `SU(N)`.** All infima over gauge-invariant functions; the shifts of the lattice commute | `LGT.Orbifold.tendsto_orbifold_gaugeGroundEnergy`; on any finite oriented graph with a gauge-invariant potential, `LGT.Orbifold.tendsto_gaugeGroundEnergy_sub` |
| **Hamiltonian, every level, `SU(N)` with `N ≥ 2`, finite lattice with plaquettes.** For every `k`, the `k`-th min-max value of the orbifold form minus the ground energy of the scalars tends to the `k`-th min-max value of the Kogut–Susskind form, at a fixed ratio of the masses | `LGT.Orbifold.tendsto_orbifold_level`; for any continuous potential `S ≥ 0`, `LGT.Orbifold.tendsto_orbifoldLevel_sub` |
| **Every level with the Gauss law of `SU(N)`.** The same with min-max values over gauge-invariant functions on both sides, `N ≥ 2` | `LGT.Orbifold.tendsto_orbifold_gaugeLevel`; on any finite oriented graph for which the Kogut–Susskind side has a trial space, `LGT.Orbifold.tendsto_gaugeOrbifoldLevel_sub` |
| The excitation energies converge (without the Gauss law) | `LGT.Orbifold.tendsto_orbifoldLevel_excitation` |
| The Gauss law does not change either infimum | `LGT.Orbifold.gaugeGroundEnergy_eq`, `LGT.Orbifold.gaugeKogutSusskindEnergy_eq` |

So the claim of Section 3.3 holds, and so does the power assumed in Section 4.1, for fixed ratio of the
masses. The limit with `m²_U(1) = 0` is a gauge theory of `SU(N)`, not of `U(N)`: the phases of the
spatial links are dynamical but have no Gauss law, since the temporal links have determinant one.

The constant `C` is not explicit. It depends on the observable, the lattice, the spacings, the
coupling and `r`. **Nothing here is uniform in the volume or in the lattice spacing**, so the
cost estimates of arXiv:2603.29091 are neither confirmed nor refuted.

### The proof

The polar decomposition is not used as a change of variables.

- *Rate* (`Net/LaplaceZeroSet.lean`). Let `V ≥ 0` vanish on an orbit of a compact group. Averaging
  over the group reduces the claim to functions that vanish there, up to a derivative
  `Df(x)[Q(x)]` along the displacement `Q(x)` from the orbit and an error of order `V`. For the link
  potential `Q` is recovered from the derivative of `V`, for instance
  `½ (Z Z† - 1) Z = ∇V / 8` for `V = ‖Z Z† - 1‖²`. Integration by parts gives
  `t ⟨DV[X]⟩ = ⟨div X⟩`, so both the first-order term and `⟨V⟩` are `O(1/t)`.
- *Independent masses* (`DeterminantDensity.lean`, `LinkConcentration.lean`, `JointLimit.lean`). The
  crude Laplace estimate fails when one mass is exponentially larger than the other. The determinant
  is linear in a row, which gives a bound uniform in `m²_U(1)`; finitely many unitary matrices cover
  the unitary group, which gives one uniform in `m²`.

- *One `U(1)` link* (`OneLink*.lean`), by variation alone. Lower bound:
  `|∇ψ|² ≥ |∇|ψ||² + ℓ²|ψ|²/|z|²` and `1/|z|² ≥ 1 - (|z|² - 1)`; a term linear in `|z|² - 1` only
  shifts the radius of the circle, which a scaling of `z` undoes. Upper bound: a nearly optimal radial
  function, cut off near the circle and multiplied by `(z/|z|)^ℓ`. The ground-state energy
  itself is never computed, only bounded by `O(m)`.

- *Ground energy* (`Hamiltonian*.lean`, `Diamagnetic.lean`, `GroupTrial.lean`), by variation alone.
  Lower bound: let `f²` be the average of `ψ²` over the group. The gradient of `f` is orthogonal to the
  orbits, so `|∇f|²` is at most the average of `|∇ψ|²` minus the gradient along the group, and the
  latter is the electric energy. Upper bound: a nearly optimal invariant function of the scalars
  times an extension of a trial function on the group whose normal derivative vanishes there. The
  zero-point energy is never computed, only bounded by `O(m)`.

- *Gauss law* (`Symmetrization.lean`, `GaugeInvariant*.lean`). The square root of the average of `ψ²`
  over the gauge group is gauge invariant and has at most the energy of `ψ`, for both forms. So the
  invariant infima equal the unrestricted ones, and the limit follows.

The Euclidean formulation is used only in this directory. The two files `Net/Laplace*.lean` mention
no gauge theory and belong in QICLean or Mathlib.

- *Every level* (`LinkProfile`, `GroundProfile`, `ZeroPointEnergy`, `LocalMeasure`, `Localize`,
  `Levels*.lean`, `Net/Divergence`, `Net/BallPoincare`). The upper bound is that of the ground energy,
  uniformly on the unit sphere of a trial space. The lower bound also needs that an excitation of the
  scalars costs an energy that tends to infinity:
  1. An explicit function `Φ` of `Z Z† - 1` and `Im det Z` solves `½ |∇Φ|² = V` near the group up to
     third order, so `exp (-t Φ)` is the ground state of `-½ Δ + t² V` to leading order and its energy
     is `t e₀ + o(t)`. Both bounds are proved.
  2. If the energy of `ψ` exceeds the ground energy by a bounded amount, then
     `∫ |∇ψ + t ψ ∇Φ|² = o(t) ‖ψ‖²`.
  3. Let `a(u)` be the component of `ψ` along `exp (-t Φ)` in a ball of radius of order `t^(-1/2)`
     around `u`. The Poincaré inequality on the ball costs a factor `O(1/t)`, so by step 2 the norm of
     `a` is almost that of `ψ`. The Haar measure of small balls enters only through a doubling bound.
  4. By the inequality of Cauchy and Schwarz the electric energy of `a` is at most the energy of `ψ`
     along the group, which is at most its energy above the ground energy. The map from `ψ` to `a` is
     linear, so trial spaces go to trial spaces.

  No tubular coordinates and no spectral theorem are used.

- *Every level with the Gauss law* (`GaugeInvariantLevels.lean`). Both maps, from functions of the
  complex links to functions on the group and back, are equivariant under matrices from both sides,
  so they keep gauge invariance. The powers of a Wilson loop around the lattice give invariant trial
  spaces of every dimension.

### Relation to the theorems on strong constraints

R. Froese and I. Herbst, arXiv:math-ph/9909007v2, Section 4 (`quantum.tex`), was read on 2026-12-25.
For a compact submanifold `Σ` of Euclidean space and `H_λ = -½ Δ + V + (λ⁴/2) ⟨n, A n⟩`, with `n` the
normal displacement, `quantum1` states that the unitary group of `H_λ`, dilated in the normal
directions, approaches that of `H_B + λ² H_O` strongly and uniformly on bounded time intervals: `H_O` is
the normal harmonic oscillator and `H_B` the kinetic energy along `Σ` plus `V` plus a potential `K` made
of the scalar and the mean curvature. `quantum2` averages `H_B` over the normal motion.

- So the mechanism of Section 3 of arXiv:2506.00755 (constraint, decoupled oscillators, intrinsic
  kinetic energy) is a known theorem in general, **and is not new here**.
- The theorems do not apply as stated. They assume that the constraining potential is exactly
  quadratic in the normal displacement and that `V` is a bounded smooth function; the mass terms
  are quartic (and of degree `2N` in the determinant term), the plaquette terms are unbounded, and
  tunnelling away from a tube around `Σ` is left out by replacing the space by the normal bundle.
- They concern the dynamics and state nothing on the lowest energy or on eigenvalues. Strong
  convergence of the dynamics does not by itself give convergence of the lowest energy.
- On paper: `SU(N)^L` acts on itself transitively by isometries of the ambient space, so `K` is constant
  on `SU(N)^L`. This is why subtracting one number, the energy of the scalars, suffices.

What the Lean theorems add is the statement for the energy levels with the potentials of the source,
and the complete proof. The introduction there names further work on the large-`λ` expansion
(Tolar; da Costa; Helffer and Sjöstrand, for the ground state), which was not read.

## 3. On paper, not formalized

- **Plaquettes without the determinant term.** For one plaquette with weight `exp (β Re Tr U)`,
  `⟨Re Tr U⟩ = β ⟨(Re Tr U)²⟩₀ + O(β²)`, and `⟨(Re Tr U)²⟩₀` is `1` for `SU(2)` and `1/2` for `U(2)`:
  the plaquettes differ by a factor `2` at strong coupling. For `N ≥ 3` the two agree to first order.
- **The power 1/m² needs smoothness.** `‖Z Z† - 1‖` is not `C²` on the group, vanishes there, and has
  mean of order `1/m`, by the Gaussian fluctuations normal to the group.
- **The coefficient for one `U(1)` link in the Hamiltonian formulation.** The order `1/m` is proved in
  Lean; formal perturbation theory for the radius gives `⟨|z|⁻²⟩ = 1 + 3/m + O(m⁻²)`, hence
  `E_ℓ - E_0 = (ℓ²/2) (1 + 3/m + O(m⁻²))`.

## 4. Numerical only

Not Monte Carlo: Bessel-function determinants, and a finite-difference radial equation.

One plaquette, `⟨Re Tr U⟩ / N`:

| `β` | `U(2)` | `SU(2)` | `U(3)` | `SU(3)` |
|---|---|---|---|---|
| 0.2 | 0.0500 | 0.0993 | 0.0333 | 0.0350 |
| 1 | 0.2489 | 0.4331 | 0.1667 | 0.2031 |
| 2 | 0.4745 | 0.6581 | 0.3318 | 0.4225 |
| 4 | 0.7330 | 0.8193 | 0.6039 | 0.6777 |
| 8 | 0.8723 | 0.9078 | 0.8092 | 0.8355 |

The difference decreases towards weak coupling, which is compatible with the remark of Section 5 there and
not elsewhere.

One `U(1)` link, `m (E_1 - E_0 - ½)`: 1.666, 1.577, 1.537, 1.518, 1.509 for
`m` = 50, 100, 200, 400, 800, consistent with `3/2`; `E_0 - m/2` tends to about `-0.375`.

## 5. Open

- **The rest of the Hamiltonian statement.** Proved is the limit of every min-max value of the energy
  forms on real functions, with and without the Gauss law, without a rate. Open are the identification of the min-max values with eigenvalues of self-adjoint
  operators; the dynamics; and a rate. Section 3 of the source has `m^(-1/2)` for the width of the
  wave function and states no error of the energies. For one `U(1)` link the energy differences
  converge like `1/m`; the proof for `SU(N)` gives no such rate:
  its error is `C(R) δ + O(1/R)` with `C(R)` exponential in `R`, where `R` is the squared radius of the
  balls in units of `1/t` and `δ` the relative error of the zero-point energy.
- The Euclidean theorem does not imply the Hamiltonian one: its constant is not uniform as
  `a_t → 0`, and the powers differ, `1/m²` against `1/m`.
- A coefficient `γ` tuned with the mass, as `γ_c(m²)` in Section 4.2 of the source. The theorems have `γ` fixed.
- The rate when `m²_U(1) / m²` is not constant.
- Constants explicit in the volume, the spacing and `N`.
