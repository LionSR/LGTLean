# The sign of the one-loop torelon splitting

Source: arXiv:2612.00849, *Glueball bound state and mass gap at weak coupling in SU(2) lattice gauge
theory on `ℝ² × T²` with 't Hooft flux*. The labels below are those of its TeX source.

## The claim

> The intervals in Table `tab:polsplit` decrease with N over the evaluated sizes and the last two are
> close to 0.054. Motivated by this numerical pattern, we conjecture that Δ_N^(1) > 0 (N ≥ 2).

This is equation `conj:polsign`. The source verifies the sign by interval arithmetic for
`N = 2, 3, 4, 6, 8, 12, 16`.

## The definition

`Δ_N^(1) = lim_{g_0 → 0} L (m_V - m_S) / g_0²`, with the masses of the vector and the scalar torelon.
Lemma `lem:polmatch` of the source proves

`Δ_N^(1) = N / (2 sinh ω_0) [Σ_22(p) - Σ_33(p)]`, `p = (i ω_0, 0, 0, π/N)`,
`ω_0 = 2 arsinh (sin (π/(2N)))`,

where `Σ` is the coefficient of `g_0²` in the inverse link propagator of the color 1 in Feynman gauge.
Appendix `app:polintegrals` gives it as a sum of five terms: with `q' = -p - q` and
`D(q) = ∑_μ 4 sin² (q_μ/2)`,

- gluon tadpole `(1/2) ∑_i ∫_q ∑_μ V⁽⁴⁾(p, -p, q, -q) / D(q)`;
- gluon bubble `-(1/2) ∑_{(i,j) = (2,3),(3,2)} ∫_q ∑_{μν} V⁽³⁾(p, q, q') V⁽³⁾(-p, -q, -q') / (D(q) D(q'))`;
- ghost bubble `-∑_{i = 2,3} ∫_q sin q_λ sin q'_λ / (D(q) D(q'))`;
- ghost tadpole `(1/6) ∑_{i = 2,3} ∫_q 4 sin² (q_λ/2) / D(q)`;
- Haar measure `1/6`.

`∫_q` averages over the `N²` compact momenta `(q₃, q₄)`, shifted by `(0, 1/2)`, `(1/2, 1/2)`,
`(1/2, 0)` units of `2π/N` for the colors `1, 2, 3`, and over `(q₁, q₂) ∈ [-π, π]²`. In the terms with
two propagators the contour is `Im q₁ = -ω_0/2`.

## Result

`Δ_N^(1)`, given by the formula of the lemma, is real and positive for every `N ≥ 2`
(`LGT.Torelon.splitting_pos`). No finite computation in `N` and no asymptotic estimate is used.

With Lemma `lem:polmatch` of the source, which is not formalized here, this is the conjecture: at
every fixed `N ≥ 2` and sufficiently weak coupling the scalar torelon is lighter than the vector one.

## Proof

Write `s = sin² (π/(2N))`, `A = √(1+s) = cosh (ω_0/2)`, `B = √(1-s) = cos (π/(2N))`,
`u = cos q₂ - cos q₃`.

1. *Numerators.* The differences of the numerators between the link directions 2 and 3 are Laurent
   polynomials in the phases. On shell `cos p₁ + cos p₄ = cosh ω_0 + cos (π/N) = 2`, and they are
   - `0` for the terms with one propagator and the color 1,
   - `(5/2) u` for those with the colors 2 and 3,
   - `u [5 (cos q₂ + cos q₃) - 4 + (4A³ - 3A) cos θ + (4B³ - 3B) cos φ]` for each bubble, with
     `q₁ = θ - i ω_0/2` and `φ = q₄ + π/(2N)`.
2. *One integral.* The integral of `1/D` over `q₁` does not change when the contour is moved to
   `Im q₁ = ∓ ω_0/2`. The reflection `(q₁, q₂, q₄) ↦ (-q₁, -q₂, -π/N - q₄)` turns the momenta of the
   color 3 into those of the color 2 and exchanges the two propagators `D, D'`. Because
   `D + D' = 16 - 4 (cos q₂ + cos q₃) - 4A cos θ - 4B cos φ`, all terms add up to `8 u W / (D D')` with

   `W = 4 - A (1-s) cos θ - B (1+s) cos φ`.

3. *Laplace representation.* `1/(D D') = ∫∫ e^{-t₁ D - t₂ D'} dt₁ dt₂` over `t₁, t₂ > 0`; on the
   contour both denominators have real part at least `3s`. For fixed `t₁, t₂` with `t = t₁ + t₂` the
   integrand factorizes.
   - The factor of `q₂, q₃` is `P(x) = ∑_{q₃} ∫ (cos q₂ - cos q₃) e^{x (cos q₂ + cos q₃)} dq₂` at
     `x = 2t`. Here
     `(x P)' = (∫ e^{x cos q} dq) ∑_{q₃} (x sin² q₃ - cos q₃) e^{x cos q₃}`, so `P > 0` if the last
     sum is positive. For `3x ≥ N²` every summand is. For `3x < N²` the sum is
     `(2N³/x) ∑_{m ≥ 1} (-1)^{m-1} m² I_{mN}(x)`, and the terms decrease by bounds on `I_{ν+1}/I_ν`.
   - The factor of `θ, q₄` is a sum over `q₄` of positive exponentials times
     `2π (c I_0(2ρ) - (1 - s²) (t/ρ) I_1(2ρ))` with `c = 4 - B (1+s) cos φ ≥ 3 - s` and `ρ ≥ t`. It
     is positive because `I_1 < I_0`.

So the integrand of the `t`-integral is positive.

## Declarations

All in `LGTLean/Models/Torelon/`, namespace `LGT.Torelon`.

| File | Content |
|------|---------|
| `WilsonVertices.lean` | `vertex`, `tadpoleNum`, `bubbleNum`: the vertices and numerators computed from the plaquette; `eval_tadpoleNum_sub_*`, `eval_bubbleNum_sub_*`: step 1, checked in the kernel |
| `BesselSeries.lean` | `bessel k α = I_k(2α)` as a series, the recurrence and the quotient bounds |
| `GridAverage.lean` | `gridSum_pos`: the sign of the alternating Bessel series |
| `MomentumFactor.lean` | `momentumFactor_pos`: `P_N(x) > 0` |
| `TemporalIntegral.lean` | `integral_exp_circle`: the integral over `θ` as a Bessel function |
| `LoopIntegral.lean` | `loopIntegral`, `exists_loopIntegral_eq`: step 3 |
| `Splitting.lean` | `selfEnergy`, `splitting`: the definition; `splitting_eq`: step 2; `splitting_pos`: the theorem |

`splitting_pos` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is not formalized

- Lemma `lem:polmatch`: that the limit of the physical mass difference exists and equals the one-loop
  formula. `splitting` is defined by the formula (`docs/paper-gaps/torelon_one_loop_splitting.tex`).
- The derivation of the ghost and Haar terms from the Faddeev–Popov determinant. They are entered as
  the source prints them. The gluon vertices are computed from the plaquette.

## Numerical checks (floating point, not certified)

An independent evaluation of the definition reproduces the seven intervals of the source and is
positive for `N = 2, …, 10, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256`; at `N = 256` it is
`0.053054546526`. The single integral of step 2 agrees with it to about ten digits for
`N = 2, 3, 4, 6, 8, 16`.

The values seem to converge to `1/(6π) = 0.0530516477…` with an error near `0.19/N²`. This is an
observation only; nothing about the limit is proved, nor that the values decrease with `N`.

A search in December 2026 found no published proof or refutation.
