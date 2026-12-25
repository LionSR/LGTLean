# No further transition of the `SU(N)` Polyakov-loop model above its critical surface

Source: O. Borisenko, V. Chelnokov, S. Voloshyn, *The Polyakov loop models in the large N limit: Phase
diagram at finite density*, arXiv:2111.00474, Phys. Rev. D 105 (2022) 014501, Section 3.

**Status.** Proved in Lean for the action of the claim, `S_g(ρ) = b ρ²`, `0 ≤ b < 1`: above the critical
surface the free energy, defined as in the source by the saddle point, is real analytic.

## The claim

The source solves its saddle-point equations near the critical surface (`Fren_sun_small_h`) and at large
couplings (`Fren_sun_large_beta`, given "only for the standard action `S_g(ρ) = bρ²`"), and writes:

> Though we could not prove it analytically we think the transition from the regime described by
> Eq. (`Fren_sun_small_h`) to the regime described by (`Fren_sun_large_beta`) is smooth and is not
> accompanied by any phase transition. This is confirmed by our numerical computations of the free
> energy above the critical surface (`critical_line`). If so, the large `N` limit exhibits one third
> order phase transition from `U(N)` to `SU(N)` regime and whose critical surface is given by
> Eq. (`critical_line`).

It is an expectation of the authors, supported by their numerics, not a theorem. The range of `b` is not
stated there; the critical surface is written with `ρ₀ = α/(2(1−b))`, which needs `b < 1`, and the
figures have `b ≤ 0.99`.

**Later work.** Checked on 2026-12-25: arXiv has one version. The authors' arXiv:2111.07103 and
arXiv:2311.03907 describe three regions by their screening masses and say that no transition between them
was found; no proof there, nor in a web search. The list of citing papers could not be retrieved, so
the search is not exhaustive.

## The free energy used

* The source's effective action `Seff_2` on constant configurations, at its saddle points, which have
  imaginary `ω`, `s`. With `ω = −iη`, `A = is + t`, `B = is − t` it is the real function (`mfAction`)
  `bρ² + αρ cosh η + (μ−η)u − ρ(A+B) + u log A + f(u) + Φ(u, AB)`.
* `Φ(u, h²/4)` is the limit of `N⁻² log H_N(h, uN)`, proved for every real `h` and `u > 0`
  (`tendsto_log_realH`). The source writes the power series `h²/4 − P`, which has this value where the
  series is known to converge to it (`tendsto_log_seriesH_rpow`).
* The free energy is the value of this function at its critical point with `ρ, u, A, B > 0`
  (`IsSaddle`, `saddleEnergy`). `u` is the particle density.
* **Not proved:** that this value is the limit of `N⁻² log Z` per site for `b > 0`. The source
  obtains it from large-`N` factorization. At `b = 0` it is the limit of the Haar integral over
  `SU(N)` (`saddleEnergy_zero` with `tendsto_log_integral_SU`).

## What is proved in Lean

`LGTLean/Examples/OneLink/MeanField*.lean`, namespace `LGT.OneLink`, for `0 ≤ b < 1`, `α > 0`.

| Statement | Declaration |
|---|---|
| A saddle point with `u > 0` exists if and only if `μ > μ_c(α/(1−b))`. For `α < 1−b` this is `critical_line` with `ρ₀ = α/(2(1−b))`; for `α ≥ 1−b`, `μ_c = 0` | `exists_isSaddle_iff` |
| It is unique | `IsSaddle.unique` |
| **Above the critical surface the free energy is jointly real analytic in `(b, α, μ)`, `0 < b < 1`** | `analyticAt_saddleEnergy` |
| The same in `(α, μ)` at fixed `0 ≤ b < 1`, and along analytic families of couplings | `analyticAt_saddleEnergy_fixed`, `analyticAt_saddleEnergy_comp` |
| `dμ/du > 0` along fixed `(b, α)` | `hasDerivAt_mfMuOf`, `mfSlope_eq`, `mfSlope_pos` |

**Not covered:** `b ≥ 1`; other actions, such as `b₁ρ² + b₂ρ⁴`, for which the source itself finds
transitions of first order; the order of the transition at the critical surface for `b > 0`, which is
proved only at `b = 0` (`tendsto_third_right`); and configurations that are not constant.

## The proof

Let `K ∈ (0,1)` be the parameter of `Φ`, `AB = K(1/(1+K) + u/(1−K))²`, and `R = (1−K) + u(1+K)`.

1. The saddle-point equations are equivalent to `α²/4 = L(b,u,K)` and `μ = M(b,u,K)` with `L`, `M`
   explicit.
2. `∂L/∂K > 0` on `(0,1)`, so the first equation gives `K` as an analytic function of `(b, α, u)`.
3. Along it, with `y = (1−K)/R` and `ℓ = log(R/(u(1+K))) = −log(1−y)`,
   `dμ/du = (ℓ−y) + y (R² + b(1−K)²) / (R² − b[(1−K)² + 2u(1−K²)])`.
   Both terms are positive for `−1 < b < 1`, since `ℓ ≥ y` and
   `R² = (1−K)² + 2u(1−K²) + u²(1+K)²`.
4. `μ(u)` tends to `μ_c(α/(1−b))` as `u → 0` and to `∞` as `u → ∞`. So the density is an analytic
   function of the couplings for `μ > μ_c`, and with it the free energy.

## Numerical check

`scripts/check_polyakov_mean_field.py`: the start of the density at the critical surface, the
monotonicity of `μ(u)`, the formula for `dμ/du` and `∂F/∂μ = u`, for `b` up to `0.99`.
