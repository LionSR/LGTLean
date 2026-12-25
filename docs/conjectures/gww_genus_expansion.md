# The form of the genus expansion of `W_1` in the gapped phase

Source: arXiv:1707.09625, Eq. (3.43) and TeX lines 1189–1193: "the starting point is an educated guess for the `g`
dependence of the coefficients […] Such expressions should be proved rigorously".

**Status.** Paper argument, unrefereed, for the formal series; not in Lean. Two exact identities used in it are checked
numerically and are of a known kind, not derived here.

**Claim.** For `p ≥ 2` the coefficient of `N^{−2p}` in `W_1 = ⟨Tr U⟩/N` is `(g−1)^{2−3p} Σ_{n≤p−2} c_{p,n} g^n`.

**Notation.** `x = N g`, `ξ = N/x = 1/g`, `h = 1/x`, `α_n = E_n/D_n` with `D_n = det I_{j−k}(x)`, `E_n = det I_{j−k+1}(x)`.
Formally `α_N = Σ h^{2p} a_p(ξ)`, `α_{N±1}` the same at `ξ ± h`, and `a_0 = s = √(1−ξ)`.

**Identities.** (1) `(1−α_N²)(α_{N+1}+α_{N−1}) = 2(N/x) α_N`. (2) `d/dx (x ⟨Tr U⟩) = x (1−α_N²)`.
(3) `⟨Tr U⟩ = (x/2)(1−α_N²)(1+α_{N+1}α_{N−1})`.

**Argument.**

1. The equation for `a_p` from (1) is linear with the coefficient `−4s²`. So `a_p` is an odd Laurent polynomial in `s`. Counting
   weights, `a_p = O(s^{1−6p})` at `s → 0` and `O(s^{1−4p})` at `s → ∞`. At `ξ = 0` equation (1) forces `α² = 1`. Hence the
   coefficient of `h^{2p}` in `α_N²` is `b_p = ξ q_p(ξ)/(1−ξ)^{3p−1}` with `deg q_p ≤ p−1`.
2. By (2) at fixed `N`, the coefficient of `N^{−2p}` in `W_1` is, up to sign, `ξ ∫_0^ξ η^{2p−3} b_p(η) dη`. With `v = η/(1−η)` the
   integrand is a polynomial in `v` with powers from `2p−2` to `3p−3`. So the coefficient is `(1−ξ)^{2−3p}` times a combination of
   `ξ^{2p}, …, ξ^{3p−1}`. The claim is that `ξ^{3p−1}` is absent; this is the cancellation at `g = 0`.
3. **The cancellation.** The coefficient of `ξ^{3p−1}` is the leading behaviour at `ξ → ∞`, and by (3) it comes from
   `−α_N² α_{N+1} α_{N−1}`. At leading order (1) reads `α_N α_{N+1} + α_N α_{N−1} = −2ξ`. As a formal series `α_N α_{N+1}` is a function
   `u` at `ξ + h/2`, and `u(ξ+h/2) + u(ξ−h/2) = −2ξ` has the unique solution `u = −ξ`. So `α_N² α_{N+1}α_{N−1} = ξ² − h²/4`: only the
   orders `p = 0, 1` occur. This is also why the coefficient for `p = 1`, `−1/(8g(g−1))`, does not have the general form.

**Check.** `scripts/check_gww_genus_expansion.py`: the identities at two points; the coefficients for `p = 2, …, 5` have the
claimed form and equal those printed in Eq. (3.15) of the source.

**What Lean would need.** The formal statement alone (the series solution of (1), then `W_1` defined by (3)) is algebra. The
identities (2), (3) for the determinants, and that the formal series is the asymptotic expansion of `W_1`, are separate and longer.
