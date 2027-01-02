# Zeros of the one-plaquette partition function at complex coupling

`Z_N(x) = ∫_{U(N)} exp(x Re Tr U) dU = det I_{j−k}(x)`, `x = 2/g²`, `x = N t`.

**Status.** Two statements proved in Lean for every `N`: no zero in Kapteyn's domain `κ(t) ≤ 1`, and no
purely imaginary zero for even `N`. The behaviour of the zeros as `N → ∞` is not proved.

## The sources

hep-lat/9307016 (TeX lines 1234–1240, footnote before Table `tab:Bess_zeros`): the domain of the zeros at
`N = ∞` "is an interesting open problem which remains to be solved", with an approximate form "conjectured in
[Kölbig and Rühl, Z. Phys. C 12 (1982) 135] on the basis of numerical evidence for finite values of `N`".
2604.00095 (TeX lines 471, 481), from `N = 5` and `N = 11`:

> The zeros are evidently aligning with the large-N instanton condensation lines.

> We expect the zeros to densely fill the whole multi-cut region as we increase `N`.

> in each the upper and lower half plane, there are `N/2` trajectories of zeros.

**Novelty is unchecked.** The paper of Kölbig and Rühl was not available here. The statements below are
suggested by these sources but not contained in them as stated, and `κ = 1` as the boundary of the
strong-coupling region is our identification, from the instanton action `arccosh(1/t) − √(1−t²)`.

## What is proved in Lean

Files in `LGTLean/Examples/OneLink/`, for the Haar measure of `U(N)`;
`κ(t) = |t e^{√(1−t²)}/(1+√(1−t²))|` with the root of nonnegative real part.

| Statement | Declaration | File |
|---|---|---|
| `Z_N(x) = det I_{j−k}(x)` for complex `x` | `integral_exp_mul_re_trace` | `OneLinkZeros.lean` |
| **`Z_N(N t) ≠ 0` if `κ(t) ≤ 1`, for every `N`** | `integral_ne_zero_of_kapteyn_le_one` | `KapteynZeros.lean` |
| **For even `N`, `Z_N(i y)` is real and positive for every real `y`** | `integral_exp_I_mul_pos`, `integral_cos_pos` | `OneLinkZeros.lean` |
| `Z_N` and `Z_{N+1}` have no common zero, for every `N` | `integral_consecutive_ne_zero` | `OneLinkZeros.lean` |

**Not proved.** That zeros approach the curve `κ = 1`, or fill the region between the two condensation curves;
the corresponding statement on the weak-coupling side; that `Z_N(i y)` has zeros for every odd `N` (for
`N = 1` it is `J_0(y)`).

## The proofs

*Kapteyn's domain.* With `u = x/2`, a null vector of the Toeplitz matrix gives two sequences `f`, `k` supported
in degrees `≥ N` and `< 0`, each the image of the other under a truncated convolution with the
coefficients of `e^{−uz+u/z}`, that is `J_m(x)`. Both vanish if `Σ_{m>N} (m−N) |J_m(x)|² < 1`. By Parseval's identity
with a weight `e^{2σm}`, and `I_0(2r)² ≤ e^{4r}/(8r)`, this holds for `σ = max(s, N^{−1/3})`, where `s ≥ 0` satisfies
`|t e^s − t̄ e^{−s}| ≤ 2s`; the existence of `s` follows from `κ(t) ≤ 1`. If `s = 0`, `t` is real and the integral
is positive.

*Imaginary axis.* `D_{n+2} D_n = D_{n+1}² − E_{n+1}²` with `E_n = det I_{j−k+1}`. At `x = i y` and odd `n+1`, `D_{n+1}` is
real and `E_{n+1}` imaginary, so the right side is a sum of two squares. They do not vanish together when
`D_n ≠ 0`: a null vector `u_j` would, by the recursion of the Bessel functions, give the null vector `j u_j`.

## Check

`scripts/numerics/check_gww_zeros.py`: the zeros found for `N = 4, 6, 10` have `κ ≥ 1.89, 1.54, 1.30`; `Z_N(i y) > 0` on a grid
for `N = 2, 4, 6, 8`. In a separate computation the sum `Σ_{m>N} (m−N)|J_m|²` on the curve `κ = 1` was at most
`0.030` for `N = 1, 2, 5, 20, 60`.
