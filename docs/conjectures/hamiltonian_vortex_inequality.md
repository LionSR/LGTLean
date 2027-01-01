# The vortex inequality for the Hamiltonian, and the area law from the twist energy

Status: paper argument, not formalized. Pure gauge theory; with matter in the fundamental
representation the centre twist can be removed and the statement is empty.

## Setting

`G = SU(n)`, `z = e^{2πi/n}`. The space is the `M × N` torus with sides of even length. The links carry
`L²(G)`, `Π` is the projection onto the gauge-invariant states, and

`H = a Σ_e E_e² + Σ_p v(U_p)`, `a > 0`, with `v` a continuous real class function, `v(g) = v(g⁻¹)`.

`H_k` is `H` with `v(z^k U_{p₀})` at one plaquette `p₀`. The product of the multiplications of the
links that cross a path of plaquettes from `p₀` to `p₁` by `z^k` is a unitary operator that commutes with
the electric energy and with the gauge transformations. It moves the twist from `p₀` to `p₁`, so the
spectrum of `H_k` does not depend on `p₀`. It multiplies a loop that the path crosses once by
`z^{±rk}`, where `r` is the `n`-ality of the representation `R` of the loop, of dimension `d`.

For `T > 0` let `⟨A⟩ = tr(e^{-TH} Π A) / tr(e^{-TH} Π)` and

`u = 1 - (1/n) Σ_{k=0}^{n-1} tr(e^{-T H_k} Π) / tr(e^{-T H} Π)`.

Let `W` be the normalized Wilson loop `χ_R / d` of an `ℓ₁ × ℓ₂` rectangle, `M = 2^p ℓ₁`, `N = 2^q ℓ₂`,
`p, q ≥ 1`.

**Proposition 1.** If `r ≠ 0`, then `|⟨W⟩| ≤ 2 (d² u)^{ℓ₁ ℓ₂ / (M N)}`.

This is the inequality of Tomboulis and Yaffe in the form of Kanazawa, arXiv:0808.3442, Theorem
`thm_N`, equation (`local__`), for the Hamiltonian. The factor `d²` is not in the source. The source
says that after the last reflection "the rectangle finally vanishes away". I did not see how to bound
the last loop, which is a commutator of two loops around the torus, by `1 - ⟨F⁰⟩` without a factor,
since the function `1 - F⁰` is not positive pointwise. The argument below costs `d²`, which plays no role
in the area law. For abelian characters, `d = 1`, there is no difference.

## Proof of Proposition 1

**The path integral.** Let `ε = T/K` and replace `e^{-TH}` by `(e^{-εE} e^{-εV})^K`. With the projection
`Π` in every step, the traces are integrals over a lattice in space and time with positive weights: the
heat kernel, a class function with `p_ε(g) = p_ε(g⁻¹)`, on the plaquettes with a side in the time
direction, and `e^{-ε v}` on the others. For `K → ∞` the traces converge: `V` is bounded, and in the
Dyson series the term of order `j` is at most `(T‖V‖)^j / j! · tr e^{-TE}` by Hölder's inequality for the
trace norms, for the products and for the limit. It is enough to prove the inequality for every `K`. Below
`⟨·⟩` is the integral with `K` steps.

**Twists.** For a spatial plaquette `p` let `O^k[p]` be the ratio of the weights with and without
the twist `z^k` at `p` at all times, and `F^m[p] = (1/n) Σ_k z^{mk} O^k[p]`. The multiplication of the
links across a path of plaquettes at all times, which leaves the heat kernels unchanged, gives

1. `⟨F^l[p] F^m[p'] B⟩ = δ_{lm} ⟨F^l[p] B⟩` for `p ≠ p'`, if `B` does not change when the links across
   a path from `p'` to `p` are multiplied by powers of `z`;
2. `⟨F^m[p] W⟩ = ⟨F^{m±r}[p'] W⟩` if `p` is inside the rectangle and `p'` outside.

Let `Q = 1 - F⁰ = Σ_{m≠0} F^m`. Then `u = ⟨Q[p]⟩`.

**Reflections.** The two lines `x₁ = c` and `x₁ = c + M/2`, at all times, divide the torus into two
halves that a reflection exchanges. The weight is the product of a weight of the half `A`, of its
reflection, and of a weight of the variables in the two planes. With `θF` the complex conjugate of the
reflected function, for functions `F_i`, `G_i` of the variables of `A` and the planes,

3. `⟨F θF⟩ ≥ 0` and `Σ_i |⟨F_i θG_i⟩| ≤ (Σ_i ⟨F_i θF_i⟩)^{1/2} (Σ_i ⟨G_i θG_i⟩)^{1/2}`.

A reflection inverts the plaquettes, so `θ F^m[p] = F^m[θp]`. By 1 and 3 all
`⟨F^m[p]⟩ = ⟨F^m[p] θF^m[p]⟩` are nonnegative, and their sum is one. The same holds for `x₂`.

**Doubling.** Let `W(ℓ₁, ℓ₂)` be the loop of a rectangle, and let `p` be inside it. If `ℓ₁ ≤ M/2`, reflect in
the line of one of the sides of length `ℓ₂`. As a trace, `W` is `(1/d) Σ_{ij} F_{ij} G_{ij}`, where `G`
is the matrix of this side, which is in the plane, and `F` the matrix of the rest. `Σ |G_ij|² = d`, and
`Σ F_ij θF_ij = d W(2ℓ₁, ℓ₂)`. With `Q[p]` in `F`, and 1 for the two plaquettes `p`, `θp` inside the
doubled rectangle,

`|⟨Q[p] W(ℓ₁, ℓ₂)⟩| ≤ ⟨Q[p] W(2ℓ₁, ℓ₂)⟩^{1/2}`.

For `2ℓ₁ = M` the result is the loop `W(M, ℓ₂) = (1/d) tr(P₀ S P⁻¹ S⁻¹)` of two closed lines `P₀`, `P`
around the torus at distance `ℓ₂` and a segment `S` between them, passed in both directions. A path of
plaquettes that crosses `S` does not change it. In the same way
`|⟨Q[p] W(M, ℓ₂)⟩| ≤ ⟨Q[p] W(M, 2ℓ₂)⟩^{1/2}` as long as `2ℓ₂ ≤ N/2`. After `p + q - 1` steps

4. `|⟨Q[p] W⟩| ≤ |⟨Q[p] W(M, N/2)⟩|^{2ℓ₁ℓ₂/(MN)}`.

**The last loop.** `P₀` and `P` are now in the two planes of a reflection, and `S` and `p` in one half. Write
`tr(P₀ S P⁻¹ S⁻¹)` as the sum over four indices of `F = Q[p] S_{ij} \bar S_{i'k}` and
`G = (P⁻¹)_{jk} (P₀)_{i'i}`. `Σ |G|² = d²` and `Σ F θF = Q[p] Q[θp] |χ_R(L)|²`, where `L` is the closed line
made of `S` and its reflection. Hence

5. `|⟨Q[p] W(M, N/2)⟩| ≤ ⟨Q[p] |χ_R(L)|²⟩^{1/2}`.

**The closed line.** Let `g = |χ_R(L)|` and `y_j = ⟨Q[p] g^{2^j}⟩`. The centre does not change `g`. Reflect
in the direction perpendicular to `L`, with `L` in one of the planes. Then `y_j ≥ 0`, and with 1 and
3 for `F = Q[p]` and `G = Q[p] g^{2^j}`, `y_j ≤ u^{1/2} y_{j+1}^{1/2}`. Hence
`y₁ ≤ u^{1/2 + 1/4 + … + 2^{-j}} y_{j+1}^{2^{-j}}`. For fixed `K` the function `Q[p]` is bounded by some
`c_K`, and `g ≤ d`, so `y_{j+1}^{2^{-j}} ≤ c_K^{2^{-j}} d²`. For `j → ∞`:

6. `⟨Q[p] |χ_R(L)|²⟩ ≤ d² u`.

By 4, 5 and 6, `|⟨Q[p] W⟩| ≤ (d² u)^{ℓ₁ℓ₂/(MN)}`.

**The other term.** `⟨F⁰[p] W⟩ = ⟨F^{±r}[p'] W⟩` with `p'` outside the rectangle, by 2. The same steps
apply, with `p'` in the half that contains the rectangle; the two plaquettes `p'` and `θp'` are joined
outside the doubled loop. This is possible while the second side is at most `N/4` before the step.
For the loop `W(M, N/2)` the plaquette `p'` is in the other half, and 3 with `F = F^{±r}[p']`,
`G = W(M, N/2)`, `|G| ≤ 1`, gives `⟨F^{±r}⟩^{1/2}`. So this term is at most
`⟨F^{±r}⟩^{ℓ₁ℓ₂/(MN)} ≤ u^{ℓ₁ℓ₂/(MN)}`, since `r ≠ 0`. The sum of both terms is the claim. ∎

## The area law

Let `E` and `E(k)` be the lowest eigenvalues of `H` and `H_k` on the gauge-invariant states,
`δ = max_k (E(k) - E)`, let the lowest eigenvalue of `H` be simple with a gap `Δ`, all on the
gauge-invariant states, electric fluxes around the torus included, and let `Ψ` be its eigenvector.
`E(k) ≥ E`, since `⟨O^k⟩ ≤ 1` by 1 and 3 for every `T`.

**Proposition 2.** Let `ρ > 0`. Suppose that along a sequence of tori with `M/ℓ₁`, `N/ℓ₂` powers of two and
`M, N → ∞`

* `δ ≤ c e^{-ρ M N}`, and
* `log(1/Δ) / (M N) → 0`, for example `Δ` bounded below.

Then `limsup |⟨Ψ, W Ψ⟩| ≤ 2 e^{-ρ ℓ₁ ℓ₂}` for every `ℓ₁ × ℓ₂` loop with `r ≠ 0`.

*Proof.* Let `s = tr(e^{-T(H-E)} Π) - 1`. Then `s ≤ e^{-(T-1)Δ} tr(e^{-(H-E)} Π) ≤ e^{-(T-1)Δ + c' M N}`, where
`c' = 2 sup|v| + 2 log tr e^{-aE²}` for one link: `E ≤ M N sup|v|` from the constant function, and
`H ≥ a Σ E_e² - M N sup|v|`. Take `T = 1 + (c' + ρ) M N / Δ`, so that `s ≤ e^{-ρMN}`. Since
`tr(e^{-T H_k} Π) ≥ e^{-T E(k)}`, `u ≤ 1 - e^{-Tδ}/(1 + s) ≤ Tδ + s ≤ (cT + 1) e^{-ρMN}`. Moreover
`|⟨W⟩ - ⟨Ψ, WΨ⟩| ≤ 2s`. By Proposition 1

`|⟨Ψ, W Ψ⟩| ≤ 2 (d² (cT + 1))^{ℓ₁ℓ₂/(MN)} e^{-ρ ℓ₁ℓ₂} + 2 e^{-ρ M N}`,

and the first factor tends to one, since `log T = o(M N)`. ∎

## What this does and does not say

* It reduces the area law of the equal-time loops to one statement about energies: all central twists
  of one plaquette cost an energy that is exponentially small in the **area** of the torus.
* The gap enters only through `log(1/Δ)`; a gap that is uniform is more than enough.
* It does **not** derive the twist energy from the gap. A gap alone is expected to give `δ`
  exponentially small in the **side** of the torus, which is not enough. The question "uniform gap and
  all twists ⇒ area law" stays open.
* No rate is claimed for sides that are not a power of two times those of the loop.
* Check by computer for `ℤ₂` on small tori: the inequality held in all 64 cases tried.
