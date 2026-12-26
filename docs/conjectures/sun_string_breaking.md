# The breaking of a string in the `SU(N)` chain at resonance

Status: **proved in Lean** for `SU(N)`, every `N ≥ 2`, one flavour of staggered fermions, an open chain with an odd number `k = 2m + 1 ≥ 3` of links between two static charges, one order of the staggered masses, no cutoff of the electric field. `LGT.FermionChain.exists_string_breaking` and `LGT.FermionChain.string_survival_ge` (`LGTLean/Examples/SUNStringBreaking.lean`).

This extends `su2_string_breaking.md` from `N = 2` to every `N`; the constants for `N = 2` are the same.

## 1. What is proved

`H = a Σ_e E_e² + M Σ_v (±1) ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)` on the sites `1, …, 2m + 2`, with a static charge in the defining representation at the site `0`, one fermion, and one in the conjugate representation at the site `2m + 3`, `N - 1` fermions. Between them the chain is half filled, with `N (m + 1)` fermions. The odd sites have the mass `-M` and the even ones `M`: without quarks the odd sites are full and the even ones empty. `C_F = (N² - 1)/(2N)`, `0 < θ₀ ≤ |ε_e| ≤ θ`, `ε_e` complex.

String `S`: no quarks, and the flux of one box, up to full columns, on all `k` links, with the energy `k a C_F`. Broken string `B`: the site `1` has lost one fermion, the site `2m + 2` has gained it, no flux on the `k` links, energy `2M`. Both are normalized, exist, and are determined up to a phase by these properties.

1. For `N θ ≤ a C_F/20`, whatever `k` is, there are `M` with `|2M - k a C_F| ≤ 40 N²θ²/(a C_F)` and `τ` with `0 < τ ≤ π k / (θ₁ (θ₁/(5M))^{k-1})`, `θ₁ = θ₀/√N`, such that `|⟨B, Ψ(τ)⟩| ≥ 1 - 228 N²θ²/(a C_F)²` for every solution `Ψ` of the Schrödinger equation in the gauge-invariant states of the sector with `Ψ(0) = S`.
2. For `|ε_e| ≤ θ`, `0 < Δ ≤ a C_F/4` and `2M ≥ k a C_F + Δ` or `k a C_F - a C_F/4 ≤ 2M ≤ k a C_F - Δ`, and every `τ`, `|⟨S, Ψ(τ)⟩| ≥ 1 - 72 N²θ²/(a C_F Δ)`.

A solution with `Ψ(0) = S` exists (`LGT.FermionChain.exists_isSchroedingerCurve`).

## 2. Next to the lower bound of the lifetime

`LGT.YangMills.exists_isLongLivedString_specialUnitary` (`D = 1`, every `SU(N)`; `string_lifetime_chain.md`) says that a string lives at least for a time exponential in `M/a`. With `k ≈ 2M/(a C_F)` the bound in 1 is about `exp((2M/(a C_F)) log(5√N M/θ₀))`. No theorem in Lean combines the two. The initial state (a dressed string there, the bare string here), the quantity measured (means of local observables there, an amplitude here), the place of the static charges (factors of the space besides the chain there, sites with a fixed number of fermions here) and the constants differ, as described in `su2_string_breaking.md`, section 2. The identification of the static charges is a remark and is not proved in Lean.

## 3. The proof

*The basis* is that of `sun_chain_ground_state.md`: chains of Young diagrams, on which the hops have nonnegative elements after a change of phases, and the electric energy of a link is the Casimir number of its diagram (`LGT.FermionChain.exists_isMatterBasis`).

*The energy of the flux.* For a diagram with the rows `d_r` it is `½(Σ d² - (Σ d)²/N + Σ (N - 1 - 2r) d_r) = Σ_{r,s} ((d_r - d_s)²/(4N) + |d_r - d_s|/4)`. It is zero if all rows are equal, and otherwise at least `C_F` (`LGT.StripString.linkEnergy_ge`).

*The gap.* The number of quarks in the sector is even. Without quarks there is only `S`. With two quarks and no flux on the `k` links there is only `B`: the number of boxes left of a link is a multiple of `N` if the link has no flux, so there is one quark at the site `1` and one at the site `2m + 2` (`LGT.StripString.eq_broken`). All other states with two quarks have at least the energy `2M + a C_F`, and those with four or more at least `4M`. So near the resonance all states other than `S` and `B` are higher by `a C_F/2`, also after a loss of `M/8` for each link with quarks at both ends (`LGT.StripString.gap`).

*The hops as a form.* The hop on a link has the norm at most `N` by the canonical relations, and it creates or annihilates a pair of quarks on the link. So the hops are bounded, as a form, by `M/8` for each link with quarks at both ends plus a constant that does not grow with `k` near the resonance.

*The path.* From `S` to `B` there is a path of `k` hops, all of them in the row `0`. The square of each element is a product that telescopes to at least `1/N` (`LGT.StripString.coef_step`), whence `θ₁ = θ₀/√N`.

*The rest* is the general theorem `LGT.StringBreaking.IsModel.exists_breaking` on finite real matrices, as for `SU(2)`.

*For all times* see [`sun_string_oscillation.md`](sun_string_oscillation.md): at the resonance the string breaks and forms again, with the probabilities `sin²(Ωτ)` and `cos²(Ωτ)`.

## 4. Earlier work

The literature was not searched for this statement. No priority is claimed.

## 5. Not covered

* **The other order of the masses, for `N ≥ 3`.** If the site next to the charge in the defining representation is empty without quarks, it needs `N - 1` quarks to screen this charge. There is no state with two quarks and without flux, and the string can only go over into states with more quarks, at another mass. This is a remark and is not treated in Lean. For `N = 2` both orders are covered by `su2_string_breaking.md`.
* Masses with `2M < (k - 1/4) a C_F`: there the string can break in its interior.
* Several flavours, more space dimensions, a magnetic term.
* An even number of links `k`.
* The value of `M` at the resonance is not computed. It is known to exist and to lie in the window in 1.
* The limit of many colours: the condition on `θ` is `θ ≤ a C_F/(20N)`, about `a/40` for large `N` at fixed `a`; nothing is said about the dependence of the best constants on `N`.
