# The breaking of a string in the `SU(2)` chain at resonance

Status: **proved in Lean** for `SU(2)`, one flavour of staggered fermions, an open chain with an odd number `k ≥ 3` of links between two static charges, no cutoff of the electric field. `LGT.SU2OpenChain.exists_string_breaking` and `LGT.SU2OpenChain.string_survival_ge` (`LGTLean/Examples/SU2StringBreaking.lean`).

This is the case of a group with two colours of the theorem in `string_resonance.md`, which is for one colour and a finite group.

## 1. What is proved

`H = a Σ_e E_e² + M Σ_v (±1) ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)` on the sites `1, …, k + 1`, with a static charge in the fundamental representation to the left and one to the right, `0 < θ₀ ≤ |ε_e| ≤ θ`, `ε_e` complex. Bare string `S`: no quarks, that is the staggered filling, and the flux `1/2` on all `k` links, with the energy `(3/4) a k`. Broken string `B`: a quark next to each static charge, no flux on the `k` links, energy `2M`. Both are normalized.

1. For `θ ≤ 3a/160`, whatever `k` is, there are `M` with `|2M - (3/4) a k| ≤ 640 θ²/(3a)` and `τ` with `0 < τ ≤ π k / (θ₁ (θ₁/(5M))^{k-1})`, `θ₁ = θ₀/√2`, such that `|⟨B, Ψ(τ)⟩| ≥ 1 - 1622 (θ/a)²` for the solution `Ψ` of the Schrödinger equation with `Ψ(0) = S`.
2. For `|ε_e| ≤ θ`, `0 < Δ ≤ 3a/16` and `2M ≥ (3/4) a k + Δ` or `(3/4) a k - 3a/16 ≤ 2M ≤ (3/4) a k - Δ`, and every `τ`, `|⟨S, Ψ(τ)⟩| ≥ 1 - 384 θ²/(aΔ)`.

The solution is a curve in the gauge-invariant algebraic states with `k + 3` fermions, the two of the static charges included. It exists (`LGT.SU2OpenChain.exists_isSchroedingerCurve`), and 1 and 2 hold for each solution. This space has a finite dimension, since the Gauss law bounds the flux on an open chain by the number of the fermions, so `Ψ` is the exponential of `H` on it.

## 2. Next to the lower bound of the lifetime

`LGT.YangMills.exists_isLongLivedString_specialUnitary` (`D = 1`, every `SU(N)`; `string_lifetime_chain.md`) says that a string lives at least for a time exponential in `M/a`. With `k ≈ 8M/(3a)` the bound in 1 is about `exp((8M/(3a)) log(5√2 M/θ₀))`. The two theorems differ in the following points, and no theorem in Lean combines them.

* *The state.* There the initial state is a dressed string `Φ`, close to the bare string for local observables. Here it is the bare string. The overlap of `Φ` with `S` is not computed.
* *What is measured.* There it is the mean of local observables, for instance the flux through a link. Here it is the amplitude at one state.
* *The static charges.* There they are factors of the space besides the chain. Here they are the sites `0` and `k + 2`, with one fermion each, whose links have no hop and no electric energy. One fermion at a site carries the fundamental representation, and for `SU(2)` this is also its conjugate; so the operators on the states of the chain are the same. This identification is a remark and is not proved in Lean.
* *The constants.* There they are not computed, and the length of the chain may be larger than that of the string.

So for `SU(2)` the law that the lifetime is exponential in `M/a` is supported from both sides, up to a logarithm of `M/θ₀` and the constants in the exponent. For one colour and a finite group both bounds are proved for the bare string (`string_resonance.md`).

## 3. The proof

*The basis.* That of `su2_chain_ground_state.md`: gauge-invariant states are labelled by paths of spins, and the hops have nonnegative elements after a change of phases.

*The size of the elements.* The norms of the states are the products of `(d + 1)(d + 2)`, `d(d + 1)` and `1` over the letters `U`, `D` and `0`, `F` (`LGT.SpinHalfChain.normSq_replace`, from `[T, T†] = n_v - n_{v+1}`). The hop that creates or annihilates a pair on a link has an element of at least `1/√2` on the path from `S` to `B`.

*A hop creates or annihilates two quarks*, on the two sites of a link. So as for one colour the hops are bounded, as a form, by `M/8` for each link with quarks at both ends plus a constant, here `32kθ²/M`, that does not grow with `k` near the resonance, where `k/M ≈ 8/(3a)`. The bound is that for one colour with `2θ` in place of `θ`.

*The gap.* Near `2M = (3/4) a k` all states other than `S` and `B` are higher by `3a/8`. For that one needs that a flux costs at least `3a/4`, and that a link with an even number of quarks to its left has a half-integer spin, so that it has flux. States with two quarks other than `B`, and all those with more quarks, are excluded one after the other. Two quarks at one site are possible here and are covered.

*The rest* is the general theorem `LGT.StringBreaking.IsModel.exists_breaking` on a finite real matrix with nonpositive elements outside the diagonal, of which the chain for one colour is another case.

## 4. Not covered

* `SU(N)`, `N ≥ 3`: the signs of the hops are a paper argument (`su2_chain_ground_state.md`, section 5), and with a baryon at a site the count of the energies changes.
* Masses with `2M < (3/4) a k - 3a/16`: there the string can break in its interior.
* Several flavours, more space dimensions, a magnetic term.
* An even number of links `k`. Then the two sites next to the static charges have the same parity, and the broken string has another number of fermions than the string, so that no transition is possible.
* The value of `M` at the resonance is not computed. It is known to exist and to lie in the window in 1.
