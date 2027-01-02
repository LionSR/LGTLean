# Two mesons at large times

Status: **a proof on paper, step by step, of the existence of two-meson scattering states for `SU(N)` with heavy staggered quarks at strong coupling on the infinite lattice `ℤ^D`, `D = 1` first.** The ingredients marked "in Lean" are theorems of the library, the others are arguments on paper, which a second reading step by step has found without a gap. The lattice spacing is fixed. Nothing is claimed on asymptotic completeness.

The source of the method is S. Bachmann, W. Dybalski, P. Naaijkens, arXiv:1412.2970v2, called [BDN] below; labels are those of its file `Scattering_spin-AHP1.tex`. Its theorems do not apply as stated: they assume a finite-dimensional algebra at each site and a dynamics that is continuous in the norm, and here the electric energy of a link is unbounded.

## 1. Setting and statement

As in section 11 of [particle_spectrum.md](particle_spectrum.md): `ω` is the limit state, `Ω` its vector, `V(t) = e^{-itH}` the dynamics on its Hilbert space, `U_v` the translations by vectors with an even sum of the components. The couplings are constant. In Lean:

* (L1) `H` has the simple eigenvalue `0` with the vector `Ω`, the spectrum `[m - δ, m + δ]` on a subspace `M` with the projection `P`, and otherwise only spectrum in `[γ, ∞)`, where `16 δ < min(m, γ - m)` (`LGT.YangMills.exists_meson_limitState`, `exists_meson_frame`).
* (L2) The vectors `P h_l Ω`, `h_l` the hop along the link `l`, are a Riesz basis of `M`, with almost orthogonality that decays exponentially (`exists_meson_frame`).
* (L3) `U_v` commutes with `V(t)` and with `P`, and `U_v P h_l Ω = P h_{l+v} Ω` (`IsLimitState.translationUnitary_starProjection`).
* (L4) A Lieb–Robinson bound in the norm for the dynamics `τ_t` of the algebra, `‖[A, τ_t(B)]‖ ≤ C ‖A‖ ‖B‖ (c|t|)^r / r!` for `A`, `B` at a distance of `r` steps (`LGT.norm_lie_limitDynamics_le`). The electric energy does not enter, as it is a sum over single links: in the interaction picture it does not enlarge supports.

On `M` the Hamiltonian is a matrix `h` on `ℓ²(links)` in a basis `e_l` made of the `P h_l Ω`, with matrix elements that decay exponentially and are invariant under the translations. So in the momentum `k` it is an analytic Hermitian matrix `h(k)` of the size `2D`. *This sentence is on paper.* Let `ψ` be a function on the links whose Fourier transform is smooth and supported where one eigenvalue `Σ(k)` of `h(k)` is simple, in its eigenspace. Call the closure of `{∇Σ(k)}` over the support the velocities `𝒱(ψ)`.

**Claim.** Let `𝒱(ψ₁)` and `𝒱(ψ₂)` be disjoint. There are operators `B_{j,t}`, sums over `l` of operators at the time `t` near `l` with the weights `(e^{-ith} ψ_j)(l)`, that create the one-meson states: `B_{j,t} Ω = Σ_l ψ_j(l) P h_l Ω =: Ψ_j`. The limits

`Ψ₁ ×_± Ψ₂ = lim_{t → ±∞} B_{1,t} B_{2,t} Ω`

exist, do not depend on the order of the two factors, and satisfy `⟨Ψ₁ ×_± Ψ₂, Ψ₁' ×_± Ψ₂'⟩ = ⟨Ψ₁, Ψ₁'⟩ ⟨Ψ₂, Ψ₂'⟩` if `𝒱(ψ_j') ∩ 𝒱(ψ_i) = ∅` for `i ≠ j`, and `V(s) (Ψ₁ ×_± Ψ₂) = V(s) Ψ₁ ×_± V(s) Ψ₂`.

So there are states that look like two free mesons for `t → -∞`, others for `t → +∞`, and the comparison of the two is the `S`-matrix on these states.

**A weaker statement is a theorem in Lean, in every dimension and without the velocities:** every finite sum of points of the spectrum of `H` is in the spectrum (`LGT.YangMills.exists_meson_energy_sums`; for the pure gauge theory with any compact gauge group `LGT.YangMills.IsLinkBasis.sum_mem_spectrumSet_gaugeInvariantFlow`). So the energies of two mesons are in the spectrum. That there are states that move as two mesons for large times is more, and is the claim here. For gapped spin systems the additivity is the Proposition `additivity-of-spectrum` of [BDN].

## 2. Where [BDN] uses the norm continuity, and what replaces it

| place in [BDN] | use | replacement |
|---|---|---|
| eq. `smearing-operation`, line 771 | `∫ f(t) τ_t(A) dt` is a Bochner integral in the algebra | the integral is taken on the Hilbert space of `ω` and only for single vectors, `B x = ∫ f(t) V(-t) A V(t) x dt`, where the integrand is continuous. `B` is a bounded operator; that it belongs to the algebra is not needed |
| Theorem `smearing-theorem`, appendix, line 2465 | the smeared operators are almost local, so commutators at a distance decay | `‖[B, B']‖ ≤ ∫∫ |f(t)| |f'(s)| ‖[τ_t(A), τ_s(A')]‖ dt ds` directly from matrix elements, then (L4). No local approximation of `B` is used. The finite dimension of the algebras enters in [BDN] only here (Lemma `Sven-lemma`) |
| Definition `EM-definition`, relation `EM-transfer-relation` | energy transfer of an element of the algebra | the same computation for the operators `B` on the Hilbert space; it uses the strong continuity of `V(t)` only (step B) |
| after Definition `HR-creation-operators`: `t ↦ B_t` is smooth in the norm | Cook's method, by derivatives | differences in place of derivatives (step D). They need no smoothness |
| Theorem `harmonic-theorem` | `‖B_t P(Δ)‖ = O(1)` | not needed for two particles: the growth of `‖B_t‖` is at most a power of `t`, and the commutators decay faster |
| Theorem `clustering`, Lemma `clustering-lemma` (b) | decay of correlations, for a regular mass shell | not needed: the band is narrow, so the case (a) applies, where `B₁* B₂ Ω` is exactly a multiple of `Ω` (step C) |

The last line also removes the condition on the Hessian of `Σ`. Only the velocities have to be disjoint.

## 3. The steps

**A. The operators.** Let `f` be a Schwartz function on `ℝ` such that `f̂(E) = ∫ f(t) e^{itE} dt` is `1` on `[m - δ, m + δ]` and `0` outside `[m - 2δ, m + 2δ]`. By (L1) this interval does not meet `0` and `[γ, ∞)`. For a local operator `A` with the representative `π(A)` put `B(A) x = ∫ f(t) V(-t) π(A) V(t) x dt`, so `‖B(A)‖ ≤ ‖f‖₁ ‖A‖`. Since `V(t) Ω = Ω`,

`B(A) Ω = f̂(H) π(A) Ω = P π(A) Ω`, `B(A)* Ω = ∫ conj f(t) V(-t) π(A*) Ω dt = 0`,

the second because `H ≥ 0` and the function `E ↦ ∫ conj f(t) e^{itE} dt = conj f̂(-E)` vanishes for `E ≥ 0`.

Two conditions enter here. The support of `f̂` is away from `0` and from `[γ, ∞)`, where the energies of two mesons are; otherwise `B(A) Ω` is not a one-meson state. And `A` is neutral and gauge invariant, an element of the algebra whose vectors `π(A) Ω` the spectrum (L1) describes; the hops `h_l` are.

**B. The transfer of energy.** Let `x` have its energies in a compact set `I`, and let `J` be closed and disjoint from `I - [m - 2δ, m + 2δ]`. Then `⟨z, B(A)* x⟩ = 0` for all `z` with energies in `J`. *Proof.* For `z`, `x` in the range of smooth functions of `H`, `z = ∫ g(s) V(s) z₀ ds` and `x = ∫ k(s) V(s) x₀ ds`, the scalar product is an integral of `⟨V(r) z₀, π(A*) V(r') x₀⟩` against the function with the Fourier transform `conj f̂(E' - E) ĝ(E) k̂(E')`, up to signs, which is zero.

**C. Two operators on the vacuum.** For `B`, `B'` as in A, `B* B' Ω` has its energies in `[m - δ, m + δ] - [m - 2δ, m + 2δ] = [-3δ, 3δ]` by B. By (L1) the only spectrum there is `0`, and it is simple. So `B* B' Ω = ⟨BΩ, B'Ω⟩ Ω`, **without an error**.

**D. Existence of the limit.** Put `ψ_{j,t} = e^{-ith} ψ_j`, in the coordinates with respect to the vectors `P h_l Ω`, and `B_{j,t} = V(-t) Σ_l ψ_{j,t}(l) B(h_l) V(t)`. Then `B_{j,t} Ω = V(-t) Σ_l (e^{-ith} ψ_j)(l) P h_l Ω = Ψ_j` for every `t`. So for `s, t`

`B_{1,s} B_{2,s} Ω - B_{1,t} B_{2,t} Ω = (B_{1,s} - B_{1,t}) Ψ₂ = [B_{1,s} - B_{1,t}, B_{2,t}] Ω`,

where the first step uses `B_{2,s} Ω = B_{2,t} Ω` and the second `(B_{1,s} - B_{1,t}) Ω = 0`. Hence the difference is at most `‖[B_{1,s}, B_{2,t}]‖ + ‖[B_{1,t}, B_{2,t}]‖`. For `t ≤ s ≤ t + 1` both are `O(t^{-n})` for every `n` by E, and the sum over the integers converges.

**E. The commutators.** By (L4) and the decay of `f`, `‖[V(-s) B(h_l) V(s), V(-t) B(h_{l'}) V(t)]‖ ≤ c_n (1 + |l - l'|)^{-n}` for `|s - t| ≤ 1`: for times up to `ε |l - l'|` in the two integrals the norm of the commutator of the hops is exponentially small, and the rest of the integrals is small by the decay of `f`. By the method of nonstationary phase `|ψ_{j,t}(l)| ≤ c_n (1 + |l| + |t|)^{-n}` for `l/t` outside a neighbourhood of `𝒱(ψ_j)`. So in `Σ_{l,l'} |ψ_{1,s}(l)| |ψ_{2,t}(l')| c_n (1 + |l - l'|)^{-n}` the terms with both `l/t` and `l'/t` near the velocities have `|l - l'| ≥ c t`, there are `O(t^{2D})` of them, and the others are small by themselves. The same bounds hold with adjoints, and `‖B_{j,t}‖ = O(t^D)`.

**F. Order, scalar product, evolution.** The order of the factors does not matter by E. For the scalar product,

`⟨B_{1,t} B_{2,t} Ω, B'_{1,t} B'_{2,t} Ω⟩ = ⟨B_{2,t} Ω, B*_{1,t} B'_{1,t} B'_{2,t} Ω⟩ = ⟨Ψ₂, B'_{2,t} B*_{1,t} B'_{1,t} Ω⟩ + O(t^{-n}) = ⟨Ψ₂, Ψ₂'⟩ ⟨Ψ₁, Ψ₁'⟩ + O(t^{-n})`,

by E with the bound of the norms, and by C. In detail: only the commutators of `B'_{2,t}` with `B*_{1,t}` and with `B'_{1,t}` are used, which tend to zero in the norm because `𝒱(ψ₂')` is disjoint from `𝒱(ψ₁)` and from `𝒱(ψ₁')`. What remains is a mean value of four operators, and it is a product exactly and not only for large times, as `B*_{1,t} B'_{1,t} Ω` is a multiple of `Ω`. The formula for the evolution follows from the definition of `B_{j,t}`. By the scalar product the limit depends on `Ψ₁`, `Ψ₂` only.

## 4. Why one dimension first, and what is missing

For `D = 1` the two energies in the second order are `(θ²/ε)(2 ± 2 cos k)`, `k` modulo `π`, above `mesonMass`, with the velocities `∓ 2 (θ²/ε) sin k`. They are simple away from `k = π/2`, with a distance that is larger than the error `O(θ³/a²)` of the second order if `θ/a` is small, and the velocities fill intervals of the order `θ²/ε`. So there are many pairs `ψ₁`, `ψ₂` with disjoint velocities. For every `D` the second order has at the momentum `k` the eigenvalues `(θ²/ε)(2 D ± 2 |Σ_i cos k_i|)` and `0` above `mesonMass`, so the top of the band near `k = 0` is a simple eigenvalue, at a distance of about `4 D θ²/ε` from the others. There the energy is an analytic function of `k` by the implicit function theorem, without a theory of crossing levels. *This is on paper.* For `D ≥ 2` the argument is the same for momenta where the moving bands are isolated; the flat bands are not separated from each other by the second order, and nothing is said on them.

Missing in Lean, in this order:

1. the matrix `h` on `ℓ²(links)`. In Lean is the matrix of `H` in the frame of the `P h_l Ω`, which is almost orthogonal, up to the third order, with exponential decay (`LGT.YangMills.exists_meson_infinite_hopping`). In Lean is also that the energy depends on the momentum: the spectrum contains an interval of the length of about `2 D θ²/ε` (`LGT.YangMills.exists_meson_energy_band`, `D ≥ 1`), from Bloch matrices in this frame without an orthonormal basis. Missing is the orthonormal basis made of it, by `G^{-1/2}` for the matrix `G` of the scalar products, and the momenta. The errors of `G` and of the energies are of the order `θ/a` and `θ³/a²` *with* the factor `e^{-|l - l'|/8}`. So the remainder of `h(k)` and all its derivatives in `k` are of the order `θ³/a²`, and the velocity of the remainder is small against that of the second order, `θ²/a`;
2. the step E, the decay of the commutators. The steps A to C are in Lean for averaged operators `B` with a continuous kernel `ψ`, for an abstract unitary group with a gap and a band, with an unbounded generator: `B Ω` is in the band, `B* Ω = 0`, and `B₁* B₂ Ω` is a multiple of `Ω` (`ManyBody.UnitaryFlow.smear_vacuum_mem`, `adjoint_smear_vacuum`, `adjoint_smear_mem_span`), from the transfer of energy `ManyBody.UnitaryFlow.exists_mem_graph_smear`. The steps D and F are in Lean for operators `B_{j,t}` with `B_{j,t} Ω = Ψ_j`, with the decay of the commutators as a hypothesis (`ManyBody.exists_tendsto_two_particles`, `tendsto_two_particles_comm`, `tendsto_inner_two_particles`). The operators `B_{j,t}` of step D, the sums with the weights `e^{-ith} ψ_j`, are not yet in Lean;
3. the estimate of nonstationary phase for `e^{-ith} ψ`.

**The weakest point** is no longer the unbounded electric energy. It is the combination of 1 and 3. That the energies fill an interval is proved, so they are not all equal. That the energy is a smooth function of the momentum with velocities that fill an interval, which the claim needs in order not to be empty, is on paper.

Not claimed: that every state with the energy of two mesons is of this form, that the `S`-matrix differs from `1`, and any statement uniform in the lattice spacing. Two web searches for a rigorous scattering theory of lattice gauge theories at strong coupling found none. They found the theory for gapped spin systems ([BDN] and later work), results on one-particle states of weakly perturbed lattice systems without gauge fields, and expansions in the strong coupling for the scattering of mesons and glueballs without an estimate of the remainder. Except for [BDN] these papers were not read.
