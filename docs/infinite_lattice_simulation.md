# Simulating local physics of the untruncated theory in infinite volume

**The target.** A quantum computer simulates local physics of the untruncated nonabelian gauge
theory in infinite volume with resources that depend on the time and the accuracy only.

Tong, Albert, McClean, Preskill and Su bound the cutoff for the whole state, which grows with the
number of variables, and ask what is needed for local observables (arXiv:2110.06942,
`main_quantum.tex`, line 486).

## What is proved in Lean

For the pure gauge theory on `ℤ^d` with a compact group `G`, a continuous unitary representation
`D : G → U(n)` that defines the link variable, and
`H = Σ_x a_x E_x² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`, with the full link spaces `L²(G)` and
couplings `|β_p| ≤ B` of any size
(`LGTLean/Models/YangMills/InfiniteLatticeRegister.lean`, namespace
`LGT.YangMills.IsRepresentationBasis`). Every compact group has the basis of the link space that the
statements use (`exists_isRepresentationBasis`). The gauge groups `SU(N)` and `U(N)` in the
defining representation are included.

| Statement | Declaration |
|---|---|
| The dynamics `τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}` exists in the norm on the quasi-local operators, at every coupling | `tendsto_infiniteDynamics` |
| The matrix elements of `τ_t(X)`, `X` a local observable, are those of a finite matrix up to `ε`: the links in a ball of radius `R`, each with `E² ≤ C M²` | `norm_inner_infiniteDynamics_sub_matrix_le` with `δ = 0` |
| The same for a circuit of `N` steps, one gate for a link and one for a plaquette | `norm_inner_infiniteDynamics_sub_circuit_le`, `card_gates_le` |
| `R`, `M` and `N` depend on `T`, `ε`, the bounds of the couplings, the size of the support of `X` and the height of the initial states only | `exists_register_circuit` |
| Errors of size `δ` in every term of the simulator give at most `2T (2d-1) d (2R+1)^d δ` | `norm_inner_infiniteDynamics_sub_noisy_le` |

With `χ = 4 n (d-1) B`, an observable at distance at most `r`, and initial states of height `k`, the
sizes are explicit:

- `R = O(χT + r + log(1 + T/ε))`, and the ball has at most `d (2R+1)^d` links;
- `M = k + m`, `m = O(χT + log(R^d/ε))`;
- `N = O(T² (R^d (A C M² + χ))² / ε)` steps of the first-order formula, `|a_x| ≤ A`, with at most
  `2d - 1` gates for each link.

The electric couplings do not enter `R` and `M`. The proof has two parts. The electric energies are
on-site terms, so they do not enter the Lieb–Robinson bound, and the magnetic terms are bounded by
`2 n B`. The entries of the link variable raise `⌈√(E²/C)⌉` by at most one, for every compact group
(`LGTLean/Realization/CasimirCutoff.lean`), so the leakage above the cutoff is at most a term of the
exponential series. The general statement, for any sites with arbitrary on-site energies and a
potential of finite range that raises a height by at most one, is in
`LGTLean/Net/FiniteRangeRegister.lean` and `LGTLean/Net/RegisterCircuit.lean`.

For theories with fermions the statements are on finite lattices, with constants that do not depend
on the volume: `U(1)` (`LGTLean/Models/FluxMatter/LightConeSimulation.lean`) and `SU(2)`
(`LGTLean/Models/SU2Lattice/LightConeSimulation.lean`), with product formulas of any order and with
unbounded observables such as the electric energy.

## Correlation functions in the interacting vacuum

At strong coupling, `160 e N (d-1) |β| ≤ ρ c a` with `ρ < 1` (`IsUniformStrongCoupling`, `N` the
size of the matrices, `c` the gap of the electric energy of a link), and with constant couplings,
the vacuum `ω` in infinite volume can take the place of the initial states above
(`LGTLean/Models/YangMills/VacuumCorrelation.lean`, namespace `LGT.YangMills.IsLinkBasis`):

- `exists_isCutoffVacuum`: the ground vector `χ` of the Hamiltonian on the links of the box
  `[-L, L]^d` with heights at most `N` satisfies
  `|ω(O) - ⟨χ, O χ⟩| ≤ 8 (√2 e^{1/4})^{|A|} ‖O‖ (ρ^m + ρ^{N+1})` for `O` on the links in `A`, at a
  distance `m` from the boundary;
- `exists_register_vacuumCorrelation`: for given `T`, `ε`, a size `r` of the supports and a number
  `j` there are a box and cutoffs with
  `|ω(A τ_t(B)) - ⟨e^{-itH_reg} A† χ, B e^{-itH_reg} χ⟩| ≤ ε ‖A‖ ‖B‖` for `|t| ≤ T`. The explicit
  error is in `norm_vacuumCorrelation_sub_register_le`;
- `exists_height`: the assumptions on the heights hold for every compact matrix group.

`A†` has to raise the heights by at most `j`; `B` is arbitrary. The condition is proved for the
operators of the theory in `LGTLean/Models/YangMills/LoopHeights.lean`: a product of link variables
or a Wilson loop, and its adjoint, raises the height of a link by at most the number of its visits
(`raisesHeights_star_loopOperator`, `raisesHeights_star_lineOperator`), and a function of the
electric fields raises no height (`LGT.raisesHeights_star_of_diagonal`).
`exists_register_loopCorrelation` is the statement for two Wilson loops, without a hypothesis on
heights. The comparison of the vacua with and without the cutoff is
`LGTLean/Reduction/ProductVacuum/HeightCutoff.lean`: the iterates of the cluster equation agree up to
the order of the cutoff, and the Schwarz lemma turns this into `ρ^{N+1}`, uniformly in the volume.

The side of the box and the cutoff `N` are of the order `ℓ^d`, `ℓ = O(T + r + log(1/ε))`, because the
state is compared on the whole light cone. These sizes are explicit functions
(`LGTLean/Models/YangMills/RegisterSize.lean`: `boxRadius`, `boxMargin`, `registerCutoff`,
`trotterSteps`), and the errors for them add up to `ε` (`sum_errors_le`).

**The circuit** (`LGTLean/Models/YangMills/VacuumCorrelationCircuit.lean`), for `d ≥ 1` and `ε ≤ 1`:

- `exists_registerCorrelation`: for every contraction `W` with `‖e^{-itH_reg} - W‖ ≤ δ`,
  `|ω(A τ_t(B)) - ⟨W A† χ, B W χ⟩| ≤ (ε + 2δ) ‖A‖ ‖B‖`;
- `exists_circuit_vacuumCorrelation`: at fixed couplings, `d`, `r` and `j` there is a constant `K`
  with `L, M ≤ K (1 + T + log(1/ε))^d` and at most `K (1 + T + log(1/ε))^{3d² + 4d + 2} / ε` gates
  of the first-order product formula, and the error is at most `2ε ‖A‖ ‖B‖`. If every gate is
  replaced by a contraction at a distance of at most `η`, the error grows by `2 𝒩 η ‖A‖ ‖B‖`, `𝒩` the
  number of gates. For two Wilson loops: `exists_circuit_loopCorrelation`;
- `exists_noisy_vacuumCorrelation`: an error of at most `η` in every term of the Hamiltonian of the
  simulator adds `2 T (2d-1) d (2L+1)^d η ‖A‖ ‖B‖`.

The power of the number of gates is not optimal: it comes from the norms of all terms on a box whose
side is of the order `ℓ^d`. The preparation of `χ` on a quantum computer is not
included, strong coupling is a hypothesis, and the lattice spacing is fixed.

## What the correlation functions say about the mass gap

`H` is the self-adjoint Hamiltonian of the infinite lattice in the Hilbert space of `ω`, at strong
coupling. For a local operator `B` that raises the heights by a bounded amount, such as a Wilson
loop, let `h` be the average of the connected correlation function `ω(B† τ_t(B)) - |ω(B)|²` over the
difference of two times, each the sum of `n` independent exponential times of rate `μ`
(`LGTLean/Models/YangMills/GapFromRegister.lean`, `LGTLean/Net/CorrelationFilter.lean`).

- **Upper bound for the gap.** A gap `D` of `H` gives `h (1 + D²/μ²)^n ≤ ω(B† B) - |ω(B)|²`
  (`gapAverage_mul_le`). There is no assumption on the overlap of `B` with the lowest excitations.
- **From finitely many values of the register** (`exists_register_gap`): for every `ε` there are a
  step `τ`, a number `N` and a circuit on a finite register whose values at the times `(i-k)τ`,
  `i, k < N`, give `h` and `ω(B† B) - |ω(B)|²` up to `ε`. If the values `h'` and `g'` satisfy
  `g' + ε < (h' - ε)(1 + D²/μ²)^n`, then `H` has spectrum in `[(4/5) c a, D)`.
- **With a hypothesis on the overlap** the bound is close to the excitation energy: if the component
  of `B Ω - ω(B) Ω` in an invariant subspace of energies at most `e` has the norm squared `p`, then
  `p ≤ (1 + e²/μ²)^n (h' + ε)`. So `1 + D²/μ²` need not exceed `(1 + e²/μ²) (g/p)^{1/n}` with
  `g = ω(B† B) - |ω(B)|²`, up to the errors `ε`, and the last factor tends to `1` for large `n`.

**The limit** (`LGTLean/Models/YangMills/ChannelMass.lean`, `LGTLean/Net/ChannelMass.lean`). Let
`D_B` be the lowest energy that `B` creates from the vacuum: the largest `D` with `‖H x‖ ≥ D ‖x‖` on
the closed span of the vectors `e^{-itH}(B Ω - ω(B) Ω)`. Let `B Ω` not be a multiple of `Ω`. The
bounds `m_n = μ ((g/h_n)^{1/n} - 1)^{1/2}` decrease with `n` and converge to `D_B`
(`massBound_antitone`, `channelMass_le`, `tendsto_massBound`), with no assumption on overlaps. So for
every `ε` a finite number of values of a finite register gives `D_B` up to `ε`
(`exists_register_channelMass`).

- The gap of `H` is at most `D_B` (`gap_le_channelMass`). Whether they are equal, for example for a
  plaquette, is open here.
- This is not an efficient algorithm. `h_n` decreases exponentially in `n`, the errors must be small
  against it, and with a number of gates of the order `1/ε` the cost is exponential in `n`. The `n`
  needed for a given accuracy depends on the overlap, and the theorem gives only its existence.
- `B Ω` is not a multiple of `Ω` if the coupling is strong enough compared with the variance of `B` in
  the state without flux (`excitation_ne_zero_of_bare`). For a plaquette `W = tr U_p`
  the variance is one, and `W Ω` is not a multiple of `Ω` if `96 e N² ρ < 1`
  (`LGTLean/Models/YangMills/PlaquetteVariance.lean`, `excitation_plaquette_ne_zero`). The representation needs scalar
  commutant and no invariant vectors, which is proved for `SU(N)`, `N ≥ 2`. The constant is not optimal.

A lower bound for the gap cannot be read off from finitely many values: the overlap with the lowest
excitations may be arbitrarily small. The lower bound `(4/5) c a` is the theorem on the gap at
strong coupling. The numbers `τ` and `N` depend on `B` through the modulus of continuity of its
correlation function and are not explicit. The lattice spacing is fixed; this says nothing about the
continuum limit.

## What is not proved

- **Matter in infinite volume.** The Jordan–Wigner representation depends on an order of the
  vertices, and the net of even operators on an infinite lattice is not constructed here. By
  Grundling and Rudolph (below) the dynamics exists; the register is only expected.
- **Matter with a general compact group**, on finite lattices.
- **Elementary gates.** A gate is `e^{-iτh}` for a term `h` on one link or on the four links of a
  plaquette, with finite link spaces. Its synthesis from one- and two-qubit gates, and an explicit
  number of qubits, are not treated. The dimension of a link space with `E² ≤ C M²` is finite
  (`finite_linkHeight_le`), and no formula for it is proved.
- **State preparation, and other states.** The initial states are vectors of the register, extended
  by a fixed configuration of the representation basis outside. They have a bounded electric
  energy on every link of the ball. The interacting vacuum is treated at strong coupling only, by the
  ground vector of the register.
- **Gauge invariance** of the initial states is not assumed, and the circuit is not claimed to
  preserve it exactly.
- **Optimal numbers of steps.** The bound of `N` uses the norms of all terms.
- **The continuum limit.** The lattice spacing is fixed, and the bounds are not uniform in it.

## What is known

Searches of the web in December 2026, for volume-independent truncation in lattice gauge theory, for
work that follows arXiv:2110.06942, for the simulation of lattice bosons, and for the infinite-volume
dynamics of Hamiltonian lattice gauge theory, found the following.

- **The dynamics in infinite volume is known.** Grundling and Rudolph, arXiv:1512.06319, Theorem
  `GlobDynExist`, prove the norm limit of the local dynamics of Hamiltonian lattice QCD on `ℤ³`, with
  a connected compact gauge group. Nachtergaele and Sims, arXiv:1410.8174, Theorem `thm:existbd`,
  prove it for arbitrary on-site Hamiltonians and decaying bounded interactions, which covers the
  pure gauge theory. The Lean statement is a formalization of a known type of result; the first
  source has fermions, which are not included here.
- **Truncation.** arXiv:2110.06942 bounds the error of the whole state. Its leakage bound is the one
  used here for the links of the ball. Fang and Tong, arXiv:2611.26720, improve the dependence on
  the couplings for pure `U(1)` theory by a bound for low-lying eigenstates.
- **Bosons.** Kuwahara, Vu and Saito, arXiv:2206.14736, treat Bose–Hubbard models. Lemm and Siebert,
  arXiv:2611.41799, treat the lattice `φ⁴` model: they approximate the evolved local observable by one
  on `R ≥ C(1 + |t|)` sites with an error independent of the volume, on states of bounded energy
  (Theorem `thm:main`); the interactions there are unbounded, which is harder than the case here.
- The searches found no bound on the truncation of the links of a nonabelian gauge theory, for local
  observables, that is independent of the volume or holds in infinite volume. This says only what
  these searches returned. Each of the two parts of the proof is known, and their combination may be
  regarded as known to experts.

**The gap from correlation functions.** Searches of the web in December 2026, for energy gaps from real-time correlation
functions, filtered time series, quantum subspace methods, monotone effective masses and upper bounds for the gap in infinite
volume, found the following. The sources cited here were opened; the searches were not exhaustive.

- **Gaps from filtered time series are known.** Lee, Scott and Scarola, arXiv:2212.14039, multiply the time series by a
  filter such as `e^{-ηt}` and read the gap from a peak of the Fourier transform. Sun, Vilchez-Estevez, Vedral, Boothroyd and Kim,
  arXiv:2305.07649, sample the times of the evolution of observables from a probability distribution, and bound the time and
  the number of measurements for one transition energy (Proposition `prop:transition_energy`); the bound contains the
  coherence of the transition and its distance from the others. Averages over random times as in `gapAverage` are of this kind.
- **The mass gap from real time.** Bedaque, Murairi, Rupak and Simonyan, arXiv:2512.21282, propose to read the mass gap from the
  oscillation of one observable, for a lattice sigma model in 1+1 dimensions on quantum hardware and in simulations.
- **Upper bounds that converge.** In Euclidean time the effective mass is the power iteration for the transfer matrix
  (Wagman, arXiv:2406.20009). The bounds `m_n` are a power iteration as well, for the function `(1 + H²/μ²)^{-1}` of the
  Hamiltonian in place of the transfer matrix, and at real times. That such bounds decrease and converge is not a new idea.
- **Bounds in infinite volume.** Xu, Schötz, Wang, Magron, Klep, Fawzi and Renou, arXiv:2606.03836, treat lattice systems with
  finite-dimensional sites and finite-range interactions. A hierarchy of semidefinite programs gives certified upper bounds
  that decrease to the bulk gap (Theorem `thm:CompletenessSDPHierarchy`), without a ground state as an input. No general algorithm
  gives convergent lower bounds, and no convergent algorithm for upper bounds has a computable rate (Corollary
  `cor:BulkGapNoConvergenceRate`). This concerns all Hamiltonians of a class, and not a single model with a known gap. It agrees
  with the two restrictions above: the number `n` in `exists_register_channelMass` is not explicit, and there is no lower
  bound from finitely many values.
- The searches found no statement for the untruncated Kogut–Susskind Hamiltonian in infinite volume that derives an upper bound
  for the gap, or the mass in a channel, from the correlation functions of a finite register with an error bound. This says only
  what these searches returned. Its parts, a truncation, a filter and a variational bound, are each of a known type.
