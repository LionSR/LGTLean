# No long-range order at high temperature in Hamiltonian lattice gauge theory

**Status, 2026-12-26.** Proved in Lean, on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, without a cutoff of the links.

## 1. The statement

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` for a compact group of `N × N` matrices with canonical fermions, on a finite lattice whose plaquettes have at most four links, with at most `k` plaquettes and links at a vertex, and `M_v ≥ 0`. Let the state without fermions be gauge invariant, with `M_v = 0`. Let `ρ` be the Gibbs state on the gauge-invariant states at the temperature `T = 1/β₀`, and `m` the number of states of the matter at a vertex.

**Theorem** (`LGT.YangMills.IsLinkBasis.norm_covariance_le`). Let `ε₀ = (2¹⁴ (N + 1)(k + 1)(2m)⁸ e³²)⁻¹`. If

* `β₀ |β_p| ≤ ε₀`, `β₀ |t_e| ≤ ε₀`, and
* `Σ_{k ≠ vacuum} e^{-β₀ a₀ E_k} ≤ ε₀`, `a₀ ≤ a_e`, over the excited states of a link, with multiplicity,

then for even operators `A`, `B` of disjoint regions

`|ρ(A B) - ρ(A) ρ(B)| ≤ C ‖A‖ ‖B‖ e^{-dist(A, B)}`.

`C` depends on `m` and on the numbers of sites and vertices of the two regions, not on the volume, the masses, the signs of the couplings or the temperature. The operators need not be gauge invariant.

**On the torus** (`LGT.YangMills.IsLinkBasis.exists_covariance_le_torus`) the second condition is `T ≤ a/y₀`, and the window is

`θ/ε₀ ≤ T ≤ a/y₀`, `|t_e|, |β_p| ≤ θ`,

in every dimension. It is not empty for `θ ≤ (ε₀/y₀) a`, that is at strong coupling.

**With masses** (`LGT.YangMills.IsLinkBasis.exists_covariance_le_torus_mass`). The same holds for arbitrary real masses `M_v`, for example a staggered mass `M (-1)^v` of any size, with the same `ε₀`, `y₀` and `C`: the matter at a vertex is summed exactly, so its energies do not have to be small. For groups with determinants other than one, the vertices with a negative mass carry the usual background charge. The statement is on the decay of correlations in a finite volume. That the equilibrium state of the infinite system is unique is not stated.

**The staggered density** (`LGT.YangMills.exists_staggered_correlation_le_torus`). For `SU(N)`, `N ≥ 2`, massless quarks, even `L` and real `t_e`, `β_p` of any sign, the Gibbs state exists, `⟨s_v⟩ = 0` for `s_v = (-1)^v (2 n_v/N - 1)`, and `|⟨s_v s_w⟩| ≤ C(N) e^{-|v - w|}` for `v ≠ w`. The boundary conditions of `chiral_order_temperature.md` are included, since signs do not matter.

## 2. The proof

1. *Finitely many states of a site.* On the box `E ≤ Λ` the matrices of `H` and of the Gauss projections `P_v` commute, and the Gibbs state is the limit `Λ → ∞` (`LGT.IsThermalFamily.norm_expectation_sub_trace_le`). All constants below are independent of `Λ`.
2. *The Gauss law.* `P = Π_v P_v` with large, overlapping regions. If the links at `v` outside a set `F` are in the vacuum, `P_v` reduces to an operator on `v` and the links in `F`. So with all links in the vacuum `Tr (P e^{-βH₀})` is a product over the vertices. This is where a small weight of the excited links is needed: for `T ≫ a` the links are free and the Gauss laws of neighbouring vertices do not decouple in this way.
3. *Polymers.* `e^{-βH}` is expanded in the plaquettes and hopping terms and in the excited links. A set of polymers has as weight a trace over its vertices, divided by the factors of the empty vertices, and the weights are multiplicative for sets without a common vertex (`ManyBody.IsGaussSystem.cellWeight_union`). With the Jordan–Wigner strings this holds because the diagonal matrix elements of an even operator are local (`LGT.ProductVacuum.isTraceNet_fermionMatrixNet`). The parts of `e^{-βH}` with a given set of terms do not commute with `H₀`; their traces are bounded as for commuting terms (`Matrix.norm_trace_mul_sum_powerset_exp_le`, `ManyBody.norm_trace_mul_localPart_mul_le`).
4. *Decay.* The gas of disjoint sets with small activities, with the two operators as two more polymers (`LGT.ProductVacuum.IsSmallActivity.norm_mul_sub_mul_le`, `ManyBody.IsGaussSystem.norm_covariance_le`).
5. *The mean.* The charge conjugation, with signs on the two sublattices, commutes with `H` and changes the sign of `s_v`. The Gibbs state is unique (`LGT.IsThermalFamily.mean_eq_zero_of_exchange`).

## 3. What is not proved

* Nothing about `T < θ/ε₀`, in particular nothing about order. The conclusion "there is a phase transition" needs long-range order at a lower temperature, uniformly in the volume, for the same `θ/a`. That is the subject of `chiral_order_temperature.md`.
* Nothing about `T > a/y₀`. At `T ≫ a` the weight of the excited links is large.
* The numbers are not optimized. For `SU(3)` and `d = 2`, with the count `k = 12 d²` of the Lean proof, `ε₀` is of the order `10⁻³⁰`. The theorem says that a window exists, not where a transition is.
* Nothing about the continuum limit; the coupling is strong and the lattice spacing is fixed.
* The infinite volume. The bound is uniform in the volume, but no limit state is constructed.

## 4. Relation to the literature

*The method is standard.* For local Hamiltonians on spins and fermions with finitely many states of a site, the clustering of correlations above a universal temperature is Theorem `thm:clustering` (line 412) and, for fermions, Theorem `thm:clustering_fermions` (line 785) of Kliesch, Gogolin, Kastoryano, Riera and Eisert, arXiv:1309.0816v4. The Gauss law and the links with infinitely many states and an unbounded energy are not covered by it.

*The physics is known in the Euclidean formulation.* Tomboulis, arXiv:1304.4678v2, line 131, writes that an expansion in the spacelike part of the action "was first used in" Tomboulis and Yaffe, Comm. Math. Phys. 100, 313 (1985), "to rigorously prove the restoration of chiral symmetry in lattice gauge theories at large `T` (and `μ = 0`) for all values of the gauge coupling". That earlier paper was not opened here; this is the statement of the later one. It concerns the lattice in time as well as in space. The theorem above is for the Hamiltonian with continuous time, at strong coupling only.

Two web searches on 2026-12-26 found no proof of the decay of correlations for the Gibbs state of the Kogut–Susskind Hamiltonian on the gauge-invariant states without a cutoff. They were short, and no claim of priority is made.
