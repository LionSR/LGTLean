# Thermal states of lattice gauge theories

At a temperature above zero no gap is needed for an area law. This note states what is proved in Lean for the Gibbs states of the Kogut–Susskind Hamiltonian, what is a paper argument, and what is open.

## 1. The mutual information on all states (in Lean)

Let `H = u + T` on `ℓ²(X × Y)`, with a function `u(x, y) = u_X(x) + u_Y(y) ≥ 0` that is not bounded, and `T = S_X ⊗ 1 + 1 ⊗ S_Y + C` bounded and self-adjoint. Let `ρ` be the Gibbs state at the inverse temperature `β > 0`. Then

`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖` in `[0, ∞]` (`LGT.IsThermalFamily.marginalEntropy_add_le`).

* **The formulation.** No trace class operators are used. A Gibbs state is given by an orthonormal family of eigenvectors `ψ_k` of `u + T` with the weights `p_k = e^{-β λ_k}/z` (`LGT.IsThermalFamily`), its entropy is `Σ_k η(p_k)`, and the entropy of a part is that of the family of the vectors `√p_k ψ_k(y, ·)`. There is no limit of cutoffs in the statement or in the proof.
* **The proof** is the variational principle (`LGT.IsThermalFamily.tsum_negMulLog_le`) with the trial state `ρ_X ⊗ ρ_Y`. It is the argument of arXiv:0704.3906v2 (`MIPRL.tex`, lines 248–270). The function `u` has the same mean value in both states, also if this value is infinite.
* **Existence.** If `Σ_x e^{-β u(x)} < ∞` the Gibbs state exists for every bounded self-adjoint `T`, and on every closed subspace that is invariant under `T` and the bounded functions of `u` (`LGT.exists_isThermalFamily`).
* For matrices the statement is also proved with the von Neumann entropy (`ManyBody.cutInformation_le`), and the variational principle for the Gibbs state on a subspace (`ManyBody.IsSubspaceGibbs.vonNeumannEntropy_sub_le`).

**The gauge theory** (`LGT.YangMills.IsLinkBasis.exists_thermalState`, for `SU(N)` `LGT.YangMills.exists_thermalState_specialUnitary`). For every `g ≠ 0`, for masses of either sign and any size, zero included, for `|t_e| ≤ t₀`, on every finite lattice and for every `β > 0`, without a cutoff, the entropy of the Gibbs state is finite, and for every set `A` of vertices

`I(A : Aᶜ) ≤ 4 β N max(1/(2g²), t₀) |∂A|`,

with `∂A` the plaquettes and hopping terms that act on both parts.

* The Hilbert space is that of all states of the links and the vertices, **not only the gauge-invariant ones**.
* The region of `A` consists of the vertices of `A` and the links that begin there. The entropies are those of the sites in the Jordan–Wigner order in which `A` comes first. In this order the terms on either side of the cut are operators on this side (`LGT.YangMills.MatterSites.IsFermionMatter.fermionCoupling_mem_region`): in a term on `Aᶜ` the parts of the strings on `A` cancel.
* In Lean every site carries an idle factor, a link space with the energy `(g²/2) E²` at a vertex and a matter space with the energy zero at a link, on which the interaction does not act. The Gibbs state is a product with the states of these factors, and each of them is on one side of the cut. So they add to the three entropies and not to the mutual information. This last remark is not a theorem in Lean.
* The bound grows like `β`. It says nothing about ground states.

## 2. The gauge-invariant states (in Lean)

Let `ρ` be the Gibbs state on the gauge-invariant states, `ρ = P e^{-βH}/tr(P e^{-βH})` with the projection `P` onto them. The region of a set `A` of vertices is here `A` with *all* links that touch `A`. Let `F_A` be the links across the cut, with one end in `A`, and `∂A` the plaquettes and hopping terms that act on both parts.

**The theorem** (`LGT.YangMills.exists_physicalThermalState_specialUnitary`). For `SU(N)`, `N ≥ 2`, on the torus `(ℤ_L)^d`, for every `g ≠ 0` and `β > 0`, without a cutoff, for masses `|m_v| ≤ m₀` of either sign and `|t_e| ≤ t₀` with a period `ℓ` that divides `L`, the Gibbs state exists, has finite entropy, and

`I(A : Aᶜ) ≤ C (|∂A| + |F_A|)` for every set `A` of vertices.

`C` depends on `N`, `d`, `ℓ`, `g`, `β`, `m₀` and `t₀`, and not on `L` or `A`. Nothing is assumed about the state. For a compact group and any lattice with enough symmetries: `LGT.YangMills.IsLinkBasis.exists_physicalThermalState`. As in section 1 the entropies are those of the sites in the order in which `A` comes first, and `C` grows as the temperature goes to zero.

**Staggered quarks with flavours and a chemical potential** (`LGT.YangMills.exists_physicalThermalState_staggered`, `Examples/StaggeredFlavours.lean`). The same for `N_f ≥ 1` flavours with the masses `(-1)^v M_f - μ_f` on `(ℤ_L)^d`, `L` even, with amplitudes of period two that do not depend on the flavour: `ρ = P e^{-β(H₀ - Σ_f μ_f Q_f)}/Z`, with the number `Q_f` of the fermions of the flavour `f`. `C` is uniform in `M_f`, `μ_f` and `t_e` within given bounds. Masses `m_{vf}` of any period: `LGT.YangMills.exists_physicalThermalState_flavours`. There is no hypothesis on the state.

**The idle factors do not enter.** The physical states have every idle factor in its idle state (`LGT.YangMills.MatterSites.physicalSubspace`), and the eigenvalue equation in the theorem is that of `H` itself, with the energies `LGT.YangMills.MatterLattice.latticeEnergy` of the links and the matter. So the three entropies are those of the gauge theory, unlike in section 1.

**The steps.**

1. *The trial state.* The product `ρ_A ⊗ ρ_{Aᶜ}` is not gauge invariant, so it is not allowed. Let `k` run over the sectors of the gauge transformations, with the weights `p_k` and the multiplicities `d_k`, and let `σ = ⊕_k p_k ρ̂_A^k ⊗ |Φ_k⟩⟨Φ_k| ⊗ ρ̂_{Aᶜ}^k` with the maximally entangled invariant vectors `Φ_k`. It is gauge invariant and has the marginals of `ρ`. The variational principle gives `I(A : Aᶜ) ≤ 2 β ‖C‖ + H(p) + 2 Σ_k p_k log d_k` (`LGT.IsThermalFamily.marginalEntropy_add_le_of_symmetry`). In Lean the sectors of the two sides are those of one symmetry `U ⊕ V̄` of `ℓ²(X ⊕ Y)`, so that they match (`LGT.commute_partSymmetry_iff`).
2. *The boundary terms.* A gauge transformation at a vertex outside `A` acts on the region of `A` through the links of `F_A` alone. So `H(p) + Σ_k p_k log d_k ≤ S(ρ_{F_A})` (`LGT.tsum_sector_le_of_separator`), and **`I(A : Aᶜ) ≤ 2 β ‖C‖ + 2 S(ρ_{F_A})`** (`LGT.YangMills.MatterSites.IsFermionMatter.thermal_physical_siteEntropy_add_le`). This step holds on every finite lattice, without a symmetry.
3. *The entropy of the links* is at most `(β/2) Σ_{e ∈ F_A} tr(ρ u_e) + |F_A| log z(β/2)`, with the energy `u_e` and the partition function `z` of a link (`LGT.siteEntropy_le_of_energy`).
4. *The mean energy.* `β tr(ρH) + log Z = S(ρ) ≤ (β/2) tr(ρu) + log Z_u(β/2)`, and `-log Z ≤ β ⟨χ, Hχ⟩` for a gauge-invariant state `χ` without flux. So the mean total energy is at most a constant times the volume (`LGT.IsThermalFamily.mean_potential_le`). The Gibbs state is unique, so it is invariant under the translations, and the mean energy of each link is bounded (`LGT.YangMills.IsLinkBasis.mean_link_energy_le`).

**Not proved:** a bound uniform in `β`; a bound without a symmetry of the lattice, where step 4 bounds the mean energy only on average over the links.

## 3. Tensor networks for the Gibbs state (paper argument, not in Lean)

**Claim.** Let `H = u + Σ_{p ∈ 𝒫} T_p` on a finite lattice with `n = |𝒫|` terms, `‖T_p‖ ≤ J`, every term acting on at most a fixed number of sites and touching at most `Δ` others, and the energies `u = Σ_s u_s ≥ 0` of the links and vertices not bounded. Let `P` be the projection onto the gauge-invariant states, `ρ = P e^{-βH}/Z_P`, `Z_P = tr(P e^{-βH})`. For every `β > 0` and `0 < ε < 1` there is a positive gauge-invariant operator `ρ̃` with `‖ρ̃ - ρ‖₁ ≤ ε` that is a projected entangled pair operator with bond dimension at most

`exp(C (1 + β) log(n (1 + β)/ε) · log(n (1 + β)/ε))`,

`C` independent of the size of the lattice, of `β` and of `ε`. So it is quasi-polynomial in `n/ε`, at every coupling and temperature. For fermions the network is a graded one: the `T_p` are even and local as operators of the fermions, and nothing else changes.

**1. Schatten norms.** Let `β = M τ` with `M` even and `K = e^{-τH}`. `P` commutes with `K`, so `‖P K‖_M^M = Z_P`. If `K̂` commutes with `P` and `‖P(K - K̂)‖_M ≤ δ Z_P^{1/M}`, then by Hölder's inequality `‖P K^M - P K̂^M‖₁ ≤ ((1 + δ)^M - 1) Z_P`. So `δ = ε/(4M)` is enough. If `K̂` is self-adjoint, `P K̂^M ≥ 0`.

**2. Clusters.** For `Y ⊆ 𝒫` let `W_Y = Σ_{X ⊆ Y} (-1)^{|Y \ X|} e^{-τ(u + T_X)}`, so that `K = Σ_Y W_Y`. `W_Y` is a product over the connected components of `Y`, with `e^{-τ u_s}` on the other sites. Let `K̃` be the sum over the `Y` with all components of at most `ℓ` terms. By inclusion and exclusion over the sets `S` of large components, which do not touch each other,

`K - K̃ = - Σ_{S ≠ ∅} (-1)^{|S|} (⊗_{C ∈ S} W_C) ⊗ e^{-τ H_S}`,

`H_S` the Hamiltonian of the other sites with the terms that touch no `C ∈ S`.

**3. The unbounded energies do no harm.** Expand the `W_C` in the terms `T_p`, `p ∈ C`, around `H₀ = u_C + H_S`. A term of order `k` is an integral over `s_0 + … + s_k = τ` of products `e^{-s_0 H₀} T e^{-s_1 H₀} T ⋯ e^{-s_k H₀}`, in which every `p ∈ C` occurs. All factors are gauge invariant. Hölder's inequality with the exponents `M τ/s_j`, whose inverses add up to `1/M`, gives the norm

`‖P (⋯)‖_M ≤ J^k ∏_j (tr P e^{-β H₀})^{s_j/(Mτ)} = J^k (tr P e^{-β H₀})^{1/M}`.

No norm of `u` appears. `H₀` differs from `H` by at most `(Δ + 1) Σ_C |C|` terms, so by the monotonicity of the eigenvalues on the range of `P` one has `tr P e^{-βH₀} ≤ e^{βJ(Δ+1) Σ|C|} Z_P`. The `M`-th root replaces `β` by `τ` here. Therefore

`‖P (⊗_{C ∈ S} W_C) ⊗ e^{-τH_S}‖_M ≤ Z_P^{1/M} ∏_{C ∈ S} w^{|C|}`, `w = (e^{τJ} - 1) e^{τJ(Δ+1)}`.

There are at most `n (eΔ)^k` connected sets of `k` terms. If `τ ≤ τ₀(J, Δ)` is such that `eΔ w ≤ 1/2`, then `‖P(K - K̃)‖_M ≤ (exp(n 2^{-ℓ}) - 1) Z_P^{1/M}`, and `ℓ = O(log(n M/ε))` is enough. `τ₀` depends on neither `n` nor `β`, so `M = O(1 + β)`.

*The projection `P` is needed inside the norms*: `Z_P/Z` can be exponentially small in the volume, so an estimate relative to `Z = tr e^{-βH}` would not be enough.

**4. The cutoff of the electric field.** Let `Q_s` be the projection of a link onto the representations of height at most `h`, where a link variable changes the height by at most one and `u_s ≥ c h²` above it. `Q = ⊗ Q_s` commutes with the gauge transformations. Let `K̂ = Q K̃ Q`. To bound `P (1 - Q_s) K̃`, sum over the component `C` that contains `s` and expand `W_C` as in step 3. If a term of order `k ≤ h/2` has the height at least `h` at one end, it has at least `h/2` at all times, which gives a factor `e^{-τ c h²/8}` if half of `u_s` is given up. The terms of order `k > h/2` give a factor `2^{-h/2}` for small `τ`. Giving up half of `u_s` costs the factor `(tr P e^{-β(H₀ - u_s/2)}/tr P e^{-βH₀})^{1/M} ≤ e^{O(n)}`: the numerator is at most `e^{βJn}` times the product of the partition functions of the sites at `β/2`, and the denominator is at least `e^{-O((1 + β) n)}` by a gauge-invariant state without flux. So `h = O(√n + log(nM/ε))` is enough, for a fixed `τ`, and a link has at most `D₀ = poly(n, log(M/ε))` states. *This step is crude.* With a bound of `⟨e^{β u_s/2}⟩` that is uniform in the volume, `h` would be logarithmic, and the second logarithm in the bond dimension would become a double logarithm. For the mean of `u_s` a uniform bound is proved (section 2), but not for this exponential moment.

**5. The network.** `K̂` is a sum over families of small clusters that do not touch each other. The bonds at a site carry the cluster that contains it, one of at most `ℓ (eΔ)^ℓ`, and the operator `Q W_C Q` of this cluster, which acts on `O(ℓ)` sites with at most `D₀` states and is a network on `C` with bond dimension `D₀^{O(ℓ)}`. So `K̂` has the bond dimension `exp(O(ℓ log D₀))`, and `K̂^M` its `M`-th power. The projection `P Q = ∏_v P_v Q` is a network with bond dimension `poly(D₀)`. This is the claim, with `ρ̃ = P K̂^M / tr(P K̂^M)`. ∎

**What this is not.** It is not a statement about ground states: `M` grows like `β`. No efficient contraction is claimed. None of it has been checked in Lean; the finite-dimensional method for bounded Hamiltonians is that of cluster expansions, see arXiv:1406.2973 for its use there. What is needed in Lean first is Hölder's inequality for Schatten norms with several factors, which was not found in Mathlib, and the expansion of step 2.

## 4. Other work

Two short searches of the web, not a survey, for thermal area laws with unbounded energies and for tensor networks of thermal lattice gauge theories. They found:

* arXiv:0704.3906, the thermal area law for bounded interactions;
* arXiv:2207.07760, a thermal area law for lattice bosons, the Bose–Hubbard model included, in any dimension. There the *hopping* across the cut is not bounded, which is harder than the case of section 1, where only the energies of the sites are;
* arXiv:2510.05823, the bound `2 β ‖H_∂A‖` for infinite spin and fermion lattices in the C*-algebraic setting. It also remarks (`arxiv-hmoriya-thermal-oct7-submissionfirst.tex`, line 715) that the argument in terms of density matrices holds on infinite-dimensional Hilbert spaces;
* arXiv:1406.2973, tensor networks for the Gibbs states of bounded local Hamiltonians in any dimension, and arXiv:1505.00279, numerical matrix product operators for the thermal Schwinger model.

They found no statement of section 1 for a non-abelian lattice gauge theory without a cutoff. The argument is the known one, and we claim no novelty for it.
