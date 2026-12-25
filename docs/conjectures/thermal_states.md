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
* The bound grows like `β`. It says nothing about ground states.

## 2. The gauge-invariant states (paper argument, not in Lean)

Let `P` be the projection onto the gauge-invariant states and `ρ = P e^{-βH}/tr(P e^{-βH})`. The product `ρ_A ⊗ ρ_{Aᶜ}` is not gauge invariant, so it is not an allowed trial state. Let `k` run over the sectors of the gauge transformations at the boundary, with the weights `p_k` and the multiplicities `d_k`, and let `ρ̂_A^k`, `ρ̂_{Aᶜ}^k` be the normalized states of the two sides in the sector. The state `σ = ⊕_k p_k ρ̂_A^k ⊗ |Φ_k⟩⟨Φ_k| ⊗ ρ̂_{Aᶜ}^k`, `Φ_k` the maximally entangled invariant vector, is gauge invariant and has the marginals `ρ_A` and `ρ_{Aᶜ}`. Its entropy is `S(ρ_A) + S(ρ_{Aᶜ}) - H(p) - 2 Σ_k p_k log d_k`. The variational principle on the invariant subspace, which is in Lean, would give

`I(A : Aᶜ) ≤ 4 β N B |∂A| + H(p) + 2 Σ_k p_k log d_k`.

The last two terms are bounded by a constant times `|∂A|` if the mean electric energy of the links at the boundary is bounded. **Not in Lean:** the trial state, its entropy, and the bound of the mean energy.

## 3. Tensor networks for the Gibbs state (open)

The proposal is a cluster expansion of `e^{-τH}` for small `τ` in the bounded terms only, with `β = M τ`, and errors in the Schatten norm `‖·‖_M`, so that the unbounded electric energy does no harm. Nothing of this has been checked in Lean.

## 4. Other work

Two short searches of the web, not a survey, for thermal area laws with unbounded energies and for tensor networks of thermal lattice gauge theories. They found:

* arXiv:0704.3906, the thermal area law for bounded interactions;
* arXiv:2207.07760, a thermal area law for lattice bosons, the Bose–Hubbard model included, in any dimension. There the *hopping* across the cut is not bounded, which is harder than the case of section 1, where only the energies of the sites are;
* arXiv:2510.05823, the bound `2 β ‖H_∂A‖` for infinite spin and fermion lattices in the C*-algebraic setting. It also remarks (`arxiv-hmoriya-thermal-oct7-submissionfirst.tex`, line 715) that the argument in terms of density matrices holds on infinite-dimensional Hilbert spaces;
* arXiv:1406.2973, tensor networks for the Gibbs states of bounded local Hamiltonians in any dimension, and arXiv:1505.00279, numerical matrix product operators for the thermal Schwinger model.

They found no statement of section 1 for a non-abelian lattice gauge theory without a cutoff. The argument is the known one, and we claim no novelty for it.
