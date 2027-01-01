# A bare string after a quench

Status: **proved in Lean** for links with a bounded electric energy and for averages over the lattice. The bound for a single link and the compact group without a cutoff are open.

## 1. The question

The theorems on long-lived strings (`string_lifetime_chain.md`, `LGT.FiniteGroupFermion.exists_dressing_quarkNumber`) start in a state that differs from the bare string by a small local change at every site.
An experiment with a quantum simulator starts in the bare string: no quarks, electric flux on the links, a product state in the flux basis. What does the evolution with the full Hamiltonian do to it?

## 2. What is proved

`H = M Σ_v n_v + H_g + V` on a finite lattice, `n_v` the number of quarks at `v`, `H_g` the electric energy and the plaquettes, `V` the hopping. `J` is the strength of `H_g + V` at a vertex, `θ` the one of `V` alone,
`λ₁` a multiple of `J`, and `M ≥ λ₁`. The initial state is any state without quarks. With `ε(t) = (1 + 3 J |t|) e^{-(ln 2) M/λ₁}` and the number `N` of colours:

1. `|V|⁻¹ Σ_v ⟨n_v⟩_t ≤ 96 π² N (θ/M)² + 16 (J/M) ε(t)` (`LGT.FiniteGroupFermion.IsQuenchCoupling.sum_excitationNumber_le`; without gauge theory `ManyBody.IsHeavySystem.sum_number_le`).
2. The mean of `H_g` changes by at most `(4π + 192 π² N) θ²/M + 32 J ε(t)` for each vertex, if `4πθ ≤ M` (`…norm_gaugeEnergy_sub_le`, `ManyBody.IsHeavySystem.norm_sum_commuting_sub_le`).
3. Without plaquettes, with the electric energy `a` for every link with flux, and flux on every link at the start: the mean number of links without flux is at most `(|V|/a)` times the bound of 2 (`…sum_noFlux_le`). On the open chain
   with explicit constants: `LGT.FiniteGroupFermion.sum_noFlux_chain_le`.

*Proof.* Let `Y` be the unitary of the local Schrieffer–Wolff transformation of the best order. (a) `Σ_v Y* n_v Y` is conserved up to `|V| (J/M) ε(t)`. No light cone enters, since the sum of all `n_v` commutes with the effective Hamiltonian.
(b) `n_v = b_v²`, and `‖Y* b_v Y - b_v‖ ≤ 4π (θ/M) ‖b_v‖`. In a state with `⟨n_v⟩ = 0` this gives `⟨Y* n_v Y⟩ ≤ 2 (4πθ/M)² N`, of the second order, and in every state `⟨n_v⟩ ≤ 2 ⟨Y* n_v Y⟩ + 2 (4πθ/M)² N`. This is 1.
(c) `⟨H⟩` is conserved. A hop changes the number of fermions at its ends, so it has no matrix elements between states without quarks there, and `|⟨V_e⟩| ≤ ‖V_e‖ (2 √q + q)` with the probability `q` of a quark at the ends. With 1 this gives 2.
(d) In 3 the start has the largest possible energy of the links. So a link without flux cannot be balanced by another one. ∎

## 3. Points that were checked

- **`θ/M` in place of `J/M`.** Only the part of the terms that does not commute with the number of quarks enters the first order of `Y`. So the terms that do not depend on the time contain `θ` alone.
- **The size of the second term.** The change of `H_g` for each vertex is of the order `θ²/M`, that of an energy in second-order perturbation theory. It is small in relation to the energy `a` of a link if `θ² ≪ a M`. Since `J ≥ a` up to a constant, the condition `M ≥ λ₁` is
  already `M ≥ const (a + θ)`.
- **What is trivial.** The conservation of the energy alone gives `|V|⁻¹ Σ_v ⟨n_v⟩_t ≤ 2J/M` for *all* times (`ManyBody.norm_flow_charge_sub_le_of_terms`). But then `M` times the density is of the order `J`, and nothing follows for the string. The second order in 1 is needed.
- **Only averages.** The dressed quarks move, and their number is conserved only in total. The argument does not exclude that the quarks created in a large volume meet at one vertex. For a single vertex the same steps give, on paper, a bound with the volume of the light cone,
  of the order `((1 + v t)^D θ/M)²`, which says nothing at long times. In the same way, for a short string in a large volume 1 and 2 are statements on the whole volume, dominated by the fluctuations of the vacuum. They say something on the string if it fills a fixed fraction of the lattice, as in 3.
- **General groups.** If the string does not have the largest energy of a link, 2 does not give 3: links without flux could be balanced by a few links with a higher flux. **One more idea is needed there.** With a cutoff at the flux of the string the balance is again impossible, and
  `ManyBody.IsHeavySystem.sum_lowered_le` applies; the truncated models are not worked out.
- **`D ≥ 2`.** Only the sum of the electric energy and the plaquettes is controlled.

## 4. Literature

A short search, no claim of completeness and none of priority. The slow breaking of strings at a large mass is argued with an effective Hamiltonian in arXiv:1911.07877, with a time scale that is exponentially long in the mass and with numerical results; it refers to the theory of prethermalization.
In the main text no bound of the number of the pairs or of the energy of the string was found. The transformation `Y` and its estimates are those of arXiv:1509.05386; the statements 1–3 are not in that source.

## 5. Open

- A bound for a single link, or for a string in a large volume.
- 3 for every group and every string.
- The compact group without a cutoff: the electric energy of a link is unbounded and enters `J`.
