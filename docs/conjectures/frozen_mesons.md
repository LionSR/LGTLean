# Confinement freezes long mesons in one dimension

Status: **in Lean**, `LGT.YangMills.exists_frozen_meson_specialUnitary` (`LGTLean/Examples/FrozenMeson.lean`). The recursion is that of [`string_lifetime.md`](string_lifetime.md), section 4, with two changes (section 4 below). The statements of section 5 are paper arguments.

## 1. Setting and claim

`SU(N)`, `N ≥ 2`, on the open chain, staggered quarks, no static charges, no cutoff, `H = H₀ + Σ_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`, `|t_e| ≤ θ`, `H₀ = a Σ_e E_e² + M Σ_v n_v`, with `n_v` the deviation of the number of fermions from the filling, which is `0` or `N` at each vertex.
The *bare meson* `Ω` has one hole at a full vertex `y₁`, one quark at an empty vertex `y₂`, `|y₂ - y₁| = ℓ`, the fundamental flux (or its conjugate) between them and nothing else; it is gauge invariant, and unique up to a factor. With a filling that alternates, `ℓ` is odd; the theorem holds for every filling with a full vertex at one end and an empty one at the other.

**Theorem.** There are `x₀, c > 0` and `v, K ≥ 0` that depend on `N` only, such that for `0 < θ ≤ x₀ a C_F`, `M ≥ 0` and every `ℓ ≥ 1` there is a gauge-invariant unit vector `Φ` with, for all times `s ≥ 0` and with `X = e^{-c min(M/(a C_F), a C_F/θ, ℓ)}`,

* the probability that the hole is not at `y₁`, that the quark is not at `y₂`, or that a given link has left its representation in `Ω`, is at most `K (θ/(a C_F) + θ s (1 + v θ s) X)`;
* the mean of a gauge-invariant operator `B` on a set `Y` that conserves the number of fermions and is even changes by at most `K (|Y| + 1)² θ s (1 + v θ s) X ‖B‖`.

So a long meson neither breaks nor shrinks nor moves before a time that is exponentially long. Its energy is not a local minimum: `Ω` can go down in energy by moving a quark inwards, but no other local change takes this energy up.

## 2. The energy of a local change

Let `X` be an **interval** of links and vertices that does not contain both `y₁` and `y₂`, with `a C_F (|X ∩ S| + 1) ≤ M`, `S` the links between `y₁` and `y₂`. Let a gauge-invariant operator on `X` that conserves the number of fermions act on a state that has in `X` the labels of `Ω` and singlets at the vertices all of whose occupied legs are in `X` (section 3). Then the result has in `X` the labels of `Ω`, or its energy differs from that of `Ω` by at least `a C_F` **in absolute value**.

*Proof.* Let `Q = Σ_{v ∈ X} (number of quarks - number of holes)`. It is conserved, and it is `0`, `-1` or `1`. If `Σ_X n_v` grows, the energy grows by at least `M - a C_F |X ∩ S| ≥ a C_F`. It cannot decrease, since `Σ_X n_v ≥ |Q|`. Let it be unchanged.

*`Q = 0`.* There are no quarks in `X`. At every vertex between two links in `X` the state is invariant, so the two links have the same representation. If `X` is outside the meson, a vertex next to its first link shows that the representation is trivial. Inside the meson the representation at the end of `X` is preserved. So nothing has changed.

*`Q = -1`.* There is one hole in `X`, at a vertex `y'`, and `y₁ ∈ X`. The links on the left of `y'` are trivial, from the left end of `X` on. At `y'` the hole and the link on its right form a singlet, so this link has the fundamental representation, and so have the following ones up to the end of `X`. The energy changes by `a C_F (y₁ - y')`. If `y' = y₁`, nothing has changed. The case `Q = 1` is the same from the right. ∎

* **Which representations a quark can have.** At a vertex with `n_v = 1` the matter is `N` (one fermion at an empty vertex) or `N̄` (one hole at a full vertex). Other antisymmetric powers have `n_v ≥ 2`, and cost at least `M` more. For `N = 2` a hole and a quark have the same representation; they are distinguished by the conserved number of fermions.
* **The first hop is blocked.** The neighbour of a quark at an empty vertex is a full vertex, so a quark does not hop by one link. It moves by two links, by the creation of a pair on the next link but one step ahead and the annihilation of its hole, at the second order, `θ²/M`. So `y' - y₁` is even for an alternating filling, and the energy changes by at least `2 a C_F`. The bound does not use this, and the condition `θ ≤ x₀ a C_F` is stronger than what perturbation theory suggests.
* **Adjoint flux on the links next to `X`**: only the singlets at the vertices inside `X` are used, not the state outside.

## 3. The projections

`Π_X` is the projection on the labels of `Ω` in `X` and on the vectors that are invariant under the rotations restricted to `X` at each vertex `v` whose occupied legs in `Ω` are all in `X`, or all outside. The occupied legs are the matter at `y₁`, `y₂` and the ends of the links of `S`. For `X ∋ y₁` with the first link this contains the singlet of the hole and the link.

In the recursion one needs `Π_X T Ω = c Ω` for a gauge-invariant `T` on `X`. This follows without a study of the ends of `X`: `Π_X T Ω` is gauge invariant and has the labels of `Ω` everywhere, and there is only one such vector.

## 4. Two changes in the recursion (in Lean)

1. **The sign.** The inverse `F(E) = 1/(E - E_X)` is used for `|E - E_X| ≥ g`. Nothing else in the recursion uses the sign of the change.
2. **Only connected sets.** The statement of section 2 is false for a set `X = {near y₁} ∪ {near y₂}` of a few sites: both ends can move in the same direction, with `ΔH₀ = 0`. Such sets have to be excluded. The terms of the Hamiltonian are on intervals, and the recursion forms unions of sets that meet, so all terms are on intervals, and an interval with both ends has more than `ℓ` sites. This is where `ℓ` enters.

## 5. Why `ℓ` enters, and what is false (on paper)

**A short meson moves as a whole, but slower than one could think.** The shift of both ends has `ΔH₀ = 0`. It is not a process of a fixed order in the hopping. The energy of the string is the sum of two terms, one for each end, `a C_F y₂ - a C_F y₁`. If the two ends are far from each other, their hops commute, and the two orders of the hops have the intermediate energies `+` and `-`; the amplitudes cancel. The same holds in every order in which the process does not connect the two ends. So the amplitude is at least of an order proportional to `ℓ`, in agreement with the bound. For two kinks in the Ising chain, arXiv:1911.07877 finds the time `(ℓ!)² ℓ^{-3/2} ξ^{-2ℓ+1}/g`, `ξ = g/h` (`arxiv_v2.tex`, eq. `Tdel`), by the same mechanism.

**In `D ≥ 2` the statement is false for the bare straight meson**, already without plaquettes. Let the quark be at `y`, the string start with the link from `y` to `y + e₁`, and let the quark move to `y + e₁ + e₂`. The new string goes from `y + e₁ + e₂` to `y + e₁` and on along the old one, and has the same length. So `ΔH₀ = 0`. The amplitude is of the second order: a pair is created on the link from `y + e₁` to `y + e₁ + e₂`, and its hole takes the quark at `y`. There is one such process at this order, so nothing cancels. With the plaquettes there are more resonances, for example a move of the quark by two links inwards together with a step of the string to the side. With static charges at the ends the string is metastable (`string_lifetime.md`), so it is the motion of the ends that is lost.

**One static charge and one quark** (`D = 1`): the same argument with one end only. There is no set that contains two movable ends, so `ℓ` does not enter in `X`.

**Without flux** a hole or a quark would move freely with the amplitude `θ²/M`, but on the gauge-invariant states it always has flux at its side.

## 6. What is known

Slow dynamics by confinement is known in spin chains and Abelian models. arXiv:1604.03571 (abstract): confinement of the excitations suppresses the light cone after a quench in the Ising chain with a longitudinal field. arXiv:1806.09674 (abstract): suppression of transport between domains in the same chain, by numerical simulation and an effective description. arXiv:1911.07877 relates this to Stark localization, also for lattice gauge theories in one dimension; it adapts rigorous results on prethermalization to get that the number of particles is conserved for a time exponentially long in the mass (`arxiv_v2.tex`, lines 503–515), and computes the localization of two kinks for the effective Hamiltonian. This is a derivation for the Ising chain and the lattice Schwinger model.

A search on 2026-12-26 (four queries on confinement, frozen or localized mesons, exponentially long times and non-Abelian lattice gauge theory) found no theorem for a non-Abelian gauge group, and no bound for the positions of the quarks that holds for the full Hamiltonian without a cutoff.

## 7. In Lean, and open

| Step | File |
|---|---|
| The recursion with `\|ΔH₀\| ≥ g` and a family of sets | `Reduction/GappedReference{,State,Dynamics}.lean` |
| The projections, for the string and the meson | `Models/YangMills/ReferenceSpace.lean` |
| Two colour indices at a vertex, Schur's lemma | `Models/YangMills/{VertexLegs,VertexLabels}.lean` |
| One quark and one hole | `Models/YangMills/QuarkClasses.lean` |
| The energy of a local change (section 2) | `Examples/{MesonLabels,MesonGap}.lean`, `LGT.YangMills.MatterSites.meson_gap` |
| The bare meson, its uniqueness (section 3) | `Examples/MesonVector.lean` |
| The reference state and the theorem | `Examples/{MesonReference,FrozenMeson}.lean` |

Open: a quench from the bare meson; several mesons; one static charge and one quark; the amplitude with which a short meson moves; a proof that the straight meson in `D ≥ 2` moves at the time scale `M/θ²`.
