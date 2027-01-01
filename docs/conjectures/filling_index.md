# `SU(N)` with quarks at fractional filling: no unique gapped ground state, in every dimension

**Status, 2026-12-26.** Sections 1 and 4 are proved in Lean, for every `N ≥ 2`, every dimension, every coupling and no cutoff of the links. They answer the question of section 3 of [filling_gap.md](filling_gap.md). Section 5 contains remarks only.

## 1. Statement

Let a finite lattice have a periodic direction of length `L`: a coordinate of the vertices in `ℤ/L` that the links along the direction raise by one and the others do not change. The cross section is arbitrary. Let

`H = Σ_e a_e E_e² + Σ_v m_v(n_v) + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

be invariant under a symmetry of the lattice that raises the coordinate by one, with `|β_p|, |t_e| ≤ β₀`. Let `Ω` be a ground state with `Q` quarks and with the gap `Δ` on the gauge-invariant states. Then

`|e^{2πi Q/(N L)} - 1| ≤ C (|E| + |V| + 1) e^{-c L^{1/2}}`.

`C` and `c` depend on `N`, `Δ`, `β₀` and the local geometry only. They do not depend on the electric couplings, the on-site energies, `L` and the cross section.

`Q/(N L)` is the number of baryons for every step. If it is not an integer, the left side is at least `4/(N L)`. So on the torus `(ℤ/L)^d` there is an `L₀(N, d, β₀, Δ)` such that **for `L ≥ L₀` a ground state with the gap `Δ` has `N L ∣ Q`**.

| Statement | Declaration |
|---|---|
| A ring with a conserved charge, no gauge theory | `LGT.ChargeEnds.exists_norm_exp_meanCharge_sub_one_le` (`LGTLean/Reduction/RingFilling.lean`) |
| Every compact matrix group, every lattice with a periodic direction | `LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_sub_one_le` (`LGTLean/Examples/FillingIndex.lean`) |
| Several vacua, no gauge theory | `LGT.ChargeEnds.exists_norm_exp_sum_meanCharge_sub_one_le` (`LGTLean/Reduction/RingVacua.lean`) |
| Several vacua, every compact matrix group | `LGT.YangMills.IsLinkBasis.exists_norm_exp_card_mul_filling_sub_one_le` (`LGTLean/Examples/FillingIndex.lean`) |
| Several vacua, `SU(N)` on `(ℤ/L)^d` | `LGT.YangMills.IsLinkBasis.exists_dvd_card_mul_of_gap_torus` (`LGTLean/Examples/FillingIndexTorus.lean`) |
| `SU(N)` on `(ℤ/L)^d` | `LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_torus_le`, `LGT.YangMills.IsLinkBasis.exists_dvd_of_gap_torus` (`LGTLean/Examples/FillingIndexTorus.lean`) |

**Hypotheses.** The gap above one ground state on the gauge-invariant states is a hypothesis. The other conditions are on the lattice and the couplings; the torus satisfies them.

## 2. What it says and what it does not say

- It excludes a unique ground state with a gap that is uniform in `L`. It does not decide between a gap that tends to zero and several nearly degenerate vacua, and it proves no gap.
- Compared with [filling_gap.md](filling_gap.md): there the bound `Δ ≤ 4 π² t₀ S/(N L²)` is explicit and strong for a fixed cross section, but it does not tend to zero on `(ℤ/L)^d` for `d ≥ 2`. Here the dimension does not matter, but `L₀` is not explicit in the statement and depends on the magnetic coupling.
- Half filling, `2 Q = N L^d`: `Q/(N L) = L^{d-1}/2`. For `d ≥ 2` and even `L` this is an integer, and the theorem says nothing. In particular it says nothing about massless staggered quarks at half filling on an even torus of dimension `d ≥ 2`. For odd `L` and even `N` it applies, but the usual staggered signs do not fit on that torus. A cross section of odd size with open boundaries, with staggered signs and an even length `L`, satisfies the conditions of the general theorem; this instance is not written out in Lean.
- A staggered mass is not invariant under one step. For two steps the filling at half filling is an integer, as it must be.

## 3. Proof

The argument is that of the index of Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351v3, `thm:main` (lines 419–424), with the application to translations (lines 815–829). There it is for finite systems of spins, bounded local terms and a charge with integer values. The changes needed here are the following.

1. *Unbounded electric energy.* The propagation bounds are those for the interaction picture of the on-site energies; the constants do not contain them.
2. *Gap on the gauge-invariant states only.* The ground state is an eigenvector of the filtered charge, because the charge preserves these states; clustering with the gap on them only holds if one of the two operators is gauge invariant, and both are.
3. *Quarks in place of baryons.* For the number `n` of the quarks of one step, `e^{-2πi n/N}` is not one. On gauge-invariant states the Gauss law makes it a product of translations by the center element on the links that enter and that leave the step (`LGT.YangMills.MatterSites.twist_step`). These two operators are moved to the two ends of an arc, and the argument goes through with them.
4. *Fermions.* All operators in the proof are even, so that the net of the even operators has commuting algebras for disjoint regions. The translation contains the sign of the reordering of the vertices.

In outline: let `Γ` be an arc of length `L/2` and `Q_Γ` its charge. The filtered charge is `Q_Γ + K₋ + K₊` up to `e^{-c L^{1/2}}`, with `K_±` near the ends, and has `Ω` as an eigenvector with the eigenvalue `⟨Q_Γ⟩`. So `e^{-iφ⟨Q_Γ⟩}` is nearly `⟨M₋ M₊⟩`, and nearly `⟨M₋⟩⟨M₊⟩` by clustering. For the arc without its first step `M₊` is the same operator and `M₋` is translated by one step. The two phases agree, and their quotient is `e^{-iφν}` with the charge `ν` of one step.

The bound of the clustering is linear in the number of the sites of one region, so the number of the sites enters the final bound linearly.

One web search (2026-12-26) found no statement of this kind for an `SU(N)` lattice gauge theory with quarks. That is no claim that it is new.

## 4. Several vacua

Let `q` orthonormal eigenstates among the gauge-invariant states with `Q` quarks have energies in `[E₀, E₀ + δ]`, and let all other such states have energies of at least `E₀ + Δ`, with `Δ - 2 δ ≥ 2 s > 0`. Then

`|e^{2πi q Q/(N L)} - 1| ≤ q! q² C (|E| + |V| + 1) e^{-c L^{1/2}}`

with `C`, `c` as before, with `s` in place of `Δ`. So on `(ℤ/L)^d`, for `L ≥ L₀(N, d, β₀, s, q)`, **the number `q` of the vacua is a multiple of the denominator of `Q/(N L)`**.

- The gap is needed only among the states with `Q` quarks. States with another number of quarks may have any energy.
- The splitting `δ` need not be small, only less than `Δ/2`. In particular it need not vanish for large `L`.
- There is no condition on local order parameters. The vacua may be distinguished by one, as in a crystal, or not, as in a topologically ordered phase.
- The number `q` is fixed while `L` grows: `L₀` depends on `q`.

*Proof.* This is the argument of arXiv:2001.06458v3, `thm:Index` (lines 416–424), `cor:LSM` (lines 778–786), for spins with bounded terms and a charge with integer values. Let `W` be the span of the vacua and `P` its projection. The filtered charge maps `W` to `W`. The two operators `M₋`, `M₊` at the ends of the arc need not preserve `W`, not even nearly. What is needed is that `P M₋ M₊ P` is nearly `P M₋ P M₊ P`, that is, clustering relative to `W`. Then `det(P M₋ P) det(P M₊ P)` on `W` is nearly `e^{-iφ tr_W Q_Γ}`. For the arc without its first step the second determinant is the same, and so is the first, because the translation acts on `W` as a unitary matrix. The quotient is `e^{-iφ q Q/L}`.

*The clustering* is `LGT.FluxTail.IsGappedGroundSpaceOn.norm_inner_mul_highPart_le_exp` (`LGTLean/Reduction/LowSpaceClustering.lean`), the analogue of `prop:clustering` of that paper (lines 356–364). The proof here avoids the smooth step function of the energy, whose Fourier transform is singular: `1/(ε + it)` and `1/(ε - it)` select the two signs of the frequencies, and their sum is the Poisson kernel, which tends to a delta function (`LGTLean/Net/PoissonFilter.lean`). So no spectral theorem for the unbounded Hamiltonian is used.

**Consistency with massless quarks.** At strong coupling, `N ≥ 3`, half filling, there are two vacua with a gap above them ([massless_quarks_gap.md](massless_quarks_gap.md)). On a ring `Q/(N L) = 1/2`, so that the theorem requires an even number of vacua: `q = 2` is the smallest possible one. For a cross section with an odd number of vertices, `Q/(N L)` is a half-integer, with the same conclusion. On the torus `(ℤ/L)^D` with even `L` and `D ≥ 2` it is an integer, and the theorem gives no condition. The two vacua there are not required by it.

## 5. Remarks on a finite density of baryons

These are consequences in words of section 4 and expectations, no further theorems.

- At a fixed number `ν = p/r` of baryons per layer, in lowest terms, there are three possibilities for large `L`: no gap that is uniform in `L`, a number of vacua that is a multiple of `r`, or a number of vacua that grows with `L`. The first includes a superfluid of baryons and a Fermi liquid, the second a crystal of baryons, with `r` positions, and a topologically ordered phase.
- The statement holds at every coupling, so also in the regime of strong coupling, where the effective model of the baryons is a model of hard-core particles (`N` even) or fermions (`N` odd) with short-range interactions. It does not say which possibility occurs there.
- For a density `ρ` of baryons per vertex on `(ℤ/L)^d`, `ν = ρ L^{d-1}`. If `L` is a multiple of the denominator of `ρ`, `ν` is an integer for `d ≥ 2`, and the theorem is empty. It has content for lattices whose cross section does not fit the density, for example with an odd number of vertices at half filling.
