# The gap of `SU(N)` gauge theory with quarks on a ring at fractional filling

**Status, 2026-12-26.** Sections 1 and 2 are proved in Lean, for every `N ≥ 2`, every coupling and no cutoff of the links: `LGT.YangMills.MatterSites.IsRingDirection.gap_le_of_not_dvd` (`LGTLean/Models/YangMills/FillingGap.lean`) for a general lattice, `LGT.YangMills.exists_gap_le_torus_of_not_dvd` and `LGT.YangMills.exists_gap_le_ring_halfFilling` (`LGTLean/Examples/FillingGapTorus.lean`) for the torus. Section 3 is settled in [filling_index.md](filling_index.md).

## 1. Statement

Let a finite lattice have a periodic direction of length `L`: a coordinate `c(v)` in `ℤ/L` that the links along the direction raise by one and the others do not change, with no plaquette winding around it. Let

`H = Σ_e a_e E_e² + Σ_v m_v(n_v) + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

be invariant under a symmetry of the lattice that raises the coordinate by one. Let `S` be the number of the links along the direction, `|t_e| ≤ t₀` on them. Let `Ω` be a ground state, with the gap `Δ` on the gauge-invariant states with `Q` quarks. If `Q/(N L)`, the number of baryons for every step of the ring, is not an integer, then

`Δ ≤ 4 π² t₀ S/(N L²)`.

For a fixed cross section, `S = A L`, this is `4 π² t₀ A/(N L)`. The bound does not contain `a`, `β` and the on-site energies. A ground state with a gap on all gauge-invariant states has a definite `Q` (`LGT.YangMills.MatterSites.exists_mem_numberSubspace`), so the bound holds for it too. In one space dimension at half filling, `2 Q = N L`, it is `4 π² |t|/(N L)`.

**Without a condition on the filling.** On a ring of even length, for massless quarks and a real amplitude `t`, a charge conjugation commutes with `H` and maps `Q` quarks to `N L - Q`. So a ground state with a gap `Δ > 0` on all gauge-invariant states has `2 Q = N L` (`LGT.YangMills.IsLinkBasis.two_mul_eq_of_isGappedGroundStateOn`, on every lattice with two colours), and `Δ ≤ 4 π² |t|/(N L)` for every `N ≥ 2`, `a` and `t` (`LGT.YangMills.exists_gap_le_ring`, `LGTLean/Examples/HalfFillingRing.lean`).

The usual signs of massless staggered fermions, `(-1)^{x_0 + ⋯ + x_{μ-1}}`, do not depend on the last coordinate, so that the translation in the last direction is allowed. A staggered mass is not invariant under one step. For two steps the filling at half filling is an integer and the theorem says nothing, as it must: a staggered mass opens a gap.

**What it does not say.** `Δ` is the distance to the next energy, which may be that of a second vacuum. At strong coupling, `N ≥ 3`, this happens on the ring: there are two vacua with an exponentially small splitting and a gap above them ([massless_quarks_gap.md](massless_quarks_gap.md)). The two theorems agree. The bound here holds at every coupling and excludes a unique vacuum with a gap that is uniform in `L`.

## 2. Proof

The twist is the product of `q^{c(v) n_v}`, `q = e^{2πi/(N L)}`, and of the translations by the center element `Z = e^{2πi/N}` of the links that cross from `L - 1` to `0`. All hopping terms along the direction get the phase `q⁻¹`, all others and the plaquettes the phase one. So `W* H W + W H W* - 2 H = 2 (cos(2π/(N L)) - 1) Σ_{e along} T_e`, which bounds the energy without a condition on the current. The translation maps `W` to `W G q^{-Q}` with a gauge transformation `G` (`Z` at the vertices with `c = 0`), so `⟨Ω, W Ω⟩ = 0` if `q^Q ≠ 1`. The Jordan–Wigner signs play no role: only the unitary symmetry that permutes the sites with the sign of the reordering is used.

Without the center the twist per link would be `2π/L`, with the condition that `Q/L` is not an integer; on gauge-invariant states of `SU(N)` with one quark multiplet per vertex, at half filling and even `N` this would be empty.

This is the argument of Lieb, Schultz and Mattis for spin chains, applied to gauge-invariant states. Two web searches (2026-12-26) found related work on anomalies of Hamiltonian staggered fermions and on `SU(N)` chains and Kondo lattices, and no statement of this bound for a lattice gauge theory with quarks. That is no claim that it is new.

## 3. More than one dimension

**Settled for a unique ground state** in [filling_index.md](filling_index.md), in Lean for every dimension and every coupling, by an index argument in place of the twist discussed here. What follows is the record of the question.

With `L^{D-1}` sites in the cross section `S` is of order `L^D`, and the bound does not tend to zero for `D ≥ 2`. For spin systems with `SU(2)` symmetry and an odd number of spins `1/2` in the cross section Hastings, arXiv:cond-mat/0305505v6, `lsmlong.tex`, lines 63–87, states a gap of at most `c log(L)/L`. The proof uses a bound of Lieb–Robinson type and the assumed gap. Here it would need

- a propagation bound for the untruncated links, which the library has for the interaction picture of the electric energy;
- a quasi-adiabatic insertion of the flux in the baryon number, in place of the twist;
- an odd cross section: at half filling `Q/(N L) = L^{D-1}/2` is not an integer only for odd `L^{D-1}`, while staggered signs on a torus need even lengths across. A cross section of odd size with open boundaries, or another filling, is allowed.
