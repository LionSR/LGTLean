# String breaking in the static potential of `SU(N)` with quarks, at zero temperature

Status: proved in Lean for a staggered mass, `LGT.YangMills.exists_quark_string_breaking` in `LGTLean/Examples/QuarkStringBreaking.lean`.
No search of the literature was made, and no claim of novelty.

## 1. The statement

`SU(N)`, `N ≥ 2`, quarks in the defining representation, the hypercubic torus of dimension `d ≥ 1` and side `L`, no cutoff,
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.) + Σ_x m_x ψ†_x ψ_x + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, `|β_p|, |t_e| ≤ θ`, `m_x = ± M` with
opposite signs at neighbours (`L` even). `σ = a C_F`, `Δ = min(σ, M)`, `r` the distance of `x` and `y`. If `256 e N d θ ≤ Δ`, then

`(1 - 64 e N d θ/Δ) min(σ r, 2M) ≤ E(x, y) - E₀ ≤ min(σ r, 2M + 2σ + 16 N d θ)`.

The constants do not depend on `L`, `r` or the ratio `M/σ`. No condition `M ≥ y₀ σ` is needed.

## 2. The proof

1. *Lower bound* (`IsWeaklyCoupled.add_min_mul_le_minMaxValue_static`), for masses of any signs with `|m_x| ≥ M`. The cluster expansion for a product
   vacuum with gaps of different sizes gives, for a sector of a charge that is preserved by the terms, `E - E₀ ≥ (1 - const θ/Δ)` times the least
   bare energy of its configurations. The charge is the character of a central element at every vertex. The charges of all vertices add up
   to zero, so one excited vertex alone carries none; then the central flux leads from `x` to `y` through at least `r` links.
2. *The string* (`minMaxValue_pair_le_string`), at every coupling and for every matter: `W(p)_{ij} Ψ`. The cross term of the electric energy
   contains `tr T_a = 0`.
3. *The broken string* (`pairEnergy_le_broken`). Switch off the hopping terms at `x'` and `y'`. Then the ground state has these vertices in their
   lowest states, and a hole at `x'` and a fermion at `y'`, joined to the static charges by strings, cost exactly their masses and the
   electric energy of the strings.

## 3. The constant `2M + C'`

A static quark needs a hole, which costs `M` only where `m_x < 0`; a static antiquark needs a fermion, which costs `M` only where `m_x > 0`.
At a vertex of the other sublattice the screening by its own fermions costs `(N - 1) M`. The trial state uses a neighbour and one link
instead, hence `2σ`. If `x` is filled and `y` empty, `pairEnergy_le_broken` with paths of length zero gives `2M + 16 N d θ`.

Open: masses of one sign. The lower bound holds, but the upper bound `2M + C'` is not proved. There is then no hole; a static quark screened
by `N - 1` quarks and a static antiquark by one give a trial state of bare energy `N M`, equal to `2M` for `N = 2` only. This is not a statement
about the true energy at large distances.

The two regimes `σ r ≤ 2M` and `σ r ≥ 2M` are stated separately in `LGT.YangMills.staticEnergy_staggered_regimes`. A vertex with a baryon has
charge zero modulo `N`; it is excited but does not screen, and step 1 covers it.

## 4. Not proved

* Anything outside of strong coupling except the two upper bounds by a string and by `2N(M + 8dθ)` (`staticEnergy_specialUnitary_pair_le`).
* The shape of the crossover near `r = 2M/σ` beyond the two bounds, and the second level there.
* The time in which a string breaks: `string_lifetime.md`.
