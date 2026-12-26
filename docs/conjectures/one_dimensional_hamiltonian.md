# Hamiltonian lattice gauge theory: two printed claims

Section 1: refuted in Lean for negative mass; for mass `m ≥ 0` partial paper arguments. Section 2: proved in Lean
except for the nondegeneracy of the positive eigenvalues. Line numbers are those of the TeX sources on arXiv.

## 1. Ordering of the charge sectors of the lattice Schwinger model

**Claim.** arXiv:2409.13510, `main.tex`, lines 375–379: "when μ=0 and θ=0, the lowest energy levels with different q
present a hierarchy, since non-zero q means there exists fermion or antifermion excitations and therefore have higher
energy. Thus, we conjecture that" `E_0^{(q)}(0,m,0) < E_0^{(q+1)}(0,m,0)` for `q ≥ 0` and
`E_0^{(q)}(0,m,0) < E_0^{(q-1)}(0,m,0)` for `q ≤ 0`. The check in the source is at `N = 10`, `m = g`, `a = 1/g`. The
conjecture is printed for general `m`, and the phase diagrams of the source include negative `m`.

The Hamiltonian (lines 124–132), with open ends, `J = g²a/2` and `w = 1/(2a)`, is

    H = J Σ_{j≤N-2} L_j² + (w/2) Σ_j (X_j X_{j+1} + Y_j Y_{j+1}) + (m/2) Σ_j (-1)^j Z_j,
    L_j = Σ_{i≤j} (Z_i + (-1)^i)/2.

**The claim is false for negative mass.** The last site has no link to its right, so a charge there has no field energy.

Proved in Lean, for the Hamiltonian `LGT.Schwinger.effectiveHamiltonian` of the library with the couplings above:

| Statement | Declaration (`LGTLean/Models/Schwinger/`) |
|---|---|
| `N = 10`, `a = 1/g`, `m = -(7/20) g`: `E^{(-1)} ≤ -(42/25) g < -(67/40) g ≤ E^{(0)}` | `chargeEnergy_neg_one_lt_zero_ten_sites` (`ChargeSectorsTenSites.lean`) |
| `N = 2`, `w > 0`, `J ≥ 0`: `E^{(0)} < E^{(-1)}` if and only if `m² + J m + w² > 0` | `chargeEnergy_zero_lt_neg_one_iff` (`ChargeSectors.lean`) |
| `N = 2`: the inequality fails for some `m` if and only if `J ≥ 2w`, that is `g a ≥ √2` | `exists_not_chargeEnergy_lt_iff` |
| every even `N`: `E^{(-1)} < E^{(0)}` if `w ≥ 0` and `w (N-1) < -m ≤ J/2` | `chargeEnergy_neg_one_lt_zero` |

The first row is the lattice of the source. The last row does not cover it, since there `w = J = g/2`.

*Ten sites.* If `v > 0` on a sector and `D v - w Σ v ≥ λ v`, with `D` the diagonal energy and the sum over the
configurations reached by one hop, then the lowest energy of the sector is at least `λ`; with `≤` for some `v ≥ 0` it is at most `λ`.
The two vectors have 252 and 210 integer entries, at most 1022 and 400, checked in the kernel in a few seconds. In floating
point `E^{(0)} = -1.65796 g` and `E^{(-1)} = -1.69314 g`.

*Every even `N`.* Put `μ = -m`. The state with every `L_j = 0` and the last spin reversed has charge `-1` and energy
`μN/2 - μ`. In the sector `q = 0`, a configuration with `Σ L_j² = r` differs from the configuration without field at no
more than `2r` sites, so its diagonal energy is at least `Jr + μN/2 - 2μr ≥ μN/2`. The hopping term has norm at most `w (N-1)`.

*Computation at `a = 1/g`, not proved.* On the grid `-0.8 ≤ m/g ≤ 0` in steps of `0.05`, `N = 6` shows no violation and `N = 8` shows
violations at `m/g = -0.4, -0.35, -0.3`.

### Mass `m ≥ 0`: open

This is probably the case that the authors had in mind. No violation was found, and there is no complete proof here. The
following are paper arguments, not formalized and not independently checked. Let `F(k)` be the lowest energy of
the neutral sector with the boundary field `k` on both sides, so that `F(0) = E^{(0)}`.

1. `E^{(q)}` is convex in `q`, for every `N` and `m`. In the path integral for the heights `L_j(τ)`, take a path of charge
   `q-1` and one of charge `q+1`, lower the second by one unit, and exchange the two on the component of the set where they are ordered as at the
   right end, with a shift by one unit. The hopping and mass weights are unchanged and the
   electric energy does not increase. Hence for `m ≥ 0` the conjecture is equivalent to `E^{(±1)} > E^{(0)}`.
2. `2 E^{(±1)} ≥ F(0) + F(±1)`, for every `N` and `m`, by the same exchange applied to a path and its reflection in space.
   So it is enough that `F(±1) ≥ F(0)`, with a strict inequality.
3. For `m = 0`, `F(±1) ≥ F(0)`, by monotonicity of the mean heights in the boundary values (the FKG inequality). This gives
   `E^{(±1)} ≥ E^{(0)}` for every `N`. The strict inequality was not written out.
4. For `m > w (N-1)`, `E^{(±1)} > E^{(0)}`: up to a common constant `E^{(0)} ≤ 0`, and a charged state contains a particle, so
   `E^{(±1)} ≥ m - w (N-1)`.

What is missing is `F(±1) > F(0)` for `0 < m ≤ w (N-1)`. Numerically it holds for even `N ≤ 10`, for nine values of `J/w` from
`0.003` to `50` and `m/w ∈ {0.02, 0.1, 0.3, 1, 3, 10}`. At `N = 2`, `m = 0` one has `F(-1) = F(0)`, and `E^{(-1)} > E^{(0)}` there by the exact formula.

**Earlier work.** arXiv:2411.01079, `apssamp.tex`, lines 125 and 204, observes that with open ends the state of lowest energy can
have nonzero charge for some parameters. It does not mention the conjecture. That the sectors can cross is therefore not new.

## 2. The seventh Casimir operator of the SU(3) trivalent vertex

**Claim.** arXiv:2407.19181, `part-1_arxiv-v2.tex`, lines 883–885, on `C_T = (T_A T_B)† T_A T_B`: "in all sectors we have
explored, we have confirmed the eigenvalues of C_T to be nondegenerate, and that the lowest eigenvalue is zero. […] We
believe these properties of C_T—nondegeneracy, and a lowest eigenvalue equal to zero—are applicable to any given (p,q)
sector, but we do not have a proof."

**The lowest eigenvalue is zero, and it is simple: proved in Lean for every sector**, in
`LGTLean/Models/SU3Vertex/SeventhCasimir.lean` (`LGT.SU3Vertex.isLeast_eigenvalue`, `finrank_sector_inf_ker`), on the harmonic
polynomials with the inner product of the source; record in `docs/conjectures/seventh_casimir.md`. A second proof was found on
the branch `claude/octonion-linearization` (commit 3909f2e5, not merged, since the library has one definition for each
object). It holds for every inner product on the sectors of the ring of the creation operators modulo `A†(I)·B†(I) = 0`: let `V_n` be a sector with naive basis
`A^k B^{n-k} v`, `0 ≤ k ≤ n`, where `A = L†₁₂L†₂₃L†₃₁`, `B = L†₂₁L†₃₂L†₁₃` and `v` is a fixed product of creation operators
on the vacuum. The special constraint of the source is `T_A† T_B† = A + B`. So `D = T_A† T_B†` maps `V_{n-1}` to `V_n` by
multiplication with `A + B`. It is injective, because the naive basis is linearly independent. On `V_n`,
`C_T = D D†`, which is positive with kernel the orthogonal complement of the range of `D`. That complement has dimension
`(n+1) - n = 1`. For `n = 0` the operator is zero on a space of dimension one. In particular the whole claim holds in sectors of dimension at most two
(`finrank_sector_inf_eigenspace_le_one`).

**Nondegeneracy of the positive eigenvalues is open.** Computation only, with the matrix elements of
arXiv:2512.11796, which reproduce the printed spectra of the sectors 111111, 222222 and 212121:

* no degenerate sector was found among random sectors of dimensions 3 to 7 and 9;
* in the families invariant under a reflection, the parities of the positive eigenvalues alternate in every sector tested
  (dimensions 3 to 8), including labels up to 3000 for dimensions 3 to 7;
* the smallest relative gap decreases quickly with the dimension, so floating-point agreement is weak evidence for
  large sectors.

No tridiagonal operator commuting with `C_T` was found in the naive basis, so the usual argument through Jacobi matrices does
not apply directly.
