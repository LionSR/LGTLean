# Hamiltonian lattice gauge theory: two printed claims

Status: paper arguments and computation only. Nothing in this file is proved in Lean. Line numbers are those of the TeX
sources on arXiv.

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

* *`N = 2`, exact.* `E^{(-1)} = 0` and `E^{(0)} = J/2 - √((J/2+m)² + w²)`. The inequality for `q = 0` fails exactly when
  `m² + J m + w² ≤ 0`. This has solutions if and only if `J ≥ 2w`, that is `g a ≥ √2`.
* *Every even `N`, paper proof.* If `w ≥ 0` and `w (N-1) < -m ≤ J/2`, then `E^{(-1)} < E^{(0)}`. Put `μ = -m`. The state with
  every `L_j = 0` and the last spin reversed has charge `-1` and energy `μN/2 - μ`. In the sector `q = 0`, a configuration
  with `r` nonzero links differs from the configuration without field at no more than `2r` sites, so its diagonal energy is
  at least `Jr + μN/2 - 2μr ≥ μN/2`. The hopping term has norm at most `w (N-1)`.
* *At the source's spacing `a = 1/g`, computation.* At `m = -0.35 g`, in units of `g`:

  | N | E^{(0)} | E^{(-1)} |
  |---|---|---|
  | 8 | -1.30357 | -1.31663 |
  | 10 | -1.65796 | -1.69314 |

  For `N = 6` no violation was found on the grid `-0.8 ≤ m/g ≤ 0` in steps of `0.05`. For `N = 8` and `N = 10` the
  inequality `E^{(-1)} < E^{(0)}` was also certified in rational arithmetic, by a positive integer vector for the lower bound on
  `E^{(0)}` and a trial vector for the upper bound on `E^{(-1)}`.

No violation was found for `m ≥ 0` (`N ≤ 8`, five values of `g a` from `0.2` to `5`, `m a ≤ 6`). That case is open here.

**Earlier work.** arXiv:2411.01079, `apssamp.tex`, lines 125 and 204, observes that with open ends the state of lowest energy can
have nonzero charge for some parameters. It does not mention the conjecture. That the sectors can cross is therefore not new.

## 2. The seventh Casimir operator of the SU(3) trivalent vertex

**Claim.** arXiv:2407.19181, `part-1_arxiv-v2.tex`, lines 883–885, on `C_T = (T_A T_B)† T_A T_B`: "in all sectors we have
explored, we have confirmed the eigenvalues of C_T to be nondegenerate, and that the lowest eigenvalue is zero. […] We
believe these properties of C_T—nondegeneracy, and a lowest eigenvalue equal to zero—are applicable to any given (p,q)
sector, but we do not have a proof."

**The lowest eigenvalue is zero, and it is simple: paper proof, every sector.** Let `V_n` be a sector with naive basis
`A^k B^{n-k} v`, `0 ≤ k ≤ n`, where `A = L†₁₂L†₂₃L†₃₁`, `B = L†₂₁L†₃₂L†₁₃` and `v` is a fixed product of creation operators
on the vacuum. The special constraint of the source is `T_A† T_B† = A + B`. So `D = T_A† T_B†` maps `V_{n-1}` to `V_n` by
multiplication with `A + B`. It is injective, because the naive basis is linearly independent. On `V_n`,
`C_T = D D†`, which is positive with kernel the orthogonal complement of the range of `D`. That complement has dimension `(n+1) - n = 1`. For `n = 0` the operator is
zero on a space of dimension one. In particular the whole claim holds in sectors of dimension at most two.

**Nondegeneracy of the positive eigenvalues is open.** Computation only, with the matrix elements of
arXiv:2512.11796, which reproduce the printed spectra of the sectors 111111, 222222 and 212121:

* no degenerate sector was found among random sectors of dimensions 3 to 7 and 9;
* in the families invariant under a reflection, the parities of the positive eigenvalues alternate in every sector tested
  (dimensions 3 to 8), including labels up to 3000 for dimensions 3 to 7;
* the smallest relative gap decreases quickly with the dimension, so floating-point agreement is weak evidence for
  large sectors.

No tridiagonal operator commuting with `C_T` was found in the naive basis, so the usual argument through Jacobi matrices does
not apply directly.
