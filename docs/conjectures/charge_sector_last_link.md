# The ordering of the charge sectors without the energy of the last link

Status: paper proof, partly with certificates in rational arithmetic; not formalized. It was checked independently by a second reader.
Notation and the exchange inequalities are those of `charge_sector_ordering.md`.

## Why this model

arXiv:2409.13510 conjectures `E(q) < E(q+1)` for `q ≥ 0` and `E(q) < E(q-1)` for `q ≤ 0`. The Hamiltonian printed
there (`main.tex`, lines 124–132, and again in the appendix, lines 601 and 623) has the electric energy `J L_j²` on
the links `j = 0, …, N-2`. For it the half `q ≤ 0` fails for some negative masses. The numbers of the source's figure
of the energies (`N = 10`, `m = g`, `a = 1/g`), as read off the figure in another session, are not those of the
printed Hamiltonian. They are those of the Hamiltonian without the energy of the last link, `j = 0, …, N-3`.
Excitation energies in units of `g`:

| `q` | -3 | -2 | -1 | 1 | 2 | 3 |
|---|---|---|---|---|---|---|
| read off the figure | 6.43 | 2.75 | 1.08 | 1.15 | 3.33 | 8.5 |
| without the last link | 6.464 | 2.783 | 1.097 | 1.192 | 3.373 | 8.554 |
| printed Hamiltonian | 8.444 | 3.263 | 1.083 | 1.673 | 5.354 | 13.034 |

Let `E'(q)` be the lowest energies without the last link, `N` even, `J, w > 0`.

## Result

**Theorem.** For every even `N`:

1. `E'(q) < E'(q+1)` for `0 ≤ q < N/2`, for every real `m`, if `J ≥ w`;
2. `E'(-q) < E'(-q-1)` for `0 ≤ q < N/2`, for every real `m`, if `J ≥ 3w/2` or `J = w`.

At `a = 1/g`, `J = w`. So for the Hamiltonian that reproduces the source's figure, at its lattice spacing, the
conjecture holds for every even `N` and every real mass.

**Numerically**, by exact diagonalization, there is no violation for even `N ≤ 8`, `J/w` between `0.02` and `40`, and
`N = 10`, `J/w = 0.1, 1, 5`, on grids of `m` of both signs. The case of small `J/w` is open.

## Proof

**Convexity.** `2 E'(q) ≤ E'(q-1) + E'(q+1)`. The proof of (a) uses the same weights for all four chains, and holds
for any weights `≥ 0`. So it is enough that `E'(±1) > E'(0)`.

For `N = 2` there is no electric energy: `E'(±1) = m` and `E'(0) = m - √(m² + w²)`. Let `N ≥ 4`, and let `E`, `F =
E(0)` be the energies of the chain on `N - 2` sites with the printed Hamiltonian, all links counted.

**Bounds for the shorter chain, for every real `m`.** `E(1) ≥ F + J/2` and `E(2) ≥ F + J` (Theorem 1, in Lean). `E(-1)
≥ F - J/2` and `E(-2) ≥ F - J`: exchange with shift a path `-1→-1` with its glide `1→1`, as in (c). Now the cost on
each of the two end links can increase, by at most `J`: from `P ∈ {-1, 0}` to `P + 1`, and if the two paths differ by
exactly one there, the result on this link is `1` in place of `0`. (The difference has only a weak sign on these
links.) So `F(-1) ≥ F(0) - J`, and `2 E(-1) ≥ F(0) + F(-1)` gives the first bound. The second one follows by
convexity.

**Upper bound.** `E'(0) ≤ F + m - √(m² + w²)`: the ground state of the shorter chain times that of the last two sites,
with `L_{N-3} = 0`.

**Lower bound.** In the sector `±1` separate the values of `(L_{N-3}, L_{N-2})`. There are four of them. A hop on one
of these two links has norm at most `w`, and the diagonal blocks are bounded by the shorter chain, the cost `J
L²_{N-3}` and the particles on the last two sites. So `E'(±1) - F` is at least the lowest eigenvalue of the symmetric
tridiagonal `4 × 4` matrix with `-w` beside the diagonal and with the diagonal

    q = 1:   (0,1): m,   (1,1): 3J/2,   (1,2): 3J/2 + 2m,   (2,2): 5J + m;
    q = -1:  (0,0): m,   (-1,0): J/2 + 2m,   (-1,-1): J/2,   (-2,-1): 3J + m.

It remains that this matrix minus `m - √(m² + w²)` is positive. Put `w = 1` and `u = √(m² + 1) - m`, which takes every
positive value; then `√(m² + 1) + m = 1/u`. The leading minors are rational functions of `u`. By Sturm's theorem, in
exact arithmetic, they have no zero and are positive

* for `q = 1`, `J = 1` and every `u > 0`;
* for `q = -1`, `J = 3/2` and every `u > 0`;
* for `q = -1`, `J = 1` and `m ≥ 1/2` or `m ≤ -7/4`.

The diagonal increases with `J`, so the first two extend to larger `J`.

**The case `q = -1`, `J = w`, `-7/4 ≤ m/w ≤ 1/2`.** Use the certificates of section 7 of `charge_sector_ordering.md`
with `r = 3`. The core is a chain on `N - 3` sites with all links counted, so the bounds `a_x` are the same. In
`H_{-1}`, `H_0` and in the trial states for `s = 2, 4` the energy of the last link is omitted, and `F_{N-s} ≥ E'(0) -
t_s` by the product trial state. Three certificates cover `[-7/4, -3/4]`, `[-3/4, -1/4]` and `[-1/4, 1/2]`. The matrix
`M` is linear in `m`, so it is checked at the ends. ∎

The certificates are in `charge_sector_certificates.json`: `pairs` lists the path to `-1` and the path to `0`, each as
its heights from the cut to the end; `C` is the matrix of the map times `denominator`; `trial2`, `trial4` are the
amplitudes of the trial states on the spin configurations in lexicographic order of the occupied sites. The conditions
`C > 0`, `P > 0` and `M > 0` were verified in rational arithmetic by a second program that reads only this file.
