# `SU(2)_k` gauge theories as `k → ∞`

Source: T. V. Zache, D. González-Cuadra and P. Zoller, *Quantum and classical spin network
algorithms for q-deformed Kogut–Susskind gauge theories*, arXiv:2304.02527. The labels below are
those of its TeX source.

## The claim

> To be explicit, we focus on SU(2)_k gauge theories, that are controlled by the deformation
> parameter k and converge to the standard SU(2) Kogut-Susskind model as k → ∞.

The source supports this by an exact treatment of one plaquette and by numerical results. It gives no
mode of convergence. The Hamiltonian (equation `eq:KS`) is

`H = g²/(2a) ∑_ℓ E_ℓ² - 1/(2a g²) ∑_□ (U_□ + U_□†)`

in the spin network basis of a trivalent lattice, obtained from the square lattice by splitting every
vertex. `E_ℓ² = j (j + 1)` for every `k`, not a `q`-analogue, and only the links of the original
lattice carry it. The matrix elements of `U_□` are products of `F`-matrices of `SU(2)_k` over the six
corners (equation `eq:plaquette`), and the spins satisfy the fusion constraints of level `k`.

## Result

The claim is true for the low spectrum on every finite trivalent lattice, for all `g ≠ 0`, `a > 0`:

1. For every `n`, the `n`-th smallest eigenvalue of the `SU(2)_k` Hamiltonian on the admissible
   labellings tends to the `n`-th min–max value of the `SU(2)` Hamiltonian.
2. If the two lowest min–max values of the `SU(2)` Hamiltonian differ, normalized ground states of the
   `SU(2)_k` Hamiltonians converge in `ℓ²`, after multiplication by phases, to a unit vector `ψ` that
   satisfies the eigenvalue equation of the `SU(2)` Hamiltonian.

Both hold on every subset of the labellings, for example for given fluxes through the boundary.

## Proof

- `[n] = sin(π n/(k+2)) / sin(π/(k+2)) → n`, so by the Racah formula every `F`-matrix element
  converges for fixed spins.
- An `F`-matrix element with a spin `1/2` has a single term in the Racah formula. Its square is a
  quotient such as `[x+1][x+y+z+2] / ([x+z+1][x+y+2])`, and the identity
  `[u+w][v+w] = [u][v] + [w][u+v+w]` shows that it is at most `1`, for all `k`. Hence the matrix
  elements of `U_□` are at most `1` in absolute value, and by Schur's test the magnetic term is
  bounded uniformly in `k`.
- The electric energy does not depend on `k`, and finitely many admissible labellings lie below every
  level: a link without electric energy is bounded through the triangle inequality.
- A state of bounded energy is therefore supported, up to a small error uniform in `k`, on a fixed
  finite set of labellings, where the Hamiltonians converge as matrices. This gives the min–max values.
- Two unit vectors with energies at most `μ₀ + δ` agree up to a phase and an error
  `√(8 δ / (μ₁ - μ₀))`. This gives the ground states.

## Proved in Lean

The files contain no `sorry`.

- `LGTLean/Realization/QSixJ.lean`: `qNum`, `qSixJ`, `qF`, `suF`; `tendsto_qNum`, `tendsto_qSixJ`
  (to `TauCeti.SU2.sixJ`), `tendsto_qF`.
- `LGTLean/Realization/QSixJHalf.lean`: `qF_half_sq_up_up` and the three other cases,
  `abs_qF_half_le_one`, `abs_suF_half_le_one`.
- `LGTLean/Examples/MinMaxLimit.lean`: `LGT.Compression.IsConfiningLimit.tendsto_minMaxValue`, the
  abstract convergence theorem. The diagonal terms may depend on the index.
- `LGTLean/Examples/MinMaxGroundState.lean`: `IsUniqueGroundState`, `exists_isUniqueGroundState`,
  `IsUniqueGroundState.sum_eq` (the eigenvalue equation), `IsConfiningLimit.exists_phase_tendsto`.
- `LGTLean/Models/QKogutSusskind/Defs.lean`: `SpinNetworkLattice`, `qHamiltonian`, `hamiltonian`.
- `LGTLean/Models/QKogutSusskind/Lattices.lean`: `squareLattice`, the periodic square lattice with
  split vertices; `singlePlaquette`, with `qPlaquetteAmp_singlePlaquette`, the matrix elements `1` of
  the source.
- `LGTLean/Examples/QKogutSusskindLimit.lean`: in `LGT.QDeformed.SpinNetworkLattice`,
  `tendsto_minMaxValue_qHamiltonian`, `eventually_abs_eigenvalues_sub_lt` (result 1) and
  `exists_groundState_limit` (result 2).

## Not proved

- That the matrix elements `eq:plaquette` for `SU(2)` are those of the Kogut–Susskind Hamiltonian on
  the gauge-invariant states. The source quotes this from the literature. The `SU(2)` Hamiltonian is
  defined here by these matrix elements, as in the source.
- That the min–max values are the eigenvalues of the self-adjoint closure of the `SU(2)` Hamiltonian.
- That the two lowest min–max values differ. It is a hypothesis of result 2.
- A rate of convergence in `k`, and any uniformity in the size of the lattice.

## Misprint in the source

The last factor of the denominator in the Racah formula (`eq:Racah`) is printed as
`[j - j₃ - j₄ - j₆]!`. It must be `[j - j₃ - j₄ - j₅]!`, as in the definition of `max` below the
formula. A numerical check for `k = 2, 3, 4` confirms this: the orthogonality relation
`eq:orthogonality` holds to rounding error with `j₅` and fails with `j₆`.

## Earlier work

One web search found no proof. A search summary mentions a later paper (arXiv:2603.15820) as stating
convergence for the plaquette and Casimir operators; that paper was not read.
