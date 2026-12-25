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

3. On a fixed lattice with fixed couplings the error in 1 is at most `C / (k + 2)²` for all `k`. The
   constant depends on the lattice, the couplings and `n`.
4. The hypothesis of 2 holds at strong coupling, if `g⁴ > (8/3) ∑_□ 3^{n(□)}` with `n(□)` the number
   of links of the plaquette `□` (six on the split square lattice). The threshold is not sharp and
   grows with the number of plaquettes.

Results 1 to 3 hold on every subset of the labellings, for example for given fluxes through the
boundary. Result 4 needs the subset to contain the labelling `0` and another admissible one.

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
- Rate: `|F_k - F| ≤ 2 (π s / (k + 2))²` for the matrix elements with a spin `1/2`, `s` half the sum of
  the doubled spins at the corner plus two. The bound is quadratic in the spins, hence linear in the
  electric energy `ω`, and the forms of the two Hamiltonians differ by `O(‖(1 + ω) x‖² / k²)`. On the
  span of the low eigenvectors `‖ω x‖ ≤ (max |λ| + C) ‖x‖`, directly from the eigenvalue equation, so
  no estimate of the decay at large spins is needed. The labellings missing at level `k` have an
  energy of order `k²`.
- Strong coupling: the state without flux has energy at most `0`, so `μ₀ ≤ 0`. A two-dimensional space
  contains a vector orthogonal to it, whose electric energy is at least `3 g²/(8 a)`; the magnetic
  terms are bounded by `(1/(a g²)) ∑_□ 3^{n(□)}`.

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
- `LGTLean/Realization/QSixJRate.lean`: `abs_qF_half_sub_le`. `LGTLean/Examples/MinMaxRate.lean`:
  `IsConfiningLimit.exists_abs_minMaxValue_sub_le`, the abstract rate.
- `LGTLean/Examples/QKogutSusskindRate.lean`: `exists_abs_minMaxValue_sub_le` (result 3).
- `LGTLean/Examples/QKogutSusskindGap.lean`: `minMaxValue_zero_lt_one` and
  `exists_groundState_limit_strongCoupling` (result 4).

## Not proved

- That the matrix elements `eq:plaquette` for `SU(2)` are those of the Kogut–Susskind Hamiltonian on
  the gauge-invariant states. The source quotes this from the literature. The `SU(2)` Hamiltonian is
  defined here by these matrix elements, as in the source.
- That the min–max values are the eigenvalues of the self-adjoint closure of the `SU(2)` Hamiltonian.
- That the two lowest min–max values differ below the threshold of result 4.
- Any uniformity in the size of the lattice, of the constant in result 3 or of the threshold in
  result 4, and a rate for the ground states.
- That the power `k⁻²` in result 3 is optimal. This is only numerical, see below.

## Numerical check of the rate

Two plaquettes with a common link and no outer links (one trivalent graph with two vertices and three
links), for `H = ∑ j (j + 1) - (1/λ) ∑_□ (U_□ + U_□†)` with `λ = 4, 1, 0.4`, the four lowest
eigenvalues, `k = 4, …, 20`; the limit was computed with spins up to `8` and is stable to `10⁻¹²`
against a cutoff at spin `7`. The error times `(k + 2)²` tends to a nonzero constant in every case, for
example `-1.906`, `1.339`, `-1.621`, `9.283` at the coupling `1` and `k = 20`. So `k⁻²` appears to be
the exact order.

## Misprint in the source

The last factor of the denominator in the Racah formula (`eq:Racah`) is printed as
`[j - j₃ - j₄ - j₆]!`. It must be `[j - j₃ - j₄ - j₅]!`, as in the definition of `max` below the
formula. A numerical check for `k = 2, 3, 4` confirms this: the orthogonality relation
`eq:orthogonality` holds to rounding error with `j₅` and fails with `j₆`.

## Earlier work

One web search found no proof. arXiv:2603.15820, section "Convergence of Anyonic-Regularized
Hamiltonian", treats the limit `k → ∞` of the `F` and `R` symbols and of the matrix elements of the
Hamiltonian. It makes no statement on spectra or ground states.
