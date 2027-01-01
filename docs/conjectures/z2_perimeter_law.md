# A gap does not decide between the area law and the perimeter law

The pure `ℤ₂` gauge theory in `2 + 1` dimensions on the open `m × n` rectangle,

`H = κ Σ_e (1 - X_e) - β Σ_p W_p`,

on the gauge-invariant states. Lean files: `LGTLean/Reduction/ProductVacuum/FlipModel.lean` (no gauge
theory) and `LGTLean/Examples/Z2Square/WilsonLoops.lean`. The phenomenon is well known, and no
novelty is claimed for it.

| Statement | Status |
|---|---|
| Both regimes, with the gaps, in one theorem | Lean, `LGT.Z2.gap_and_wilsonLoops` |
| Area law at strong coupling | Lean, `LGT.Z2.exists_isVacuum_area_law` |
| Perimeter law at weak coupling | Lean, `LGT.Z2.exists_isVacuum_perimeter_law` |
| The same on a lattice where all fluxes occur and a configuration without flux is a pure gauge | Lean, `LGT.Z2.exists_isVacuum_area`, `LGT.Z2.exists_isVacuum_perimeter` |
| Every closed path of the rectangle bounds a set of plaquettes; rectangular loops of length `2 (a + b)` around `a b` plaquettes | Lean, `LGT.Z2.exists_bounds`, `LGT.Z2.exists_rectangular_loop` |
| The torus; infinite volume; `ℤ_N` with `N > 2` | not done |
| Couplings of the same order, the transition | not done |

## Statement

Let `γ` be a closed path that bounds the set `A` of plaquettes: a link is on `γ` an odd number of times
exactly if it is a side of an odd number of plaquettes of `A`. Let `0 < ρ < 1`. On every rectangle the
gauge-invariant ground state is unique, and

- **strong coupling**, `κ > 0`, `10 e |β| ≤ ρ κ`: the gap is at least `κ`, and
  `|⟨W_γ⟩| ≤ 2 e^{|γ|/4} ρ^{|A|}`;
- **weak coupling**, `β > 0`, `12 e⁵ |κ| ≤ ρ β`: the gap is at least `β`, and
  `|⟨W_γ⟩| ≥ exp(-(1/2) ((1 + ρ)/(1 - ρ))² |γ|)`.

With `ρ = 1/2` both conditions hold if one coupling is `3600` times the other. The Wilson loop around
`a × b` plaquettes is then at most `2 e^{(a + b)/2} 2^{-a b}` at strong and at least `e^{-9 (a + b)}` at
weak coupling. The constants are far from optimal.

**The sector.** Uniqueness and the gap are statements about the gauge-invariant states. At weak coupling
the open boundary matters: all fluxes are independent, and a configuration without flux is a pure gauge.
On the torus the theory splits into four sectors of the windings, and neither uniqueness nor a gap above
one ground state is claimed there.

## Proof

Both regimes are one model: signs `x_a = ±1` on a finite set, with

`(H φ)(x) = h Σ_a (1 - x_a) φ(x) - J Σ_i φ(x with the signs in S_i flipped)`, `|J|` small.

- *Strong coupling.* The finite Fourier transform gives signs on the links, `h = κ`, `J = β`, and `S_p`
  the sides of `p`. The Wilson loop is a flip. Its expectation value vanishes if the coupling of one
  plaquette of `A` is zero, and the Schwarz lemma gives a factor `ρ` for each of them.
- *Weak coupling.* The map to the fluxes (Wegner's duality) gives signs on the plaquettes, `h = β`,
  `J = κ`, and `S_e` the plaquettes at `e`. The Wilson loop is the product of the signs in `A`.
  Conjugation by it changes only the terms of the links of `γ`, and the overlap of the two dressed vacua
  is at least the exponential of minus a constant times their number
  (`LGT.ProductVacuum.exp_neg_card_le_norm_vacuumExpectation`).

The analytic part of the area law is the statement used for the compact groups
(`LGT.ProductVacuum.IsWeakPerturbationIn.norm_vacuumExpectation_le_pow_of_cells`, see
`wilson_loop_area_law.md`). The theorem for the compact groups does not apply to `LGT.Z2` as it stands:
it is about square-integrable functions on the group and a basis of matrix coefficients, while the
Hilbert space of a link of `LGT.Z2` is `ℂ²` in the group basis. No second cluster expansion is written.

## Relation to the literature

These sources are about the Euclidean theory; the statements above are about the ground state of the
Hamiltonian.

- F. J. Wegner, arXiv:1411.5815v1, a later account of his paper of 1971: Ising models without a local
  order parameter have an area law at high and a perimeter law at low temperature (lines 66–71).
- M. Aizenman, arXiv:2509.02850v3, `thm:LGM_sharp`, lines 1432–1447: on `ℤ³` the transition is sharp,
  with an area law for every `β < β_c` and a perimeter law for every `β > β_c`. The area law is
  attributed to Lebowitz and Pfister. This covers all couplings but the critical one, which the theorem
  above does not.
- arXiv:2006.16229v5 derives the area law from exponential decay of correlations under arbitrary boundary
  conditions, and remarks that theories with a finite gauge group are believed to be gapped at large `β`
  and not to confine (after `main2`, lines 517–519). The theorem here is an instance of this in the
  Hamiltonian formulation.

We have found no statement with a gap and a perimeter law for the Hamiltonian, after a short search.
