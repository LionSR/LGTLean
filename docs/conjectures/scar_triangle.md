# Sublattice scars of the `U(1)` quantum link model

Model: spin-1/2 `U(1)` quantum link model on an `Lx × Ly` torus, both even. `h = Lx Ly / 4`.
Lean files: `LGTLean/Models/QuantumLink/`, with the parts that mention no gauge theory in
`LGTLean/Net/SpinFlipSum.lean`, `DeterminantState.lean`, `CellDegree.lean`,
`TorusCellDegree.lean`, `DegreePart.lean`, `ColumnChain.lean`, `ColumnChainDegree.lean`. All names below are in the namespace `LGT.QuantumLink`. The theorems are
stated on the states of the link model.

## Summary

| Statement | Status |
|---|---|
| Reduction to a spin model | Lean, all even tori |
| 1. `C = (-1)^h` on all scars with `O_kin = 0` | Lean, all even tori |
| 2. Triangle relation, for scars with `h, h ± 1` clockwise plaquettes | Lean, all even tori |
| 2a. All scars have `h, h ± 1` clockwise plaquettes | Lean, all even tori with `Lx, Ly ≥ 4` |
| 2 and 2a: triangle relation for all scars with `O_kin = ±2` | Lean, all even tori with `Lx, Ly ≥ 4` |
| 2b. The three spaces of the relation are nonzero | Lean, `Lx, Ly ≥ 4` |
| 3. At least `2^{Lx/2}` anomalous zero modes | Lean, `Ly ≥ 4` |
| Uniqueness of the triplet beyond `4 × 4` | open in general; by computer on `6 × 4`, `8 × 4`, `10 × 4`, `12 × 4`, `6 × 6`, `8 × 6` |

## Definitions

`O_kin = -Σ_□ (U_□ + U_□†)`, `O_pot = Σ_□ (U_□ + U_□†)²` (arXiv:2311.06773v1, `eq:H1`). `U_□` is the
Wilson line of the library in the gauge system `system` with the links `spinHalf`.
`sublatticeScars M N c z` is the space of the states with `O_kin ψ = z ψ`, `O_pot,□ ψ = ψ` on the
sublattice `c` and `O_pot,□ ψ = 0` on the other one (lines 411–416).

**Reduction** (`mem_sublatticeScars_iff`, `scarEquiv`). Every link is on one active plaquette, so a
scar is a function of the orientations of the active plaquettes, which are `2h` spins. An inactive
plaquette is flippable if and only if its neighbours have equal orientations. The scars are the
functions `φ` with `Σ_a σˣ_a φ = -z φ` that vanish where the neighbours of an inactive plaquette
agree. The Gauss law and zero winding are consequences (`gauss_eq_zero_of_mem_sublatticeScars`,
`winding_eq_zero_of_mem_sublatticeScars`). Repeated use of the eigenvalue equation shows that the
spins around an inactive plaquette have no component of maximal total spin
(`ManyBody.cellSum_eq_zero`).

## Conjecture 1: charge conjugation

> We observe that the eigenvalues of the operator C for these states are `(-1)^{Lx Ly/4}`, just like
> the short singlet scars, though we do not have an analytic proof in this case.
> (arXiv:2311.06773v1, lines 606–608)

Proved: `chargeConj_eq_of_mem_sublatticeScars`. For `O_kin = ±2` the value is the opposite one,
`chargeConj_eq_of_mem_sublatticeScars_two`, as reported in lines 749–751. The proof diagonalizes
`Σ_a σˣ_a` and `Π_a σˣ_a` together and does not use the condition on the inactive plaquettes.

## Conjecture 2: the triangle relation

> We conjecture that such a "triangle relation" exists for all `(Lx, Ly)` lattices with `Ly ≥ 4`.
> (arXiv:2311.06773v1, lines 746–747, for `eq:trianglerelation`)

* `triangleEquiv`: `ψ ↦ 𝒪(ψ - 𝒞ψ)` is a linear isomorphism from the scars with `O_kin = 2ε`,
  `ε = ±1`, with `h` or `h ± 1` clockwise plaquettes, onto the scars with `O_kin = 0` with `h ± 1`
  clockwise plaquettes. All even tori. The source describes the scars with `O_kin = ±2` in this way
  (lines 721–723), from the lattices it computes.
* `nearEqualScars_ne_bot`, `unequalScars_ne_bot`: none of these spaces is zero for `Lx, Ly ≥ 4`.
* `nearEqualScars_eq_sublatticeScars`, `sublatticeTriangleEquiv`: for `Lx, Ly ≥ 4` every scar has
  `h` or `h ± 1` clockwise plaquettes, so the relation holds for all scars with `O_kin = ±2`. This is
  the conjecture, for the even dimensions on which the two sublattices exist.

**The triplet in closed form** (`tripletState`). The inactive plaquettes in even and in odd rows are
the vertices and the faces of an `Lx/2 × Ly/2` square lattice `H` with the active plaquettes as
edges. With the incidence matrices `∂`, `∂*`, one row of each left out,
`Φ(σ) = det(∂ diag(±1) ∂*ᵀ)` is a scar with `O_kin = -2`. The corresponding scar with `O_kin = 0`
has the amplitudes `det(∂|_D) det(∂*|_D) ∈ {0, ±1}` for the set `D` of `h - 1` plaquettes, which
explains the equal amplitudes reported for `eq:unequalstate4times4`. (This last formula was compared
with the numerical vectors on `4 × 4`, `6 × 4`, `8 × 4`, `6 × 6`; Lean has the formula for `Φ`.)

**The bound for `Lx, Ly ≥ 6`.** The part of a scar with `d` counterclockwise plaquettes is a
polynomial of degree `d` in one variable for every edge of `H` that vanishes when the variables at a
vertex agree. For such a polynomial, `X_a - X_b` is a factor, or `X_b` can be replaced by `X_a`.
Eliminating the vertices of a row in this way costs one degree for each; the `3 × 3` torus that
remains is settled by a certificate with 166 nodes, checked by the kernel.

**The bound for `Ly = 4`** (`ManyBody.ColumnChain.sub_one_le_weight`,
`ManyBody.ColumnChain.le_card_of_cellSum_eq_zero`). (`Lx = 4` is the same with the directions
exchanged.) The Lean proof follows these steps, with multilinear forms of the states of the columns
in place of the polynomials. Put `N = Lx`, so `h = N`. The column `x ∈ ℤ_N` has two active plaquettes with variables
`u_x, v_x`. The conditions are: the polynomial `p`, linear in every variable and homogeneous of
degree `d`, vanishes for `u_x = v_x = u_{x-1} = u_{x+1}` and for `u_x = v_x = v_{x-1} = v_{x+1}`.
Claim: `d ≥ N - 1` if `p ≠ 0`; the reversal of the spins then gives `d ≤ N + 1`.

1. Write `p = Σ_F Π_{x∈F} (u_x - v_x) P_F` with `P_F` symmetric in `u_x, v_x` for `x ∉ F` and
   independent of the columns in `F`. Sum and difference of the two conditions at `x` give, for
   `E ∌ x-1, x, x+1`, at `u_x = v_x = t`, `{u,v}_{x-1} = {t,w}`, `{u,v}_{x+1} = {t,w'}`:
   (i) `P_E + (t-w)(t-w') P_{E∪{x-1,x+1}} = 0`, (ii) `(t-w') P_{E∪{x+1}} + (t-w) P_{E∪{x-1}} = 0`.
2. Label the columns `1, …, N`. Among the `F` with `P_F ≠ 0` take the smallest `|F|`, then the
   smallest sum of labels. Let `P = P_F` and `U` the complement of `F`.
3. No `x ∈ U` has both neighbours in `F`, by (i) with `E = F ∖ {x±1}`, for which `P_E = 0`.
4. If `x, x-1 ∈ U`, `x+1 ∈ F`, then `P = 0` for `z_x = z_{x-1}` (`z_x` is the common value of
   `u_x, v_x`), by (ii) at `w = t`. If moreover `x-1` has a smaller label than `x+1`, then
   `P_{F-(x+1)+(x-1)} = 0`, and `P|_{z_x=t}` is divisible by `(u_{x-1}-t)(v_{x-1}-t)`. This fails
   for one position of the end of an interval of `U` at most. The first statement also holds with
   left and right exchanged.
5. If `x-1, x, x+1 ∈ U`, then (i) at `w = t` shows that `P` for `z_x = z_{x-1} = t` is divisible by
   `(u_{x+1}-t)(v_{x+1}-t)`, and the same with left and right exchanged.
6. An interval of `U` of length `r` whose right end is of the second kind in step 4 contributes at
   least `r` to the degree: the last two columns give the factor in step 4, and by (i) at `w' = t`
   the next column is again such an end. A single last column is impossible by (ii). So `r` is even.
7. The exceptional interval contributes at least `r - 1`: either `P` vanishes for `z_x = z_{x+1}` for
   all `r - 1` neighbours, which gives `r - 1` factors on `u = v = z`; or for some pair, not at an
   end by step 4, it does not, and step 5 gives degree four for four columns, and step 6 the rest.
8. If `U` is the whole ring, the same alternative gives degree `N`.

Hence `d ≥ |F| + |U| - 1 = N - 1`. Numerically there is no part with `d = h - 2` on `4 × 4`, `6 × 4`,
`8 × 4`, `10 × 4`, `6 × 6`.

## Conjecture 3: exponentially many anomalous zero modes

> We conjecture that the `U(1)` quantum link model also hosts an exponential number of anomalous
> zero modes when `Lx ≫ 1` and `Ly = 4`. (arXiv:2202.03451v3, lines 1534–1537)

Proved: `two_pow_le_finrank_sublatticeScars`, `two_pow_le_finrank_anomalousZeroModes`: for even
dimensions with `Ly ≥ 4`, the common eigenvectors with `O_kin = 0`, `O_pot = Lx Ly / 2`, without
charges and winding, have dimension at least `2^{Lx/2}`. The states are products of short singlets
in vertical strips of width two. arXiv:2311.06773v1, lines 511–524, counts these coverings and
gives the rank for small lattices; the bound on the rank for all sizes is what is new here.

## Literature

Searched on 2026-12-25. arXiv:2603.03062 studies the singlet scars as stabilizer states and restates
`O_kin ∈ {0, ±2}` from the numerics. No proof of the conjectures was found. The spin model is of the
type studied by Nussinov, arXiv cond-mat/0606075, which states that all its ground states, on the
square lattice in particular, are superpositions of products of singlets without free spins. The
triplet above is a ground state with total spin one on a periodic square lattice, so this statement
does not hold in that generality. The argument there treats one plaquette at a time.

## In terms of `SU(2)`

The scars with `O_kin = 2m` are the vectors with `S^x = -m` of an `SU(2)`-invariant space `W`, the states without spin 2 on the four spins around each inactive plaquette. (This was found independently on another branch.) In this language
"all scars have `h` or `h ± 1` clockwise plaquettes" says that `W` has no component of spin two or more, for all even `Lx, Ly ≥ 4`; this is `nearEqualScars_eq_sublatticeScars`, in Lean. `unequalScars_ne_bot` says that `W` contains a triplet. The open question is whether it contains only one beyond
`4 × 4`.

## Open

* Uniqueness of the triplet for lattices other than `4 × 4`, where there are three. The reduction to
  common spanning trees, further numerical evidence and the generalization to other lattices and
  surfaces are in [`cell_complex_scars.md`](cell_complex_scars.md).
  By computer: the functions on the configurations with `h - 1` counterclockwise plaquettes whose
  sums over the cells vanish form a space of dimension one modulo the prime `2^31 - 19` on `6 × 4`,
  `8 × 4`, `10 × 4`, `12 × 4`, `6 × 6` and `8 × 6`, and of dimension three on `4 × 4`. The dimension
  modulo a prime is an upper bound for the one over `ℂ`, and the triplet exists
  (`tripletState_ne_zero`), so it is unique on these six lattices, if the program is correct. This
  is not in Lean.
