# The ground state of the `SU(2)` chain with fermions is unique

Status: **proved in Lean** for the group `SU(2)`, one flavour, an open chain, no cutoff of the electric field. `LGT.SU2OpenChain.exists_unique_groundState` (`LGTLean/Examples/SU2ChainGroundState.lean`). `SU(N)`, `N ≥ 3`: a paper argument, section 5.

## 1. What is proved

`H = Σ_e κ_e E_e² + Σ_v m_v ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)` on the open chain with the sites `0, …, L`; `κ_e`, `m_v` any real numbers, `ε_e ≠ 0` any complex numbers. In the space of the gauge-invariant states with `K` fermions, if it is not zero:

* the lowest eigenvalue `E` is simple, and every other eigenvalue is at least `E + Δ` with a `Δ > 0`;
* the ground state has a nonzero overlap with every state of the flux basis of section 2.

With `K = 2k`, `k ≤ L + 1`, the space is not zero (`LGT.SU2OpenChain.exists_unique_groundState_even`). At each end there may be a static charge, a site whose link has `ε_e = 0` and that has one fermion; then the statement holds in the sector of the two charges, the string with all its breakings (`LGT.SU2OpenChain.exists_unique_groundState_string`).

There is no strong coupling, no staggering and no translation invariance. **Limits**: one flavour, one dimension, open ends, a finite chain. `Δ` depends on `L` and on the couplings, and nothing is said about it: the theorem is no mass gap.

The general form `LGT.SpinHalfChain.exists_unique_groundState` replaces `Σ κ_e E_e² + Σ m_v n_v` by any self-adjoint operator that is diagonal in the flux basis, for instance any real function of the fluxes and the numbers.

## 2. The basis

The gauge field is eliminated (`LGT.YangMills.physicalEquivOfTree`), and the flux of the link `e` is the charge to its left. The vertices are added one after the other. A vertex has no fermion (`0`), two (`F`), or one that raises (`U`) or lowers (`D`) the spin of the vertices to its left by `1/2`. A gauge-invariant state is labelled by a path of spins `j ≥ 0` from `0` to `0`.

To write the states without `3j` symbols a multiplet of spin `d/2` is a polynomial of degree `d` in two bosons `x`, `y` with coefficients in the states of the fermions:

`U: x c†_↑ + y c†_↓`, `D: (-1)^{d+1} (∂_y c†_↑ - ∂_x c†_↓)`, `F: (-1)^d c†_↑ c†_↓`.

The signs are the point of the definition. The state is an eigenvector of all numbers and of all squares of the charges `Σ_{v ≤ e} Q_v`, with the eigenvalues `j_e (j_e + 1)`. So states of different paths are orthogonal, without a computation of their inner products.

## 3. The hop has nonnegative elements

`T = Σ_σ c†_{vσ} c_{v+1,σ}` commutes with the operators of the later vertices up to the replacement of the vertex `v + 1` by `v`. With twice the spin `d` to the left of `v`, `T` acts on the two letters by

| from | to | coefficient |
|---|---|---|
| `0U`, `0D` | `U0`, `D0` | `1` |
| `0F` | `UD` and `DU` | `1/(d+1)` each |
| `UD` | `F0` | `d + 2` |
| `DU` | `F0` | `d` |
| `UF`, `DF` | `FU`, `FD` | `1` |

and by zero on all others (`LGT.SpinHalfChain.hop_state`). The reversed hop is the adjoint of `T`, so its elements are nonnegative too. The phases of the `ε_e` are removed by phases of the vertices, since the chain has no loops.

## 4. All paths are connected

If no fermion can hop to the left, the path is `F…F0…0`, or `F…FU…U0…0`, or `F…FD…D0…0` between the given ends, and the number of fermions and the spins at the ends determine which one (`LGT.SpinHalfChain.eq_of_stuck`). So every path is connected with this one. The theorem of Perron and Frobenius gives the claim (`LGT.exists_unique_groundState_of_family`, where the signs are a hypothesis on a family of orthogonal vectors).

## 5. `SU(N)`: not in Lean

The operators `E_{vw} = Σ_a c†_{va} c_{wa}` represent `gl_{L+1}` and commute with the charges. The basis in which the numbers and the squares of the charges of the initial parts are diagonal is the Gelfand–Tsetlin basis for `gl_1 ⊂ gl_2 ⊂ …`, and there `E_{v,v+1}` has nonnegative elements. This is standard in representation theory; the sources were not opened, and it is not used in Lean. It was compared with numerical matrices for `SU(2)`, `L ≤ 5`, and `SU(3)`, `L ≤ 3`, at one number of fermions for each `L`: the labels are not degenerate, all states are connected, and no element has a wrong phase. This is a test and no proof.

With several flavours at a vertex, on a ring or in more dimensions the argument fails: the hops can close loops around which the phases do not cancel, or the labels do not determine the state.

## 6. Earlier work

* *The basis is known.* arXiv:1707.06434v2 uses the same four states of a site and the same paths of fluxes, and lists the elements of the hopping term in appendix B. Their absolute values `1` and `sqrt((2j' + 1)/(2j + 1))`, with the spins `j` before and `j'` between the two sites, are those of the table above after the states are normalized. Some entries there have the sign `-1`. Here the signs of the states are chosen so that no element is negative.
* *The method is known.* The use of the theorem of Perron and Frobenius for the uniqueness of ground states in one dimension goes back to Lieb and Mattis; for `SU(n)` spin chains with open ends there is a theorem of Hakobyan of this kind, arXiv:cond-mat/0403587.
* *The uniqueness for the gauge theory was not found.* The full texts of four papers on the `SU(2)` and `SU(3)` theories in one dimension (the one above; arXiv:1912.06133 and arXiv:2212.04490 on the loop–string–hadron formulation; arXiv:2009.11802 on the comparison of formulations) contain no statement on the uniqueness of the ground state and no use of this theorem. Three web searches gave no other paper. This is not a complete search, and no priority is claimed.

## 7. Open

The signs for `SU(N)` in Lean. For massless fermions the ground state is unique among all numbers of fermions together: [`su2_chain_vacuum.md`](su2_chain_vacuum.md); with a staggered mass this is open. The breaking of the string for `SU(2)` at resonance, for which the positivity is the first step, is now proved: [`su2_string_breaking.md`](su2_string_breaking.md).
