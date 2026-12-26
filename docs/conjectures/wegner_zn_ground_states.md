# Ground states of the ℤ_N gauge theory with a Wegner-dual deformation

Source: *Duality-preserving deformation of 3+1d lattice ℤ₂ gauge theory with exact gapped ground
states*, arXiv:2409.10612, file `Deformed_3+1d.tex`.

## The claim

Line 500, Section `sec:discuss`: "It is not too hard to see that there is a similar deformation of the
3+1d lattice ℤ_N gauge theory that preserves the ℤ_N version of the non-invertible Wegner duality
symmetry at the self-dual point. All our results generalize to this model straightforwardly. In
particular, there is a frustration-free point (λ = 1) along the self-dual line J = h, where the
deformed model is gapped and has N³+1 exactly degenerate ground states (on a periodic cubic
lattice)". The source proves the count for N = 2 (lines 269–366). It gives no proof for other N and does not write
the ℤ_N Hamiltonian. It is a claim, not a conjecture.

## The reading

| Source, N = 2 | Here, every N |
|---|---|
| links ℓ, plaquettes p of an L_x × L_y × L_z periodic lattice (line 144) | the same, extents L₀, L₁, L₂ ≥ 1 |
| ℓ ⊥ p: orthogonal and meeting at a site (after `deformtH`) | `Perp` |
| P_ℓ = (1 − X_ℓ)/2, projection on X_ℓ ≠ 1 | 1 − (1/N) ∑_k X_ℓ^k, projection on X_ℓ ≠ 1: `projX` |
| Q_p = (1 − ∏ Z_ℓ)/2 | 1 − (1/N) ∑_k B_p^k, B_p the oriented product of Z_ℓ^{±1}: `projB` |
| H = (J/2) ∑_{ℓ⊥p} P_ℓ Q_p (`3d-deformedtH'`) | ∑_{ℓ⊥p} P_ℓ Q_p, without the factor J/2 > 0: `hamiltonian` |
| Gauss law G_s = 1, imposed exactly | `opG`, `physical` |

For N = 2 the operators on the right are those on the left. The ℤ_N Hamiltonian is our reading. The duality
exchanges the two kinds of projections, as for N = 2; this is not formalized.

## Result, proved in Lean

**For N ≥ 2 the ground space has dimension N³ + 1 if and only if at most one of the three extents
is 1** (`finrank_groundSpace_iff`). So the claim is true for every lattice with at least two extents ≥ 2, in
particular whenever all extents are ≥ 2, and the words "a periodic cubic lattice" need this condition:

- if exactly two extents are 1, the dimension is at least N³ + N (`le_finrank_groundSpace`);
- if all three are 1, it is N³ (`finrank_groundSpace_one`).

Directory `LGTLean/Examples/WegnerDual/`, namespace `LGT.WegnerDual`.

| Statement | Declaration |
|---|---|
| H ≥ 0 | `energy_nonneg` |
| Hψ = 0 if and only if ψ is constant along the moves σ → σ + a∂p, σ_ℓ ≠ 0, ℓ ⊥ p | `mem_ker_hamiltonian` |
| Two nonzero chains which differ by a boundary are connected by moves | `rel_of_mem_boundaries` |
| A chain without divergence and winding is a boundary, any extents | `mem_boundaries_of_winding_eq_zero` |
| Dimension N³ + 1 | `finrank_groundSpace` |
| The exact condition | `finrank_groundSpace_iff` |

**Proof.** The source reduces configurations by pictures of flips for N = 2. Here one step is used
throughout: if ℓ is a link with σ_ℓ ≠ 0 which allows a plaquette p', and a link ℓ' of p' allows p, then ℓ allows p: add
∂p' to make ℓ' nonzero, add a∂p, remove ∂p'. With two long directions every link reaches every plaquette whose
boundary vanishes there. If a sum of boundaries passes through zero, a disjoint plaquette gives a
detour. The connectivity holds for coefficients in every nontrivial abelian group.

## Not formalized

The gap in the thermodynamic limit, which the source also claims for ℤ_N; the duality operator; the
identification of the N³ states with those of the toric code.

## Numerical check

`scripts/check_wegner_zn_ground_states.cpp`, before the proof: the classes are connected on all lattices tried with at
most one extent 1, and not on 2×1×1, 3×1×1 and 4×1×1.

## The gap: reading of the source, nothing proved yet

Line 500 also says that the ℤ_N model "is gapped". The N = 2 proof is in lines 386–485 and in the
appendix `sec:3d-delta` (lines 944 ff.).

**The source's argument** is the martingale method, not a commuting or a finite-size numerical argument.
1. H'' ≥ (Jε_n/16) ∑_a Π_a^⊥, with cubes of side 2n−1 whose corners lie on a grid of spacing n; Π_a projects on the ground
   space of the cube and ε_n > 0 is the gap of the cube. The extents are multiples of n, at least 3n.
2. {Π_a^⊥, Π_b^⊥} ≥ −δ(a,b) (Π_a^⊥ + Π_b^⊥), and δ(a,b) is bounded by the overlap of the local ground states.
3. For n = 3 the sum of the δ is at most 0.003, so ∑_a Π_a^⊥ has gap at least 0.997.

**Does it carry over?** Nothing in it is special to ℤ₂. The factors 2^{(V_s−V_l)/2} become N^{(V_s−V_l)/2}, which are
smaller. But the source gives no explicit bound for the gap of H, for N = 2 either:
- ε_n is only known to be positive because the cube is finite; for ℤ_N this alone allows it to depend on N;
- the ground space of a cube, and Π_a ∧ Π_b = Π_{a∪b}, are asserted "using a similar argument" (footnotes);
- extents which are not multiples of n are said to follow by a generalization which is not given. Lattices with an
  extent 1 or 2 are not covered by cubes at all.

**A shorter route (sketch, not checked in detail).** In the electric basis Π_a is a conditional expectation: average over
the configurations reached by plaquettes of the cube, except that the configuration zero on the cube is left
alone. So Π_a = E_a + R_a, where E_a averages over all of them and R_a has rank one on the cube. The E_a are products
of commuting projections, E_a E_b = E_{a∪b} exactly, and
Π_a Π_b − Π_{a∪b} = E_a R_b + R_a E_b + R_a R_b − R_{a∪b}, where each term should be of the order |G|^{−1/2}, G the group of
plaquette boundaries in the overlap; for 3³ sites |G| = N^{28}. For ε_n, the catalyst argument above gives
an explicit bound independent of N: every use of a catalyst costs a constant factor.
