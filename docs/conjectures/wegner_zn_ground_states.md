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

For N = 2 the operators on the right are those on the left. For general N this is the **Potts-like** version. The
authors' own version is **clock-like**: arXiv:2512.04174, `Deformed_graph.tex` line 957, replaces P and Q by P + P† and Q + Q†
with P = (1 − X)/2 (line 433), that is by 1 − (X + X†)/2 and 1 − (B + B†)/2; its footnote names Potts-like
terms as an alternative. The two agree up to a factor for N = 2, 3 and differ for N ≥ 4. They have the same
ground space (`Clock.lean`, below). The duality
exchanges the two kinds of projections, as for N = 2; this is not formalized.

## Result on the ground space, proved in Lean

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

The duality operator; the identification of the N³ states with those of the toric code; the variant of the
Hamiltonian with the Gauss law imposed by an energy term; the gap for lattices with an extent below 6.

## Numerical check

`scripts/check_wegner_zn_ground_states.cpp`, before the proof: the classes are connected on all lattices tried with at
most one extent 1, and not on 2×1×1, 3×1×1 and 4×1×1.

## Other weights and the clock Hamiltonian, proved in Lean

`hamiltonianFun L f g` = ∑_{ℓ⊥p} f(X_ℓ) g(B_p), with f, g given on the eigenvalues e^{2πik/N}, k ∈ ℤ_N.

- If f and g vanish at k = 0 and are positive elsewhere, the kernel and the ground space are those of `hamiltonian`,
  for all extents (`ker_hamiltonianFun`, `groundSpaceFun_eq`). For the authors' clock Hamiltonian, defined from X + X† and B + B†:
  `physical_inf_ker_clockHamiltonian`, N ≥ 2. So the count N³ + 1 holds for it too.
- If f ≥ m and g ≥ m' for k ≠ 0, the gap is at least m m' c, with c as below (`hasEigenvalue_hamiltonianFun`). For the
  clock Hamiltonian: **at least (1 − cos(2π/N))² c for all extents ≥ 6** (`hasEigenvalue_clockHamiltonian`). It is thus gapped for
  each fixed N, but this bound tends to 0 as N → ∞. A gap uniform in N is not proved for the authors' model.

## The gap, proved in Lean

Line 500 also says that the ℤ_N model "is gapped". The N = 2 proof is in lines 386–485 and in the
appendix `sec:3d-delta` (lines 944 ff.).

**For every N ≥ 2 and all extents ≥ 6, every eigenvalue of `hamiltonian L N` other than 0 is at least
c = 1/(5250 · 18²⁸)** (`hasEigenvalue_hamiltonian`). The constant depends neither on N nor on the extents; with the
source's normalization it is multiplied by J/2. It is about 10⁻³⁹ and has no meaning as an estimate of the
gap. The statement holds on the full tensor product space (the source's H'') and so on the
gauge-invariant subspace. With `finrank_groundSpace` this is the source's claim for the Potts-like Hamiltonian, "gapped" with N³ + 1
ground states, for every sequence of lattices whose extents grow. Extents 2 to 5 are not covered for the gap.

**The proof is not the source's.** The source uses overlapping cubes, the projections Π_a on their local ground
spaces, and ‖Π_a Π_b − Π_a ∧ Π_b‖. Here the lattice is partitioned into blocks b with sides 2 or 3, and

- Q_b = 1 − (average over the translations by the group of the plaquettes based in b). These commute.
- C_b projects on "some link based in the block b + (1,1,0) is not zero". These are diagonal and commute with Q_b.
- C_b commutes with Q_a unless a is b + (1,1,0) or b + (1,1,0) − e_i. This relation is never symmetric, so in each
  pair at least one order commutes. In the four exceptional cases the group of a moves at least eight links of the block
  independently, so C_b fails with amplitude at most N⁻⁴ ≤ 1/16 on the functions with Q_a = 0.
- Hence {C_a Q_a, C_b Q_b} ≥ −(1/14)(C_a Q_a + C_b Q_b), at most eight such b for each a, and
  A = ∑ C_b Q_b satisfies A² ≥ (3/7) A. No local ground space has to be determined.
- A ≤ 2250 · 18²⁸ · H, by the catalyst step with constants: with ℓ, ℓ', p, p' as above, the bond of (ℓ, p) is at most
  12 times that of (ℓ, p') plus 6 times that of (ℓ', p). Summed over translations, 28 steps suffice.
- The kernels of A and H agree, again by the catalyst step, around the torus.

| Statement | File, declaration |
|---|---|
| Gap of a sum of constrained commuting projections | `ConstrainedGap.lean`, `sq_ge_of_touch` |
| Averages over translations; small amplitude of a set with many disjoint translates | `TranslationAverage.lean`, `proj_sup`, `card_mul_norm_ind_le` |
| Catalyst step with constants | `LocalComparison.lean`, `bond_trans`, `Cost.hop` |
| Plaquettes at a bounded distance | `NearbyPlaquettes.lean`, `cost_of_offset` |
| Partition of a cycle, blocks, A² ≥ (3/7) A | `Blocks.lean`, `BlockTerms.lean`, `blockSum_sq_ge` |
| A ≤ const · H, equal kernels, the gap | `Gap.lean`, `sum_norm_blockTerm_le`, `mem_ker_of_blockTerm_eq_zero`, `hasEigenvalue_hamiltonian` |

The martingale sum over blocks and the transfer of a gap through a comparison are taken from QICLean
(`quadraticForm_sum_projections_of_finite_overlap_anticommutator`, `forall_hasEigenvalue_of_scaled_comparison`).

The steps which the source leaves open, and which this proof avoids, are recorded in
`docs/paper-gaps/gh24_wegner_gap.tex`.
