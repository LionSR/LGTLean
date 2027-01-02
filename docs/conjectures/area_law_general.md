# A gap implies the area law in the plane, for sites with infinitely many states

**Status, 2026-12-25: proved in Lean**, `LGT.LocalCutoff.exists_configEntropy_le` in `LGTLean/States/PlanarAreaLaw.lean`, with the axioms
`propext`, `Classical.choice`, `Quot.sound` only. **The gap is a hypothesis.** Arguments marked *paper remark* are not checked in
Lean. A search of 2027-01-02 found no earlier proof, see [Relation to the literature](#relation-to-the-literature); for compact QED see
`area_law_result.md`. The statement with Mathlib as its only import is
[`comparator/PlanarAreaLaw/Challenge.lean`](../../comparator/PlanarAreaLaw/Challenge.lean).

## The theorem

*Setting.* `Λ` is a finite connected set of points of `ℤ²`, with the graph of nearest neighbours. `𝔼` is a finite set of **links**, each with
a position `pos e ∈ Λ`. All links have the same set `κ` of states, of any cardinality, with a height `f : κ → ℕ`. The states are `ℓ²(𝔼 → κ)`,
and

`H = ∑_e u_e(k_e) + ∑_p T_p`,

with real functions `u_e` on `κ` and bounded self-adjoint operators `T_p`.

| | Hypothesis | Where it is used |
|---|---|---|
| (H1) | `T_p` acts on a set `S_p` of links with positions within distance `R` of each other; at most `n` terms act on a link; `‖T_p‖ ≤ τ`; at most `b` links have the same position | everywhere |
| (H2) | `T_p` is a sum of at most `N` products of contractions of the links in `S_p`, with coefficients of at most `J` | the initial bound `C₀ r^(1 + e₀)` only |
| (H3) | `u_e ≥ 0`, `u_e(o) = 0` for one state `o`, and `∑_l e^{-β u_e(l)} ≤ Z` for one `β ≥ 0` | the entropy of a site, the number of states below a height |
| (H4) | `T_p` raises the height of a link by at most one | the cutoff |
| (H5) | `φ(f(l)) ≤ u_e(l) ≤ c (1 + f(l))^a` with `φ → ∞` | lower bound: decay of the weight at large height; upper bound: number of constraints and of states |
| (H6) | `Ω` is a normalized ground state with a gap `Δ > 0` on **all** of `ℓ²(𝔼 → κ)` | everywhere |

**Theorem.** There is a constant `C`, which depends on `b, R, n, τ, φ, c, a, β, Z`, on `N`, `J` and on `Δ` only, with

`S_Ω(A) ≤ C |∂A|` for every `A ⊆ Λ`,

where `S_Ω(A)` is the entropy of `Ω` on the links with positions in `A`, and `|∂A|` the number of edges between `A` and `Λ ∖ A`.
`C` does not depend on `Λ`, `𝔼`, `κ`, the Hamiltonian, `Ω` or `A`. Nothing is cut off.

*In Lean.* (H1) and (H3)–(H5) are `LGT.LocalCutoff.IsPlanarHamiltonian D pos T S f u o`, with the numbers `D : LGT.LocalCutoff.PlanarBounds`;
(H2) is `ManyBody.HasSiteProducts`; (H6) is `LGT.FluxTail.IsGappedGroundState`; the entropy is `LGT.BoxEntropy.configEntropy`, with values
in `[0, ∞]`, so finiteness is part of the conclusion.

**The same without (H2)**, `LGT.LocalCutoff.exists_configEntropy_le_of_initial`: if the entropy on `A ∩ Q` is at most `C₀ r^(1 + e₀)`,
`e₀ < 1`, for all `A` and all rectangles `Q` of side `r` farther than `D₀ r` from the boundary of `A`, then `S_Ω(A) ≤ C |∂A|`, with
`C₀`, `e₀`, `D₀` in place of `N`, `J`. With (H2) the bound holds, `LGT.LocalCutoff.exists_configEntropy_le_rpow`.

## Comparison with the theorem for spins

`TNLean.PEPS.AreaLaw.uniformAreaLaw` is the theorem of OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
as formalized in TNLean. The manuscript was not opened for this note.

| | Spins | Here |
|---|---|---|
| States of a site | `q`, the constant depends on `q` | infinitely many; (H3) at one temperature |
| On-site energy | among the terms, norm at most `J` | unbounded; its growth enters `C`, its size does not |
| Other terms | one for each set of range `R`, norm at most `J` | norm at most `τ`, at most `n` at a link, and (H2), (H4) |
| Degrees of freedom at a position | one | up to `b` links, or none |
| Region `Λ` | any finite set | finite and **connected** |
| Constant | explicit (`uniformAreaLawConstantExplicit`) | exists; not made explicit |

**What the proof takes from the spins.** The bootstrap, the collar bound, the decomposition of the plane into two families of regions,
the scan, and the amplification are the argument of that proof, in part its Lean theorems and in part adapted versions
(`States/{AreaLawInterface,AreaLawScan,ScanBounds,AmplificationPadding}.lean`, `States/PEPS/SiteDimensions/`). This is not an independent proof.

**What is different.**

1. *Constants that do not see the on-site energy or the number of states*: the constraints, their tails and the sub-volume law contain only the
   terms that act on more than one site. The entropy of a site is bounded by its partition function.
2. *A cutoff that depends on the region.* At the scale `n` the heights are cut at `⌈log (n + d(e, c))⌉`. This needs no knowledge of the size
   of `Λ`, and all data near the region are powers of `log n`. The weight at large height decays faster than every
   exponential, by a comparison of energies (below).
3. *A different Hamiltonian at every scale.* The later steps are statements about one unit vector, and the entropies of `Ω` and of the
   ground state with the cutoff differ by a power of `1/n`.
4. *The number of the constraints far away is not bounded*, since the heights grow with the distance; it is at most quadratic in the distance.

*Paper remark.* For connected `Λ` the theorem for spins is a case of the present one: `κ = Fin q`, `f = 0`, `u = 0`, `Z = q`, and an operator on `m`
sites is a sum of at most `q^(2m)` products. This is no new proof of it, see above.

**The decay at large height.** Let `P_h` be the projection onto heights of at least `h` at the link `e`, `T_e` the sum of the terms that act on
`e`, and `k = n τ ≥ ‖T_e‖`. The operator `H - u_e - T_e` does not act on `e`, so with the state `o` at `e` the least energy gives
`H - u_e - T_e ≥ E₀ - k`. Hence `(inf_{i ≥ h} φ(i) - 2 k) ‖P_h Ω‖ ≤ k ‖P_{h-1} Ω‖`. Neither a symmetry nor the gap is used
(`LGT.LocalCutoff.exists_norm_cut_height_le`).

## What is not claimed

- **No gap is proved.** For which Hamiltonians (H6) holds, uniformly in `Λ`, is a separate question.
- (H6) is a gap on all states. A gap on a sector, for example the states that obey the Gauss law, has to be turned into (H6) first, for each gauge group by
  its own argument. For compact QED that is `LGT.CompactQED.isGappedGroundState_penalized`.
- `C` is not explicit, and nothing is said about its size, about `Δ → 0` or about a continuum limit. **The theorem says nothing about a mass
  gap, and it is not Wilson's area law for loops.**
- Two space dimensions, von Neumann entropy. Rényi entropies of order below one are not treated.
- The entropy is that of the tensor product of the links. For a gauge theory it is not the entropy of the algebra of gauge-invariant operators.
- The regions are sets of positions: links at the same position are not separated.
- **Not covered:** bosons with the usual hopping and `φ⁴` theories, whose terms are unbounded; fermions; label sets that depend on the
  link; disconnected `Λ`.
- We do not claim that the hypotheses are necessary. (H2) might be replaced: after the cutoff a term has at most as many products as the square of the
  dimension of its sites, whose logarithm is a power of `log n`; the recursion of the sub-volume law would have to be done with such factors. This was not
  tried. The upper bound in (H5) might be removed by a cap of `u_e` at large height; not tried either.
- "No earlier proof was found" is a statement about the search below, which was not exhaustive.

## Relation to the literature

Searches of 2027-01-02: the web; all arXiv entries since 2026-09-20 with "area law" in the abstract, and those since 2020 that also mention
bosons, rotors, unbounded operators or infinite dimension (titles, and the abstracts that looked close); the papers that cite arXiv:2203.16012,
arXiv:2411.02157, arXiv:1409.5946, arXiv:2103.02492 and arXiv:2207.07760 according to INSPIRE (titles, and the abstracts that looked close).
**No proof of a strict area law in two dimensions from a gap alone was found for sites with infinitely many states.** Every work below lacks at least one
of: two dimensions, infinitely many states, a hypothesis on the gap only, the bound without a logarithm.

- **Two dimensions, from a gap, finitely many states.** OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Theorem 1.1 (introduction read). The sites are `ℂ^q`, and the constant is `C(q, R, J, Δ)`. The paper names the harmonic lattices of
  arXiv:quant-ph/0505092 as the comparison with infinite-dimensional sites; these are Gaussian. D. Goel, Zenodo record 25522791, December 22, 2026
  (setting read), extends the theorem to ground spaces of bounded dimension; the sites are `ℂ^q` again.
- **Infinitely many states, from a gap, one dimension.** arXiv:2203.16012v2 and arXiv:2411.02157v2. The second, in the version of Nature Communications
  of May 20, 2026 (discussion read), calls the area law in higher dimensions "still intractable" and expects it under the further assumption of an adiabatic path to a
  model without interaction. Its bounds of the boson numbers hold in every dimension.
- **Infinitely many states, any dimension, from the specific heat.** arXiv:1409.5946v3, with a logarithm. Garratt and Abanin,
  arXiv:2604.14143v2 (read in part): bounds for subsystems of about half of the system from thermal entropies, in part "applicable to systems with both bounded and unbounded local Hilbert
  space dimensions"; for gapped systems, with a model of the specific heat, "the area law up to a multiplicative logarithmic correction".
- **Infinitely many states, any dimension, thermal states.** arXiv:2207.07760v3.

## Instances

- **Compact QED** with a penalty for static charges, `κ = ℤ`, `f(l) = |l|`, two links at a vertex: `LGT.CompactQED.isPlanarHamiltonian_planarTerm`,
  `hasSiteProducts_planarTerm`, `exists_isGappedGroundState_planarTerm`. The area law `LGT.CompactQED.exists_fluxEntropy_le`
  (`LGTLean/Examples/CompactQEDAreaLaw.lean`) is a corollary. For `40 e ≤ g⁴` the gap is proved.
- **Compact matrix groups**: `LGT.YangMills.exists_isPlanarHamiltonian`; see `area_law_compact_group.md`.
- *Paper remark:* quantum rotors, `κ = ℤ` and terms `cos(θ_x - θ_y)`, satisfy (H1)–(H5).

A change of the height by at most `D` becomes a change by at most one for the height `⌈f / D⌉` (*paper remark*).

## Where the steps are in Lean

| Step | File | Declarations |
|---|---|---|
| Hypotheses | `Reduction/LocalTail.lean`, `Reduction/LocalHamiltonian.lean` | `IsLocalInteraction`, `IsPlanarHamiltonian` |
| Decay at large height, cutoff | `Reduction/LocalTail.lean`, `Reduction/LocalCutoff.lean`, `States/PlanarCutoff.lean` | `exists_norm_cut_height_le`, `exists_isGapped_boxMatrix_of_tails`, `exists_isInvariantGroundState_posHeight` |
| Entropy without a cutoff, transfer | `Reduction/BoxEntropy.lean`, `States/PlanarEntropy.lean` | `LGT.BoxEntropy.tendsto_regionEntropy_boxState`, `abs_regionEntropy_boxState_sub_le`, `exists_abs_regionEntropy_posHeight_sub_le` |
| Links grouped into sites | `Net/GroupedSites.lean` | `ManyBody.groupEquiv`, `regionEntropy_groupVector` |
| Constraints, tail at a cut | `States/PlanarConstraints.lean` | `exists_constraints`, `surprisalTail_groupVector_le` |
| Initial bound | `States/PlanarInitial.lean`, `Net/ProductTerms/SubvolumeLaw.lean` | `exists_configEntropy_le_rpow` |
| Amplification, scan | `States/PlanarAmplification.lean`, `States/PlanarScan.lean` | `exists_amplification`, `exists_roughScanBound`, `exists_sharpScanBound` |
| The theorem | `States/PlanarAreaLaw.lean` | `exists_configEntropy_le_of_initial`, `exists_configEntropy_le` |

The count of the constraints at a site uses `(1 + log x)^a ≤ 3 a! x²`, so the power `a` in (H5) enters the powers of `log n` only.
