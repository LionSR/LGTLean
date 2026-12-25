# The area law from a gap for infinite-dimensional sites in the plane: the statement behind compact QED

**Status, 2026-12-25: proved in Lean.** The theorem is `LGT.LocalCutoff.exists_configEntropy_le` in
`LGTLean/States/PlanarAreaLaw.lean`, under (H1)–(H6). **The gap (H6) is a hypothesis.** The same file has
`exists_configEntropy_le_of_initial`, with the initial bound `C₀ r^(1 + e₀)` as a hypothesis in place of (H2). Compact QED is an
instance: `LGT.CompactQED.exists_fluxEntropy_le` is a corollary of a few lines (`LGTLean/Examples/CompactQEDAreaLaw.lean`). The file was written before the proof, as a proposal; the table and the list
are kept as a record of where the proof for compact QED used more.
The theorem for compact QED is `LGT.CompactQED.exists_fluxEntropy_le` (`area_law_result.md`). This note states the theorem of which it
should be an instance, and lists the places where the proof for compact QED uses more. It comes from a reading of
`CompactQED{FluxTail,ChargePenalty,LocalCutoff,CutoffEntropy,Constraints,VertexState,SubvolumeLaw,AreaLawReduction,Entropy,Amplification,Scan}.lean`.
Arguments marked *paper argument* are not checked in Lean. No search of the literature was made for the general statement.

## The statement

*Sites.* `Λ ⊂ ℤ²` finite with a connected graph of nearest neighbours. The site `v` has a set `X v` of configurations, of any
cardinality. States: `ℓ²(∏_v X v)`.

*Hamiltonian.* `H = ∑_v f_v(x_v) + ∑_j t_j`, with `f_v : X v → ℝ` and bounded self-adjoint operators `t_j`.

*Data:* `R`, `m`, `N`, `D` in `ℕ`, `J > 0`, `β`, `Z`, `c ≥ 0`, `a ∈ ℕ`, and `φ : ℕ → ℝ` with `φ → ∞`.

| | Hypothesis | Used for |
|---|---|---|
| (H1) | `t_j` acts on a set `S_j` of diameter at most `R`; at most `m` of the `S_j` contain a given site; `‖t_j‖ ≤ J` | everything |
| (H2) | `t_j` is a sum of at most `N` products of operators on the single sites of `S_j`, each product of norm at most `J` | the initial bound `r^(1 + e₀)` only |
| (H3) | `f_v ≥ 0`, `f_v(o_v) = 0` for some `o_v`, and `∑_{x} e^{-β f_v(x)} ≤ Z` | the entropy of a site |
| (H4) | a level `ℓ_v : X v → ℕ`, and `⟨x, t_j y⟩ = 0` unless `abs (ℓ_v(x_v) - ℓ_v(y_v)) ≤ D` for all `v` | the cutoff |
| (H5) | `φ(ℓ_v(x)) ≤ f_v(x) ≤ c (1 + ℓ_v(x))^a` | lower bound: decay of the weight at large level; upper bound: number of constraints and of states |
| (H6) | `Ω` is a normalized ground state with a gap `Δ > 0` on **all** of `ℓ²` | everything |

**Conclusion.** `S_Ω(A) ≤ C abs(∂A)` for every `A ⊆ Λ`, `C` a function of the data and of `Δ` only.

**Differences from the first proposal** (on-site energies with a partition function finite at every `β`, terms of finite range and
bounded norm that change the level by a bounded amount, a gap):

1. **(H2) has to be added for the present proof.** The sub-volume law bounds the entropy that a term creates across a cut by the
   logarithm of its number of products (`LGT.ProductTerms.HasProductTerms`), and a bound of the norm gives none. (H2) is used nowhere
   later, and can be replaced by the bound `C₀ r^(1 + e₀)` as a hypothesis. *Possibly it can be removed, not checked:* after a cut of the
   levels at `log n` near a region a term has at most as many products as the square of the dimension of its sites, whose logarithm is a
   power of `log n` by (H4) and (H5); the recursion of the sub-volume law would have to be done with such factors.
2. **The number of terms at a site has to be bounded** (`m`), or the terms summed by support.
3. **The upper bound in (H5) has to be added.** A site with the level cut at `h` gets of the order of `max f_v / J` constraints
   (`LGT.ProductTerms.copies`), and this must be a power of `log n` for `h = log n`. We did not find that it is necessary for the
   theorem; a cap of `f_v` at large level might remove it.
4. **The partition function is needed at one `β` only.** With (H5) it also bounds the number of states: at most
   `Z e^{β c (1 + h)^a}` have a level of at most `h`, so its logarithm is a power of `log n` for `h = log n`.
5. **The energy need not be quadratic.** `φ → ∞` is enough for a decay faster than every exponential, see (B) below.
6. **The square is not needed.** Connectedness of `Λ` is used, and its extension in place of `L`, see (F).

A sector is not a part of the general theorem: a gap on a sector is first turned into (H6), for each gauge group by its own
argument (`LGT.CompactQED.isGappedGroundState_penalized`; for compact groups step 2 of `area_law_compact_group.md`). The penalty terms
are then some of the `t_j`, and have to satisfy (H1), (H2) and (H4). Both known penalties do: the phases `e^{2πi ρ/K}`, and the products
`Θ_v(h_i)` of `area_law_compact_group.md`, which commute with the electric energy of every link.

## One frame for abelian and nonabelian groups

**The definitions are those of `LGTLean/Reduction/LocalTail.lean`.** States are `ℓ²(𝔼 → κ)`, with one set `κ` of configurations for all
sites and a height `f : κ → ℕ`, the level of (H4). The diagonal term is `∑_e u_e(k_e)`. The terms satisfy
`LGT.LocalCutoff.IsLocalInteraction T S f τ n`: `T_p` belongs to the algebra of the sites in `S_p`, is self-adjoint with norm at most
`τ`, at most `n` terms act on a site, and a term raises a height by at most one. This is (H1) without the diameter, and (H4) with `D = 1`;
a change by at most `D` becomes one for the height `⌈ℓ / D⌉` (*paper remark*). The gap is `LGT.FluxTail.IsGappedGroundState d T Ω E₀ Δ`, on
all states. No permutation occurs.

**The hypotheses are fixed** in `LGTLean/Reduction/LocalHamiltonian.lean`: `LGT.LocalCutoff.IsPlanarHamiltonian D pos T S f u o` extends
`IsLocalInteraction` by (H3), (H5), the diameter and the geometry, with the bounds `D : LGT.LocalCutoff.PlanarBounds`. The index set `𝔼` is
that of the **links**, with a position `pos e` in `Λ` and at most `b` links at a position; the grouping into vertices is inside the general
theorem. (H2) is separate, as `ManyBody.HasSiteProducts`, because it enters through the initial bound only. Compact QED with its
penalty satisfies all of them, with bounds that do not depend on `L` (`LGT.CompactQED.isPlanarHamiltonian_planarTerm`,
`hasSiteProducts_planarTerm`, `exists_isGappedGroundState_planarTerm` in `LGTLean/Examples/CompactQEDPlanar.lean`).
**The cutoff near a region is proved in this frame**, for every finite `Λ`: `LGT.LocalCutoff.exists_isGapped_boxMatrix_posHeight`
in `LGTLean/States/PlanarCutoff.lean`, with heights `⌈log (n + d(e, c))⌉`.

Instances: a `HopData` with permutations that act on few sites; compact QED with `X v = Fin 2 → ℤ` (the two outgoing links),
`ℓ_v = max_b abs (l_b)`, `D = 1`, `φ(h) = g² h²/2`, `f_v ≤ g² ℓ_v²`; quantum rotors, `X v = ℤ` and terms `cos(θ_x - θ_y)`; `SU(2)` in the
representation basis with the level twice the spin, `D = 1` for a plaquette. **Not covered:** bosons with the usual hopping, and `φ⁴`
theories, whose terms are unbounded.

## The list: where the proof for compact QED uses more

Kinds: *names* (only the types change), *lemma* (a short new general lemma), **argument** (a new proof is needed).

| | Place | What is used beyond the hypotheses | General version | Kind |
|---|---|---|---|---|
| A | `HopData.act`, `form`, `IsGappedGroundState`; `FluxTail`, `LocalCutoff`, `CutoffEntropy`, `Entropy` | configurations `E → ℤ`, hopping by permutations | the frame above, used in `LocalCutoff` already; the entropies are left | names |
| B | `CompactQEDFluxTail.isFluxCoordinate`, `LocalCutoff.exists_norm_cut_flux_le` | **the shift of the flux of one link commutes with all plaquette terms**, and the energy is exactly `(g²/2) l²` (`IsFluxCoordinate.exists_shift`) | **proved**: `LGT.LocalCutoff.exists_norm_cut_height_le`, by the vacuum argument below | done |
| C | `LocalCutoff.heightEmb`, `logHeight`; `CutoffEntropy.HeightConfig` | the interval `[-M_e, M_e]` of `ℤ`; heights at links | the finite set of states with level at most `M_v`; heights at sites. `logHeight` depends on the vertex of the link only | names |
| D | `LocalCutoff.exists_isGapped_boxMatrix_logHeight` | terms across the boundary of the box, found from the flow of the plaquette; the count of links | for `x` in the box and `y` outside, `⟨x, t_j y⟩ ≠ 0` implies that the level of `y` is too large at a site of `S_j`, by (H1); so the weight is at most `J ∑_{v ∈ S_j}` of the tails. **Proved**: `LGT.LocalCutoff.exists_isGapped_boxMatrix_of_tails` | done |
| E | `CutoffEntropy.abs_heightState_sub_le` | `log (2 M + 1)`, summed over the heights `M + i` as `log (2 M + 3) + i` | `log` of the number of states up to `M + i`, at most `log Z + β c (1 + M + i)^a`; the sum over `i` converges for tails faster than exponential | lemma |
| F | `AreaLawReduction.preconnected_rectangularDomain`, `rectRegion_eq_of_isSafe`; `Amplification.sufficientHeight`, `collar_eq_univ_of_le`; `Scan.dilation_eq_univ_of_le` | the `L × L` square | for a connected `Λ` with `L` its extension in the maximum distance. `rectRegion_eq_of_isSafe` is not needed: `LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow` holds for every `A` | names |
| G | `Constraints.vertexDim`, `fluxOf`, `windowOf`, `windowEquiv`, `sum_terms_eq_boxMatrix`; `VertexState.vertexVector`, `linksOf`, `regionEntropy_vertexVector` | links are grouped into vertices | nothing to prove if the frame has sites from the start; the grouping moves to the instance, once, on the level of `ℓ²` | names |
| H | `Constraints.plaquetteTerm_mem`, `penaltyTerm_mem`, `norm_vertexInteraction_le`, `card_filter_mem_termSupport_le`, `edist_le_of_mem_termSupport` | the form of the two kinds of terms; the numbers 4, 6 and 2 | the compression of `t_j` to a box of levels has the support, the norm and the products of `t_j` | lemma |
| I | `Constraints.norm_electricTerm_le`, `card_filter_anchor_le` | `g² h²`, giving `(1 + log n)² (d + 1)²` constraints | `c (1 + h)^a`, giving the power `a`; `exists_truncation` asks for `(d + 1)²`, which has to be reached by `log (n + d) ≤ (1 + log n)(1 + log (1 + d))` | lemma |
| J | `VertexState.card_crossingTerms_termSupport_le`, `surprisalTail_vertexVector_le` | the constant 216, the range 2 | a constant from `R` and `m` | lemma |
| K | `SubvolumeLaw.exists_entropy_restrictVector_le_rpow`, `States/PEPS/SubvolumeGauge` | the plaquette as two products of partial permutations; one finite set of fluxes for all links | (H2), (H3) and `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow_of_onsite`, which is general; the sites have to be padded to one dimension | lemma |
| L | `Amplification.log_vertexDim_logHeight_le`, and the data in `exists_amplification`, `exists_scan_vector` | `4 (3 + log n)`; `(1 + log n)²` | powers of `log n`. The class `PolyLog` and the statements on `ScanTerms` ask for no more | names |
| M | `Entropy.fluxMatrix`, `fluxEntropy`, `tendsto_regionEntropy_heightState` | rows and columns indexed by integer fluxes | `LGT.SiteEntropy.entanglementEntropy` of the matrix of a vector on `∏_v X v`; it has arbitrary index sets already | names |
| N | `ChargePenalty` | divergence, shift by a unit of flux | stays with the gauge group, outside of the general theorem | — |

`CompactQEDScan` uses compact QED through C, F, G, I and L only. `States/` (scan, amplification, bootstrap, assembly) uses none of it.

### The argument for (B)

Let `P_h` be the projection onto `ℓ_v ≥ h`, `T_v` the sum of the terms that act on `v`, and `k = m J ≥ ‖T_v‖`. The operator
`H - f_v - T_v` does not act on `v`, so with the state `o_v` at `v` the least energy gives `H - f_v - T_v ≥ E₀ - k`. Hence
`(inf_{i ≥ h} φ(i) - 2 k) ‖P_h Ω‖ ≤ k ‖P_{h - D} Ω‖`, and the weight decays faster than every exponential as `φ → ∞`. Neither a shift of the
flux nor a gap is used, and the constants do not depend on `Λ`. This is `LGT.LocalCutoff.exists_norm_cut_height_le`; it was
found and proved in Lean independently of this note.

## Where the steps are in Lean

| Rows | File | Declarations |
|---|---|---|
| B, D | `Reduction/LocalTail.lean`, `Reduction/LocalCutoff.lean` | `exists_norm_cut_height_le`, `exists_isGapped_boxMatrix_of_tails` |
| C, I | `States/PlanarCutoff.lean` | `posHeight`, `exists_isGapped_boxMatrix_posHeight` |
| A, E, M | `Reduction/BoxEntropy.lean`, `States/PlanarEntropy.lean` | `LGT.BoxEntropy.configEntropy`, `abs_regionEntropy_boxState_sub_le`, `exists_abs_regionEntropy_posHeight_sub_le` |
| G | `Net/GroupedSites.lean` | `ManyBody.groupEquiv`, `regionEntropy_groupVector` |
| H, I, J | `States/PlanarConstraints.lean` | `exists_constraints_of_isGapped`, `surprisalTail_groupVector_le` |
| K | `States/PlanarInitial.lean`, `Net/ProductTerms/SubvolumeLaw.lean` | `exists_configEntropy_le_rpow` |
| F, L | `States/PlanarAmplification.lean`, `States/PlanarScan.lean` | `exists_amplification`, `exists_roughScanBound`, `exists_sharpScanBound` |
| the theorem | `States/PlanarAreaLaw.lean` | `exists_configEntropy_le_of_initial`, `exists_configEntropy_le` |

Row K needed no padding of the sites to one dimension: the sub-volume law now allows a number of states that depends on the site. The
count of the constraints uses `(1 + log x)^a ≤ 3 a! x²`.

**Compact QED** satisfies the hypotheses by `isPlanarHamiltonian_planarTerm`, `hasSiteProducts_planarTerm` and
`exists_isGappedGroundState_planarTerm`. The files `CompactQED{Constraints,VertexState,SubvolumeLaw,AreaLawReduction,Amplification,Scan}.lean`,
to which the list above refers, were removed: their statements are those of the general files above.

## What can fail

- The compression of a product term (H2) for a `t_j` that is a sum of products that do not change the level by a bounded amount one by
  one. It does not matter: (H4) is asked of `t_j`, and a compression to a box of levels keeps products.
- `Z` and `c`, `a`, `φ` have to be the same for all sites. Without this the constants would depend on `Λ`.
