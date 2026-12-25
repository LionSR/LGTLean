# The area law from a gap for infinite-dimensional sites in the plane: the statement behind compact QED

**Status, 2026-12-25: a proposal, before the refactoring. Nothing in this file is proved in Lean unless a declaration is named.**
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

`HopData` (weighted permutations) is too narrow for a nonabelian plaquette, and `LGT.FluxTail.IsGappedGroundState d T Ω E₀ Δ` of
`Reduction/GroundStateBox.lean`, a diagonal function plus **any** bounded self-adjoint operator `T`, is wide enough for both. The proposal is
one structure on top of it, in a new file of definitions shared with the compact groups:

- `X : V → Type`, `f : ∀ v, X v → ℝ`, `lev : ∀ v, X v → ℕ`, supports `S : κ → Finset V`, and `t : κ → ℓ²(∀ v, X v) →L[ℂ] ℓ²(∀ v, X v)`;
- fields for (H1)–(H5). *Acts on `S_j`* in terms of matrix elements: `⟨x, t_j y⟩` vanishes unless `x = y` outside `S_j`, and does not
  change if `x` and `y` are changed outside `S_j` in the same way;
- (H6) is `IsGappedGroundState (fun x ↦ ∑ v, f v (x v)) (∑ j, t j) Ω E₀ Δ`, with no new definition.

Instances: a `HopData` with permutations that act on few sites; compact QED with `X v = Fin 2 → ℤ` (the two outgoing links),
`ℓ_v = max_b abs (l_b)`, `D = 1`, `φ(h) = g² h²/2`, `f_v ≤ g² ℓ_v²`; quantum rotors, `X v = ℤ` and terms `cos(θ_x - θ_y)`; `SU(2)` in the
representation basis with the level twice the spin, `D = 1` for a plaquette. **Not covered:** bosons with the usual hopping, and `φ⁴`
theories, whose terms are unbounded.

## The list: where the proof for compact QED uses more

Kinds: *names* (only the types change), *lemma* (a short new general lemma), **argument** (a new proof is needed).

| | Place | What is used beyond the hypotheses | General version | Kind |
|---|---|---|---|---|
| A | `HopData.act`, `form`, `IsGappedGroundState`; `FluxTail`, `LocalCutoff`, `CutoffEntropy`, `Entropy` | configurations `E → ℤ`, hopping by permutations | the frame above. `exists_isGapped_boxMatrix_of_crossing` takes any bounded `T` already | names |
| B | `CompactQEDFluxTail.isFluxCoordinate`, `LocalCutoff.exists_norm_cut_flux_le` | **the shift of the flux of one link commutes with all plaquette terms**, and the energy is exactly `(g²/2) l²` (`IsFluxCoordinate.exists_shift`) | the vacuum argument below | **argument** |
| C | `LocalCutoff.heightEmb`, `logHeight`; `CutoffEntropy.HeightConfig` | the interval `[-M_e, M_e]` of `ℤ`; heights at links | the finite set of states with level at most `M_v`; heights at sites. `logHeight` depends on the vertex of the link only | names |
| D | `LocalCutoff.exists_isGapped_boxMatrix_logHeight` | terms across the boundary of the box, found from the flow of the plaquette; the count of links | for `x` in the box and `y` outside, `⟨x, t_j y⟩ ≠ 0` implies that the level of `y` is too large at a site of `S_j`, by (H1); so the weight is at most `J ∑_{v ∈ S_j}` of the tails | lemma |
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

### The new argument, (B): the weight at large level

*Paper argument.* Let `P_h` be the projection onto `ℓ_v ≥ h`, `T_v` the sum of the terms that act on `v`, and `k = m J ≥ ‖T_v‖`.

1. *Lower bound.* `H - f_v - T_v` does not act on the site `v`. Put `v` into the state `o_v`, with `f_v(o_v) = 0`: for every `z` on the
   other sites `E₀ ‖z‖² ≤ ⟨z ⊗ o_v, H (z ⊗ o_v)⟩ ≤ ⟨z, (H - f_v - T_v) z⟩ + k ‖z‖²`. So `H - f_v - T_v ≥ E₀ - k`, and on the range of
   `P_h` one has `H ≥ E₀ - 2 k + inf_{i ≥ h} φ(i)`.
2. *Recursion.* `P_h` commutes with every term except `T_v`, so `P_h (H - E₀) P_h Ω = -P_h T_v (1 - P_h) Ω`, and by (H4) only the levels
   in `[h - D, h)` enter: `(inf_{i ≥ h} φ(i) - 2 k) ‖P_h Ω‖ ≤ k ‖P_{h - D} Ω‖`.
3. As `φ → ∞` the ratio of two consecutive weights tends to zero. Hence for every `s` there is `h₀`, a function of the data, `s` and `φ`, with
   `‖P_h Ω‖ ≤ e^{-s h}` for `h ≥ h₀`.

Neither a shift nor the gap is used, and the constants do not depend on `Λ`. The first step is the comparison that
`LGT.SiteEntropy.regionEntropy_singleton_le` makes for finite dimensions. In step 2 `Ω` need not be in the domain of a form: the levels
have to be cut above, and the cut removed. For compact QED this would replace the tail of Tong, Albert, McClean, Preskill and Su in this
proof, with a weaker rate; the present theorem on the flux tail stays, as a stronger statement.

## Order of the work

1. The file of definitions, agreed between the abelian and the nonabelian side.
2. (B), because it is the only new argument; if it fails in Lean, `φ` has to be restricted.
3. D, H and I: the cutoff and the constraints. E: the entropies. K: the initial bound.
4. F, L, J: reduction, amplification and scan, with the present files as the text.
5. Compact QED as an instance: G once, on the level of `ℓ²`. **The present statements of `CompactQED*` stay as corollaries with their names,
   and their proofs are replaced**, so that there is one proof and no second definition.

## What can fail

- (B) for `Ω` with unbounded `f_v`: finite sums of `f_v(x) abs(Ω x)²` have to be justified. The same difficulty was solved in
  `Reduction/GroundStateBox.lean`.
- The compression of a product term (H2) for a `t_j` that is a sum of products that do not change the level by a bounded amount one by
  one. It does not matter: (H4) is asked of `t_j`, and a compression to a box of levels keeps products.
- `Z` and `c`, `a`, `φ` have to be the same for all sites. Without this the constants would depend on `Λ`.
