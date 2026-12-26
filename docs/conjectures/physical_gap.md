# Is a gap on the gauge-invariant states enough? The uses of the gap, one by one

**Status, 2026-12-25.** Proved in Lean: **the area law for planar Hamiltonians from a gap on the functions that are invariant under a local symmetry, with exponential tails of the heights as the second hypothesis** (`LGT.LocalCutoff.exists_configEntropy_le_of_groundState`, section "The general theorem"). The theorem for a gap on all states is its case without a symmetry. The tails follow from (M) (`LGT.LocalCutoff.exists_configEntropy_le_of_height_le`). **The corollary for a compact matrix group with commuting matter at every coupling** is `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap` (`Examples/CompactGroupMatterPhysicalGap.lean`), with the gap on the gauge-invariant states and (M) as the two hypotheses on the ground state. **The approximation by projected entangled pair states** follows from the same two hypotheses, for planar Hamiltonians (`LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le`, section "PEPS") and for a compact matrix group with commuting matter at every coupling, where the network is gauge invariant (`LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap`, `Examples/CompactGroupMatterPhysicalGapPEPS.lean`). **Fermions of any mass at any coupling**, for a group with a parity element such as `SU(N)` with `N` even: the same two hypotheses give the area law and a nearby fermionic projected entangled pair state (section "Fermions"). **On the torus (M) follows from the gap**, for translation-invariant couplings and matter with a gauge-invariant vector at a vertex, so the area law with commuting matter holds with the gap on the gauge-invariant states as the only hypothesis on the ground state (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`, section "The torus"). The arguments of this file are paper arguments, unrefereed, unless a declaration is named.

The question: the area law and the
PEPS theorem with matter (`LGT.YangMills.IsLinkBasis.exists_groundState_matter`, `exists_hasGaussPEPS_of_gap`) ask for a gap on *all* states. At a general coupling only the gap on the gauge-invariant states is
physical. `area_law_matter.md`, "The first obstacle", reduces one to the other by a condition (S), that static charges on a set `S` of vertices lower the energy by at most `C |S|`, which we cannot prove.

## Verdict

- **(S) is not needed for the gap in the argument.** Wherever a gap is applied to a vector, the vector can be chosen gauge invariant, or the Hamiltonian can be replaced by positive constraints to which `1 - P_v` is added.
- **One step does not use a gap at all but the least energy on all states: the cutoff of the flux.** The tail of the flux on a link `e` is proved by replacing the state of `e` by the vacuum. The new vector violates the Gauss
  law at both ends of `e`. There the argument needs that `E₀` is, up to a constant, a lower bound of the energy with such a pair of charges. This is (S) for the pair, with charges of any size, and we have no proof of it either.
- **It can be replaced by a condition on `Ω` alone:**

  **(M)** `⟨Ω, u_e Ω⟩ ≤ ε` for every site `e`: the mean electric energy of a link is bounded.

  Given (M), the gap on the gauge-invariant states gives exponential tails of the flux, see "The cutoff". In the general theorem it is stated for the heights, `⟨f_e⟩ ≤ ε`, with heights that may depend on the site. It is a condition next to the gap and not a part of it.
- **So, on paper: area law and PEPS from the gap on the gauge-invariant states and (M).** For both the argument is changed in several places, and the changes are not small.

(M) holds in the pure theory (its least energy is that of a gauge-invariant state) and whenever (S) holds for pairs. If all links are equivalent under symmetries of the Hamiltonian, as on a torus, it holds with
`ε` from `Σ_e ⟨u_e⟩ ≤ 2 Σ_p ‖T_p‖`, which follows from the trial state `|o⟩`, if this is gauge invariant. On an open square the same sum bounds the average over the links only. The case of the torus is proved in Lean, see "The torus". **We have neither a proof of (M) in general nor a counterexample.** A proof
would have to exclude that flux is focused on a link by its surroundings; with couplings `a_e` that vary from link to link this is not obvious even for the classical energy `Σ a_e k_e²` with given charges.

## What is assumed of the Gauss law

A projection `P_v` that is strictly local and commutes with all terms is **not** enough. The transformations have to be **products of unitary operators of the single sites**, `Θ_v(g) = ⊗_e θ_{v,g,e}`, which commute with all terms, with the energies `u_e`
and with the heights. Then, for every set `B` of sites, `Θ_v(g) = U_B(g) ⊗ U_{Bᶜ}(g)`. If `Θ_v(g) Ω = Ω`, the reduced state `ρ_B` commutes with `U_B(g)`. So **`F(ρ_B) Ω` is gauge invariant for every function `F`**. This is the reason why most trial states below are
physical. It holds for links and commuting matter, and for the transformed fermions of `area_law_matter.md`, since the sign function `W` commutes with the gauge transformations.

`H` is used in the form `H_λ = H + λ Σ_v (1 - P_v)`. In a finite region `H ≥ -‖T‖`, so for `λ ≥ ‖T‖ + E₀ + Δ` a gap `Δ` on the gauge-invariant states is one of `H_λ` on all states. This `λ` is of the order of the volume.
**The point is that no constant may depend on `λ`.** It does not where the `λ`-terms vanish on the vectors that are used.

## The table: area law

"Physical gap" means: the gap on the gauge-invariant states is enough.

| # | Step | File | How the gap on all states enters | Physical gap enough? |
|---|---|---|---|---|
| 1 | Tail of the flux | `Reduction/LocalTail.lean`, `le_form_rest`, `exists_norm_cut_height_le_of_gap` | not the gap: `E₀` is a lower bound of the energy of a state in which a link was set to the vacuum | **No.** With (M): yes, by another proof |
| 2 | Gap of the Hamiltonian with cutoff | `Reduction/LocalCutoff.lean`, `exists_isGapped_boxMatrix_of_tails` | trial states with a cutoff of heights | Yes. The cutoff commutes with `Θ_v(g)`. The theorem has a further operator `R` that commutes with the cutoff: take `R = λ Σ (1 - P_v)` |
| 3 | Entropy of a site | `Net/ProductTerms/SiteEntropy.lean` | as 1, the vacuum at a site | Follows from (M) and the partition function, without a gap |
| 4 | Positive constraints | `Net/ProductTerms/PositiveConstraints.lean`, `States/PlanarConstraints.lean` | `H - E₀ ≥ Δ (1 - \|Ω⟩⟨Ω\|)` | Yes, see "The constraints". The proposal of points 1–3 is correct here |
| 5 | Tail of the surprisal at a cut | `Net/CrossingTermTails.lean`, on QICLean `Entropy.gap_surprisalMoment` | the vector `ρ_B^{u/2} Ω` | Yes, it is gauge invariant. QICLean's statement has the gap on all states as its hypothesis, so three statements have to be proved again with the gap for these vectors only |
| 6 | Initial bound `S ≤ C r^(1+e₀)` | `Net/ProductTerms/{BufferDiscount,SubvolumeLaw}.lean` | the vector `K_m ⋯ K_1 Ω` with filters `K_j` on nested regions that maximize its norm | Yes, after a change: maximize over gauge-invariant filters only. **The largest piece of work**, see "The filters" |
| 7 | Scan, both uses | `States/{PlanarScan,AreaLawScan}.lean` | the constraints only | Yes, from 4 |
| 8 | Amplification | `States/PlanarAmplification.lean` | the constraints and 5 | Yes |
| 9 | From these bounds to the area law | `States/AreaLawInterface.lean` | no Hamiltonian | — |

## The table: PEPS, in addition

| # | Step | File | How the gap on all states enters | Physical gap enough? |
|---|---|---|---|---|
| 10 | One cutoff for all links | `States/UniformCutoff.lean` | as 1 and 2 | With (M). **In Lean**: `LGT.LocalCutoff.exists_uniform_cutoff` |
| 11 | Patches | `Net/ProductTerms/PatchEnergy.lean`, `States/PEPS/PatchSupply.lean` | a product of filters `(x_j + b)^{-a/2}` on nested squares that minimizes a norm | Yes, after the same change as in 6. **In Lean**: `LGT.ProductTerms.adaptivePatchSupply_of_invariantGap`, `Net/InvariantFilter/{PatchStationarity,PatchMinimum}.lean` |
| 12 | Information reset | `States/PEPS/InformationReset.lean`, on TNLean `reset_localized_filter_of_supported_gaussian` | gap of `K = H ⊗ 1 + 1 ⊗ H` and of `F_A K F_A` on `V (Ω ⊗ Ω)`, `V` any operator on the buffer | Yes, after a change, see "The reset". **In Lean**: `LGT.ProductTerms.information_reset_onsite`. The swapped state indeed violates the Gauss law of the two copies at the boundary of `A`, but not the exchanged Gauss law |
| 13 | Gauge invariance of the network | `States/PEPS/InvariantSites.lean` | no gap | — |

## The cutoff

**Proved in Lean** (`Reduction/HeightConcentration.lean`): `LGT.LocalCutoff.exists_norm_cut_height_sq_le`. The gap is assumed for the vectors `F Ω` only, `F` a real function of the heights (`HasHeightGap`). If `f_e` exceeds `m` with probability at most `1/4`, it exceeds `M` with
probability at most `16 e^{-t (M - m)}`, `t > 0` a function of `n`, `τ` and `Δ`. The bound `m` follows from (M) by `norm_cut_height_sq_le_of_mean_energy`. The argument, with one step in place of the recursion:

Let `f_e` be the height of the site `e`, `g` a bounded real function and `ψ = g(f_e) Ω`. **`ψ` is gauge invariant**, since the heights are. With `T_p` changing `f_e` by at most one and at most `n` terms at `e`,

`⟨ψ, (H - E₀) ψ⟩ = ½ Σ_{p ∋ e} Σ_{x,y} (g(x) - g(y))² \overline{Ω(x)} T_p(x,y) Ω(y)`,

so with the gap `Δ ‖ψ - ⟨Ω, ψ⟩ Ω‖² ≤ ⟨ψ, (H - E₀) ψ⟩`. For `g = e^{t f_e / 2}`, cut off at a large height, the right side is at most `C n τ t² ‖ψ‖²` for `t ≤ 1`, and with `M(t) = ⟨Ω, e^{t f_e} Ω⟩`

`(1 - C n τ t² / Δ) M(t) ≤ M(t/2)²`.

This is the inequality of the surprisal in step 5. If `f_e ≤ m` with probability at least `3/4`, then `M(t/2) ≤ e^{t m/2} + M(t)^{1/2}/2`, so that `M(t) ≤ 16 e^{t m}` for small `t`, and the tail follows. The bound `m` comes from (M) and the growth of `u_e`. Three remarks.

- The rate `t` is fixed, while the proof uses `‖1_{f_e > M} Ω‖ ≤ e^{-A M}` for any `A`. This is harmless: `⌊f_e / k⌋` is also changed by at most one, grows, and its power bound is as before. So one replaces the height by it, and nothing else changes.
- The gap alone cannot bound `m`: it says that the flux of a link is concentrated, not where.
- For the PEPS on the `L × L` square alone, a bound of `m` by a power of `L` would be enough for the number of states, and it holds without (M). But the constants of the area law, which the PEPS theorem uses, need (M).

## Abelian groups: does (M) follow from the gap?

*The idea.* For `U(1)` a term changes the flux `l_e` itself, not only `|l_e|`, by at most one, and `F(l_e) Ω` is gauge invariant. So the gap gives `Δ Var(l_e) ≤ C n τ` and exponential moments of `l_e - m_e`, `m_e` an integer next to the mean. With the height `f_e(l) = |l - m_e|`
one has `⟨f_e⟩ ≤ ε(Δ, n, τ)`, and `#{f_e ≤ M} = 2 M + 1` whatever `m_e` is. *This part is correct*, and so are the consequences for the cutoff, the number of states, and the entropy of a site, `S(e) ≤ ⟨f_e⟩ + log Σ_l e^{-f_e(l)}`, where the energy does not enter.

*What is missing: the number of the constraints.* The on-site energy enters in one more place. In `exists_positiveConstraints_onsite` a term `K_x` on one site is divided into about `‖K_x‖ / J` copies, each with its own constraint, and the scan and the amplification need at most a power of `log n` constraints at a site
(`PlanarBounds.countConst`, from `IsPlanarHamiltonian.energy_le`). In the window `|l - m_e| ≤ M` one may subtract `a m_e²`, and what is left is `a (l - m_e)² + 2 a m_e (l - m_e)`. The first part is bounded by `a M²`, but **the slope `2 a m_e` is not bounded** by the gap.

*A partial way out; paper argument.* The slopes `λ_e = 2 a_e m_e` matter only up to the Gauss law.

- For a closed path `C` the Wilson loop `W_C` is unitary and gauge invariant, so `W_C Ω` and `W_C† Ω` have at least the energy `E₀`. The energy changes by `± Σ_C λ_e` up to `C₁ |C|`. So `|Σ_C λ_e| ≤ C₁ |C|` for **every** closed path.
- Then there is a function `φ` on the vertices with `|λ_e - (dφ)_e| ≤ C₁` for every link (a potential exists, since no closed path has a negative weight for the weights `C₁ ± λ_e`).
- By the Gauss law `Σ_e (dφ)_e l_e` is a sum `Σ_v φ_v q_v` over the charges of the matter, up to a sign. So on the gauge-invariant states `H` equals a Hamiltonian with bounded slopes on the links and the additional on-site terms `φ_v q_v`.

**Without matter this removes the slopes**, and the pure `U(1)` theory needs no (M). (There (M) is proved already.) **With matter the potentials `φ_v` remain**, and we have no bound of them. Where `φ_v` is large one expects `q_v` to be almost constant, so that the term should do no harm, but this is not worked out.
So for `U(1)` with matter the hypothesis can be weakened, from a bound of the flux to one of the slopes `λ_e` up to a gradient and of `φ`, but not removed.

*`ℤ_N`.* For fixed `N` the heights are bounded and (M) is empty; the constants depend on `N`.

*Nonabelian groups.* There (M) is not an artefact. The entropy of a set of links contains `⟨log dim⟩` of the representations at the cut. If the mean height of the links at the cut is large, so is this part of the entropy in general.

## The constraints

`P_v` commutes with `H` and with every term `h`, so the evolution of `h` under `H_λ` is that under `H`. So are the filtered terms and their tails. By `SpectralFilter.positive_replacement` for `H_λ`, the constraints `k_i` made from the terms of `H` satisfy
`Σ_i k_i ≥ (Δ/c) (1 - |Ω⟩⟨Ω|)` on the gauge-invariant states, with `c` independent of `λ`. All `k_i` are positive and commute with the `P_v`. On the orthogonal complement of the gauge-invariant states `Σ_v (1 - P_v) ≥ 1`. Therefore

`Σ_i k_i + Σ_v (1 - P_v) ≥ min(Δ/c, 1) (1 - |Ω⟩⟨Ω|)` on all states.

The new constraints are strictly local, one at every vertex. **Their operator rank plays no role** (point 4 of the proposal): the scan and the amplification use the number of states of a site, which with the cutoff is at most exponential in a power of `log n`, and not the number of products
of a constraint. Finite averages over the group are not needed.

**Proved in Lean**, for a projection `P` that commutes with every on-site term and every interaction term:

- `LGT.ProductTerms.exists_positiveConstraints_onsite_of_commute`: with a gap `Δ` on the range of `P`, `P Ω = Ω`, the constraints satisfy `Σ k_i + W ≥ min(Δ/c, 1) (1 - |Ω⟩⟨Ω|)` for every `W ≥ 1 - P`, with the tails of `exists_positiveConstraints_onsite`. The latter is now the case `P = 1`.
- `SpectralFilter.exists_projection_of_commute`: the product `P` of commuting projections `P_v` satisfies `1 - P ≤ Σ_v (1 - P_v)`, so that `W = Σ_v (1 - P_v)` is allowed.

Not proved in Lean: the version with a cutoff for the constraints of the plane, `States/PlanarConstraints.lean`.

## The surprisal

**Proved in Lean** (`Net/FilteredSurprisal.lean`): `LGT.CrossingTerms.surprisalTail_cut_le_of_marginalGap`, the tail of the surprisal of `ρ_B` with the constants of `surprisalTail_cut_le`. The gap is assumed for the vectors `g(ρ_B) Ω` only, `g` a real function, and `E₀` need not be the least energy.
These vectors are invariant under every product `U_B ⊗ U_{Bᶜ}` of unitary matrices that leaves `Ω` invariant: `Entropy.commute_partialTraceRight_of_kronecker` and `Entropy.kronecker_mulVec_cfc_eq`.

## The filters

The constraints cannot replace `H` in step 6. There the energy of a term that crosses a cut is bounded by `Σ ‖c‖ ‖d‖` over a decomposition into products, and no such bound is known for the evolved terms. And `H_λ` cannot be used on vectors that are not gauge invariant. We did not see a way around
gauge-invariant filters. Let `𝒜_D` be the algebra of the operators on `D` that commute with `U_D(g)` for all vertices.

- If all `K_j ∈ 𝒜_{D_j}`, then `φ = K_m ⋯ K_1 Ω` is gauge invariant and its reduced state on `D_j` is in `𝒜_{D_j}`.
- *Stationarity in `𝒜_D`.* The condition is tested with skew-Hermitian `b ∈ 𝒜_D`. The operator `M = K⁻¹ ρ K` lies in `𝒜_D`, and so does `b = M - Mᴴ`, the only `b` that the proof needs. So `K` commutes with `ρ` as before. The condition on the eigenvalues is tested with projections in `𝒜_D`. Then the bound of the energy
  (`re_inner_sub_le_of_chain`) applies as it is.
- *The trial filters.* The lower bound of the optimum uses the projection on one Schmidt vector of `X`. It is not in `𝒜_X`; a minimal projection of `𝒜_X` has the dimension `d` of a representation of the transformations at the vertices on the boundary of `X`. This costs a term `⟨log d⟩` in
  `2 (S(X ∪ T') - S(T')) ≤ S(X) + …`, zero for an abelian group. It is at most a constant times `|∂X|` by (M), and an error of the order `r` is harmless in a recursion for `r^(1+e₀)`, `e₀ > 0`.

QICLean's proofs (`ManyBody/Entropy/Filter/{Optimizer,Stationarity,Maximizer,Chain,BufferDiscount}.lean`) are written for all filters and have to be repeated for `𝒜_D`. The same holds for `PatchStationarity.lean` in step 11, where no trial projection occurs.

**Proved in Lean** (`Net/InvariantFilter/{Symmetry,Stationarity,Optimum,Pins}.lean`). An on-site symmetry `G` is a set of unitary matrices, closed under the adjoint, that map the operators on each region to operators on the same region, such as products `⊗_v u_v`. `𝒜_D` is the set of the matrices on `D` that commute with `G`, and it need not be given otherwise.

- `Entropy.forall_clipped_of_max_invariant`: the filters that maximize the norm in the algebras `𝒜_{D_j}` commute with the states and are clipped. This contains QICLean's theorem for all filters.
- `Entropy.HasInvariantPins`: the cost of the symmetry on a region `X`, `Σ λ_i d_i log d_i` for a resolution of the identity by projections `p_i ∈ 𝒜_X` of rank `d_i` on eigenspaces of the state of `X`; the number `λ_i d_i` is the probability of `p_i`.
- `LGT.ProductTerms.two_mul_condEntropy_le`: the discount from a buffer with a gap **on the invariant vectors** and the cost `δ` of `X` as an additional term. The coefficient of `δ` is one.
- `LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow_of_invariantGap`: **the sub-volume law from a gap on the invariant vectors**, if the cost of a rectangle of side `r` is at most `L r`. The theorems for a gap on all vectors are now the case of the trivial symmetry, where the cost is zero (`Entropy.hasInvariantPins_trivial`).

**The cost, without representations.** The argument above for the cost uses the irreducible representations of the transformations at the boundary of `X`. There is an elementary one, proved in Lean (`Net/InvariantFilter/{PinCost,LocalSymmetry}.lean`).

- `Entropy.hasInvariantPins_of_projections`: let `q_j` be projections on `X` with sum 1 and ranks `r_j`, and `Q` Hermitian with `Q ρ = ρ` and all `Q q_j Q ∈ 𝒜_X`. Then the cost is at most `Σ_j tr(ρ q_j) log r_j`. Take the `p_i` minimal in `𝒜_X`. If `λ_i ≠ 0`, then `p_i q_j p_i = c p_i`, and `c ≠ 0` implies `d_i ≤ r_j`.
- `Entropy.hasInvariantPins_of_class`: for a *local* symmetry (`ManyBody.LocalSymmetry`: commuting sets of unitary matrices, one for every vertex, supported near the vertex), the vertices inside of `X` do not contribute. If the transformations at the other vertices do not change the class `c(σ)` of a configuration `σ` of `X`, the cost is at most the mean of `log #{τ : c(τ) = c(σ)}`.

For a gauge theory `c(σ)` consists of the states of the links that only the vertices inside of `X` act on, and of the heights of the other links of `X`. So the cost is at most `Σ_e ⟨log N(f_e)⟩`, the sum over the links of `X` at its boundary, with `N(m)` the number of states of a link with height `m`. This is of the order of the boundary by (M).

The last step is proved in Lean for planar Hamiltonians (`States/PlanarSymmetryCost.lean`): `LGT.LocalCutoff.IsPlanarHamiltonian.hasInvariantPins`, with the mean of `(1 + f)^a` bounded by the tails (`LGT.LocalCutoff.sum_mul_one_add_height_pow_le`).

## The reset

The operator `V` on the buffer that TNLean chooses is not invariant under the exchanged symmetry. The way out is a penalty for the vectors that are not invariant, which drops out of the evolution of `V` except near the buffer and near the boundary of `A`.

TNLean's lemma is used as it is, for `H_λ = H + λ Σ_v (1 - P_v)` with `λ` so large that `H_λ` has the gap on all vectors. It asks, for every `V` on the buffer, for a local operator near the truncated Gaussian average of `e^{i t F K_λ F} V e^{-i t K_λ}`, `K_λ = K + λ N`. Since `K` commutes with `N`, this operator is `e^{i t F K F} V_t e^{-i t K}` with `V_t = e^{i t λ F N F} V e^{-i t λ N}`. The terms of `N` at the vertices whose sites do not meet the buffer and do not cross the boundary of `A` commute with `V` and are not changed by `F`, so they cancel in `V_t`. So `V_t` is an operator of norm at most `‖V‖` on a neighbourhood of the buffer and of the boundary of `A`, for every `λ` and `t`, and the evolution under `K` is local with constants independent of `λ`.

The vertices whose sites cross `A` have to be counted as near: they need not meet the buffer if `A` and `C` touch.

**Proved in Lean:**

- `ManyBody.LocalSymmetry.penalty` and `ManyBody.IsInvariantGroundState.exists_penalty` (`Net/InvariantFilter/Penalty.lean`): local terms of range `R`, positive, that commute with each other and with `H`, vanish on `Ω`, and with which the gap `Δ` on the invariant vectors is one on all vectors. Their norm is of the order of the volume.
- `LGT.ProductTerms.exists_supported_gaussian_integral_dressed` (`Net/ProductTerms/DressedLocalization.lean`): the localization with such terms, with constants that do not depend on their norm.
- `LGT.ProductTerms.information_reset_onsite` (`States/PEPS/InformationReset.lean`): the reset, with a neighbourhood that is wider by `2R + 1`. The theorem for a gap on all vectors is the case without penalties.

## PEPS

**Proved in Lean.** `LGT.ProductTerms.IsProductTermGroundState` now asks for a gap on the invariant vectors of some local symmetry, and `exists_hasPEPSApproximation` (`States/PEPS/PolynomialApproximation.lean`) holds with it. For planar Hamiltonians without a cutoff (`States/PEPS/SiteApproximation.lean`):

- `LGT.LocalCutoff.exists_hasNearbySitePEPS_of_groundState`: from the gap on the invariant functions and the tails (`IsPlanarGroundState`);
- `LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le`: from the gap on the invariant functions and (M) in the weak form;
- `LGT.LocalCutoff.exists_hasNearbySitePEPS`: from a gap on all states, a corollary of the first.

The number of states of a site with height at most `M` has to be at most `C e^(a M)`.

*Compact matrix groups with commuting matter.* `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap`: with the hypotheses of the area law `exists_configEntropy_le_matter_of_physical_gap` and `L ≥ 1`, a gauge-invariant unit vector within `3/(2 (L + 1))` of `Ω` is a multiple of a projected entangled pair state with bond dimensions at most `A (L + 1)^w`. The single tensors are not shown to be symmetric.

## Fermions

**Proved in Lean** (`Examples/CompactGroupFermionPhysicalGap.lean`, `Examples/CompactGroupFermionPhysicalGapPEPS.lean`), for canonical fermions and a compact matrix group with a central element `z`, `z² = 1`, `D(z) = -1`, that acts on the fermions as their parity (`IsFermionic`):

- `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap`: let `Ψ` be an eigenvector in the physical states with a gap `Δ` on them, and `P(ev(k_e) > ε) ≤ 1/4` for every link. Then the entropy of the fermions and the links of every set `A` of vertices is at most `C |∂A|`.
- `LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_physical_gap`: under the same hypotheses and for `L ≥ 1`, `Ψ` is within `3/(2 (L + 1))` of a gauge-invariant fermionic projected entangled pair state with bond spaces of dimension at most `A (L + 1)^w`.
- `LGT.YangMills.exists_lightFermions_specialUnitary` (`Examples/SpecialUnitaryLightFermions.lean`): both for `SU(N)` with `N` even and the Kogut–Susskind couplings, any `g ≠ 0`, any bounded masses `m_v` and any bounded hopping amplitudes.

**The corner of the open square.** The lattice `squareLinks L` of this file has a vertex without links, the last corner. The empty and the full vertex are gauge invariant there, and their energies differ by `N m`, `m` the mass of the corner. So a gap `Δ` on the gauge-invariant states implies `Δ ≤ N |m|`: with all masses zero the hypothesis cannot hold, and with a uniform mass `m` only for `|m| ≥ Δ/N`. The corner is not coupled to the rest. With a mass `|m| ≥ Δ/N` at the corner only, the theorems are statements on the other vertices, whose masses may be zero or light. In the same way the gap with commuting matter needs one gauge-invariant state of least mass at the corner. The torus has no such vertex.

**The open square with all links.** On the lattice `hypercubicOpen L 2`, the open `L × L` square with exactly the links between nearest neighbours, every vertex has a link if `L ≥ 2`, and the argument of the corner does not apply. Proved in Lean:

- `LGT.YangMills.MatterLattice.isPlacedLattice_hypercubicOpen` (`Examples/OpenSquarePlaced.lean`): the lattice satisfies the conditions of the area laws for placed lattices.
- `LGT.YangMills.exists_lightFermions_areaLaw_openSquare` (`Examples/OpenSquareLightFermions.lean`): the area law for `SU(N)` with every `N ≥ 2`, `SU(3)` included, `L ≥ 2`, any `g ≠ 0` and any bounded masses, zero included, from the gap on the gauge-invariant states and `P(E_e² > ε) ≤ 1/4`. Both are hypotheses; that a gap exists for zero masses is not claimed.
- `LGT.YangMills.MatterSites.isFilledBy_hypercubicOpen` (`Examples/OpenSquareFilled.lean`): every closed set of links is a sum of plaquettes modulo two, which the auxiliary `ℤ₂` field of the general theorem below needs. The area law above is a case of that theorem, with the lattice as its own graph of positions (`isPlaneGraph_hypercubicOpen`).

There is no condition of strong coupling or heavy fermions; the two properties of `Ψ` are hypotheses, and for light fermions we know of no coupling at which they are proved.

*The argument.* The sign `W` of `area_law_matter.md` maps the Hamiltonian on the physical states to one with commuting matter and close terms. `W` is diagonal, of modulus one, and commutes with the gauge transformations. So it preserves the physical states, the gap on them, and the probabilities of the heights, and the dressed terms are gauge invariant. The theorems above hold on every lattice that is placed in the plane with a bounded number of links and vertices at a position (`IsPlacedLattice`), and for all terms that are close, gauge invariant and do not act on the idle factors (`IsGaugeCloseTerms`, `exists_configEntropy_le_closeTerms_of_placed`; for networks on the square `exists_hasGaussPEPS_closeTerms_of_physical_gap`), so they apply to `W Ψ`. For the entropy of `A` one uses the order of the vertices in which `A` comes first; `W` then costs `log 2` for every link of the boundary. The uniqueness of the ground state is not needed.

**One theorem for all placed lattices**: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_placed` (`Examples/FermionLatticePlanar.lean`), with the dressed terms of `Models/YangMills/FermionDressing.lean`. These are local on every finite lattice and for every order of the vertices, since the gauge transformation by `z` on the vertices between the ends of a link cancels the links that are interlaced with it and do not touch it. The open square is a case.

### Groups without a parity element, `SU(3)` included

**The area law, for every compact matrix group. Proved in Lean** (`Examples/PlacedFermionAreaLaw.lean`, `Examples/OpenSquareLightFermions.lean`), on every lattice that is placed in a region of the plane without holes:

- `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity`: from a gap on the gauge-invariant states with one parity `s = ±1` of the number of all fermions (`fermionParity`) and `P(ev(k_e) > ε) ≤ 1/4` for every link.
- `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`: the same from a gap on all gauge-invariant states. Such a ground state has a definite parity (`IsLinkBasis.exists_mem_fermionParity`), so that this gap implies the other.
- `LGT.YangMills.exists_lightFermions_areaLaw_openSquare_of_parity` and `exists_lightFermions_areaLaw_openSquare`: the two cases for `SU(N)`, every `N ≥ 2`, any `g ≠ 0`, any bounded masses, zero included, and hopping amplitudes, on the open square with all links between neighbours, `L ≥ 2`.

**Both properties of `Ψ`, the gap and the bound of the electric energy, are hypotheses here too.**

*Which parity.* Every link has two ends, so the number of the fermions modulo two is conserved on every connected component of the lattice. For the area law only the total number enters: signs at the vertices of the connected graph of positions are the boundary of a set of edges if and only if their product is one (`MatterSites.sector_positionParity`, `Models/YangMills/FermionParity.lean`). The tensor networks below use a field on the links of `squareLinks L`, and there the sector (`paritySector`) fixes the parity on both components, the last corner, which has no link, and all other vertices, by signs `σ_v` (`prod_eq_of_mem_paritySector`). For a group with a parity element, such as `SU(N)` with `N` even, the Gauss law fixes the sector (`physicalSubspace_le_paritySector`, `Models/YangMills/ParitySectorGauss.lean`). For odd `N` there are gauge-invariant states of both parities, and the gap on one sector is the weaker hypothesis. That a gap exists at zero masses is not known here.

*The argument.*

The steps are the same for the field on the edges of the plane (`Reduction/{PositionParity,EdgeSymmetry,EdgeLift}.lean`), which gives the area law and does not need `HasSign`, and for the field on the links, which gives the tensor networks. They are described for the latter. It needs that the sign `(g, s) ↦ s` is a representative function of `G × ℤ₂` for the representation `s D(g)` (`LGT.RepFunctions.HasSign`); for `SU(N)` with odd `N` it is the determinant (`LGT.RepFunctions.hasSign_of_det`).

1. *An auxiliary `ℤ₂` gauge field* (arXiv:1805.05347; `Gauge/Z2Extension.lean`). In the theory of `G × ℤ₂` the element `(1, -1)` acts as `σ_v` times the parity of the fermions. In the basis `ε_e ∈ {0, 1}` of the electric field of the qubits let `(J Ψ)(k, ε) = N^(-1/2) Ψ(k)` if `ε` obeys the `ℤ₂` Gauss law with the fermions of `k`, and zero otherwise, with `N` the number of the closed sets of links modulo two. `J` is an isometry from the gauge-invariant states of the sector **onto** the gauge-invariant states of the enlarged theory without `ℤ₂` flux, and `H' J = J H` (`Models/YangMills/{SignCover,SignIsometry,SignStates}.lean`). That it is onto uses that every closed set of links of the square is a sum of plaquettes (`States/PEPS/SquareClosedLinks.lean`). So the gap is the same.
2. *The flux as a local symmetry.* The sign `W` maps the flux `Z(p)` to `± Z(p)` times parities of links that touch `p`: a product of unitary operators of single links that change only the qubits (`Models/YangMills/FluxSymmetry.lean`). These operators commute with each other, with the gauge transformations and with the dressed terms, although their factors at a common link need not commute; `IsPlanarSymmetry.commute` asks only for the products. They are added to the Gauss law (`Reduction/InvolutionFamily.lean`), and the general theorem below applies. The qubits have no energy. This is harmless: the theorem asks for finitely many states below every energy, not for a gap of a link.
3. *The entropy.* `S(Ψ_A) ≤ S((J Ψ)_A)` for every set `A` of sites, without a boundary term (`Reduction/PositionParityEntropy.lean`, for the field on the edges): if the operators `Z` of the qubits are measured, every outcome leaves `Ψ` up to a product of parities of vertices, which is a product of signs of the two sides, and local measurements do not increase the entropy (`Net/BranchEntropy.lean`). `W` costs `log 2` for every link of the boundary, as before.

**Tensor networks. Proved in Lean** (`Examples/CompactGroupSignFermionPEPS.lean`, `Examples/SpecialUnitaryLightFermionPEPS.lean`):

- `LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap`: let the parity of the fermions at the vertex `v` be `σ_v (-1)^{|x_v(S)|}` for the occupied modes `S`, with signs `σ_v` and labels `x_v(S)`, sets of modes of the network, and let `L ≥ 1`. Under the same two hypotheses on the sector of the signs `σ_v`, `Ψ` is within `3/(L + 1)` of a gauge-invariant fermionic projected entangled pair state with the physical modes of the labels and bond spaces of dimension at most `A (L + 1)^w` (`HasLabelledFermionicPEPS`).
- `LGT.YangMills.exists_lightFermions_hasFermionicPEPS_specialUnitary`: `SU(N)` for every `N ≥ 2`, `SU(3)` included. Here `σ_v = 1`: the number of the fermions is even on every connected component of the lattice.

*The argument.* `W J Ψ` is a ground state of the planar Hamiltonian of steps 1 and 2 (`exists_planar_of_sector_gap`), so it is near a projected entangled pair state that is invariant under the gauge transformations of `G × ℤ₂`, and `W` makes it a fermionic one near `J Ψ`. This network may have `ℤ₂` flux. `J†` commutes with the gauge transformations of `G` for all states, with or without flux (`Models/YangMills/SignCoisometry.lean`), and it is the sum over `ε`. A link is a physical index of the vertex where it begins, so this is a sum over physical indices, vertex by vertex: the state is multilinear in the tensors, and the result is the network with the summed tensors and the same virtual modes (`LGT.FermionicPEPS.projectedState_sumNetwork`). The normalization doubles the distance.

*An odd number of fermions* (`LGT.YangMills.exists_lightFermions_hasLabelledFermionicPEPS_specialUnitary`, `SU(N)`, `N` odd). The state of a network with even tensors has an even number of fermions. Let the vertices of a set `Q` carry one more mode that is always occupied (`addMode`), and let `σ_v = -1` on `Q`. Then the sector consists of the states whose number of fermions on every connected component has the parity of the number of the vertices of `Q` there, and `Ψ` with the additional fermions is near a network with even tensors, with the same bounds for every `Q`. For a state with one baryon of `SU(3)` one vertex is enough, at any place. Read without the additional mode the network has an odd tensor at the vertices of `Q`; this reading is not formalized.

**Not covered**: tensor networks for these groups on other lattices than `squareLinks L`; and any proof of the two hypotheses for light fermions. For a compact matrix group the sign is a character of the image of `s D(g)` whenever `-1` is not in `D(G)`, so that `HasSign` should hold for all these groups; this is not proved in Lean.

## The torus

**Proved in Lean** (`Examples/TorusMatterAreaLaw.lean`): `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`. A compact matrix group with finitely many states of commuting matter at a vertex on the `L × L` torus, `L ≥ 2`, with couplings and matter that are invariant under translations. For every `Δ > 0` there is `C`, a function of the bounds and `Δ`, such that a ground state with a gap `Δ` on the gauge-invariant states has `S(A) ≤ C (a + b)` for every `a × b` rectangle `A`: the matter at its vertices and the links that begin there.

- **(M)** (`Models/YangMills/MatterLatticeMeanEnergy.lean`, `Reduction/GroundStateInvariance.lean`). A gap on the gauge-invariant states makes the ground state unique there, so it is invariant under the translations up to a phase, and all links of one direction have the same mean energy. The state without flux, with a gauge-invariant vector `χ` of the matter at every vertex, bounds the total energy. So the mean electric energy of a link is at most `2 (M₁ + 2 N B d²)/a₀` on `(ℤ_L)^d`, for every gap `Δ > 0`.
- **Without `χ` this trial state does not exist**: for one spin `1/2` of `SU(2)` at every vertex no state without flux is gauge invariant.
- **The folding** (`Gauge/Lattices/{TorusFolding,TorusFoldingPlane}.lean`): `x ↦ min(x, L - r - x)`, `r = 0, 1`, in both directions, centred at the centre of the rectangle. At most twelve links and vertices have the same position, neighbours stay neighbours, and the rectangle is one at the corner of the folded square. The Hamiltonian need not be invariant under the reflections. The area law for lattices placed in the plane is `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed` (`Examples/MatterLatticePlanar.lean`).

- **A larger unit cell** (`Examples/TorusUnitCell.lean`): `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_of_isPeriodic`, for couplings, masses and matter with a period `ℓ` in both directions, `ℓ ∣ L`. The bound of the mean electric energy has the additional factor `ℓ²`, and `C` depends on `ℓ`.

- **Fermions of any mass, given (M)** (`Examples/TorusFermionElectric.lean`): `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric`, for a group with a parity element, any bounded couplings and masses, not necessarily periodic, and every rectangle, from the gap on the gauge-invariant states and `P(ev(k_e) > ε) ≤ 1/4` for every link. The foldings are those of `Examples/TorusPlaced.lean` (`exists_isPlacedLattice_rectangle`). For couplings, masses and fermions with a period `ℓ` that divides `L` the second hypothesis follows from the gap, for every group (`IsLinkBasis.norm_cut_electric_fermions_torus_sq_le`, `Examples/TorusFermionEnergy.lean`), since a translation times the sign of the reordering of the vertices commutes with the Hamiltonian (`Models/YangMills/FermionTranslation.lean`). So **the area law for rectangles follows from the gap alone for a group with a parity element** (`IsLinkBasis.exists_fermionEntropy_le_torus`, `Examples/TorusFermionAreaLaw.lean`). For the other groups the argument of the open square fails as it stands, since a flat `ℤ₂` field on the torus need not be trivial; see the next item.
- **Fermions of any mass for every compact matrix group, `SU(3)` included, from the gap alone** (`Examples/TorusEveryGroup.lean`): `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter`, and for `SU(N)`, every `N ≥ 2`, `LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary`. The auxiliary `ℤ₂` field lives on the edges **of the plane** in which the folded torus is placed, not on the links. There every closed set of edges is a sum of plaquettes, so a flat field is trivial, also when the lattice has closed paths that are not contractible. The states without strings are defined by local conditions (`Reduction/{EdgeSymmetry,PositionParity}.lean`), and the area law for planar Hamiltonians with a local symmetry applies. The general theorem is `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph` (`Examples/PlacedFermionAreaLaw.lean`), for every finite lattice placed in a region of the plane without holes, any order of the vertices and any mass, from the gap and the bound of the electric energy. No condition such as `HasSign` is needed. The gap is asked for on all gauge-invariant states, for all numbers of fermions.
- The translation-invariant theorem is the case `ℓ = 1` of the one with a period, and the open square and the torus are cases of the area law for placed lattices, with one definition of the terms, the bounds and the energy (`Models/YangMills/MatterLattice.lean`).

*Not covered.* A projected entangled pair state on the folded square is not one on the torus, since up to four distant vertices have the same position there. See `peps_on_torus.md`: it cannot be unfolded in general, and what a direct construction needs.

### An independent reading of the theorem for `SU(N)` with fermions on the torus

Of 2026-12-25, by a reader who did not write it. Read were the statements of `LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary` and `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter` and the definitions in them, not the proofs, which Lean checks. **No error was found in the statement.** What it says, and what it does not say:

*The Hamiltonian* is the one of Kogut and Susskind, with the lattice spacing one. The electric energy is `Σ_a E_a²` with `tr(T_a T_b) = δ_ab/2` (`RepFunctions.casimir`, `IsColourBasis`), so `C_F = (N² - 1)/(2N)`. The plaquette term is `-(1/(2g²)) Σ_p (tr U_p + h.c.)`, without the constant `N/g²`. The hopping term is `t_e ψ†_x U_e ψ_y + h.c.`, summed over the colours. The mass term is `m_v |s|` on the state with the occupied colours `s`, which is `m_v ψ†_v ψ_v`. Operators of different vertices anticommute because of the strings (`GaugeSystem.jwAnnihilation_jwCreation`). The representative functions of the defining representation are dense in `L²(SU(N))` (`RepFunctions.denseRange_toLp`), so there is no cutoff in the statement.

*The states.* `physicalSubspace` consists of the functions that are invariant under every gauge transformation, with the idle factors of the sites frozen. There is no background charge.

*The hypotheses on `Ψ`* are those of `IsGappedGroundStateOn`: `Ψ` is physical and normalized, `H Ψ = E₀ Ψ`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the physical `y ⟂ Ψ` with finite support. The last condition follows from a gap in the usual sense, by the variational principle, so the theorem applies to every gapped ground state. Nothing else is assumed of `Ψ`.

*The hypotheses can be met.* `LGT.YangMills.IsLinkBasis.exists_isGappedGroundStateOn_torus_specialUnitary` (`Examples/TorusHeavyQuarks.lean`) proves them, for the same Hamiltonian in the same form, for `m_v ≥ M₀ > 0` and `10240 e N² max(1/(2g²), t₀) ≤ min(M₀, (g²/2) C_F)`, on every torus with `L ≥ 2` and with a gap that does not depend on `L`. There the area law has a simpler proof. For light quarks no gap is proved.

*The entropy.* `LGT.YangMills.algebraEntropy_fermionAlgebra_fock` (same file): `fermionEntropy` is the entropy of `Ψ` on the von Neumann algebra generated by the `ψ_v`, `ψ†_v` of the vertices of the rectangle, with their strings, and the operators of the links that begin there. The algebra contains also operators that are not gauge invariant or are odd in the fermions, and those of the idle factors, which are in a fixed state.

*The constant.* `C` is chosen after `N`, `g`, `Δ`, `t₀`, `m₁`, `ℓ` and the basis of the link functions, and before `L`, the masses, the amplitudes, the order of the vertices, `Ψ` and the rectangle. So it does not depend on `L`.

**What a reader may expect and does not find:**

1. **The gap is over all numbers of fermions**, at the chemical potential contained in the `m_v`. A ground state with a fixed number of baryons that is not the lowest of all is not covered. The ground state must be unique.
2. **The same `Δ` for all `L`.** If two vacua are nearly degenerate, as is expected for massless staggered fermions with a broken chiral symmetry, the splitting goes to zero with `L` and the hypothesis fails. A paper argument for this case, if a local observable distinguishes the vacua, is in `degenerate_vacua.md`.
3. `C` depends on `g` and `Δ`, with no control as `g → 0`: nothing follows for the continuum limit.
4. The amplitudes are numbers, one species of fermions with `N` colours is at a vertex. Dirac matrices are not in the statement for `SU(N)`. Several flavours with different masses and chemical potentials, all with the same amplitudes `t_e`, are in the corollary below.
5. **Boundary conditions.** Masses and amplitudes have the period `ℓ`. A sign on one seam does not. Antiperiodic fermions are covered in another form: the phases `ψ_v ↦ e^{iπ x/L} ψ_v` spread the sign, and `t_e` becomes `t_e e^{± iπ/L}`, which has the period of `t_e` and the same modulus (a remark on paper).
6. **Rectangles** with `a' = L` go around the torus. The bound is `C (L + b')` also then, and for `a' = b' = L` the statement is trivial. The links of the rectangle are those that *begin* in it, not all that touch it.
7. **`L = 2`** is allowed. Then two different links join neighbouring vertices in each direction, so this is not the `2 × 2` square with single links.

**Staggered quarks with flavours and a chemical potential** (`Examples/StaggeredFlavours.lean`): `LGT.YangMills.exists_fermionEntropy_le_torus_staggered`. The theorem for `SU(N)`, `N ≥ 2`, with `N_f ≥ 1` flavours and the masses `(-1)^v M_f - μ_f`, on the `L × L` torus with `L` even and amplitudes of period two. `C` is uniform in `M_f`, `μ_f` and `t_e` within given bounds. The masses `m_{vf}` of any period: `LGT.YangMills.exists_fermionEntropy_le_torus_flavours`. The fermions have the modes colour times flavour, with the representation `D ⊗ 1`; its electric energy and trace are `E²/N_f` and `N_f tr`, which is proved in `Realization/FlavourRepresentation.lean`, so the couplings in the statement are `N_f g²/2` and `1/(2g² N_f)`. **The gap is a hypothesis**, over all fermion numbers and with a unique ground state. So a state with a broken flavour symmetry or with a finite density of baryons without a gap is not covered, and the theorem does not say for which `μ_f` there is a gap.

## The general theorem

**Proved in Lean** (`States/PlanarAreaLaw.lean`): `LGT.LocalCutoff.exists_configEntropy_le_of_groundState`. Hypotheses:

- a planar Hamiltonian `Σ_e u_e + Σ_p T_p` (`IsPlanarHamiltonian`, unchanged), on a finite connected region, with terms that are sums of at most `N` products;
- a local symmetry (`IsPlanarSymmetry`): for every `w` a set of products `⊗_e m_e` of matrices, closed under the adjoint, that preserve the height and the energy of a link, are unitary at bounded height, act on the links of `w` only, commute for different `w` as products, and commute with all `T_p`;
- `Ω` is a normalized invariant eigenvector with the gap `Δ` **on the invariant functions** (`IsGappedGroundStateOn`);
- tails: `‖1_{f(k_e) > M} Ω‖ ≤ e^{-p M}` for `M ≥ m`, with `p = 8 a + 422` (`IsPlanarGroundState`).

Then `S(A) ≤ C |∂A|`, with `C` a function of the bounds, `Δ`, `m`, `J` and `N`. No energy of a function that is not invariant occurs, neither as a hypothesis nor in `C`. For a gap on all functions the tails are a theorem (`exists_isPlanarGroundState`), and the previous theorem is a corollary; there is one proof. 

**The tails from (M)** (`Reduction/CoarseHeight.lean`, `States/PlanarAreaLaw.lean`): `LGT.LocalCutoff.exists_configEntropy_le_of_height_le`. The tails are replaced by the hypothesis that the height of every link is larger than `m₀` with probability at most `1/4`; `C` depends on `m₀`. By Markov's inequality this follows from a mean height of at most `m₀/4`, or from a mean energy bounded by `ε` (`norm_cut_height_sq_le_of_mean_energy`), so it is a weak form of (M). The gap on the invariant functions gives tails with a small rate ("The cutoff"), and the rate `p` is reached with the height `⌊f/(K+1)⌋`, for which the Hamiltonian is planar with the same power `a` (`IsPlanarHamiltonian.coarsen`).

**Compact matrix groups with commuting matter** (`Examples/CompactGroupMatterPhysicalGap.lean`): `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap`. The square lattice of any size; finitely many states of the matter at a vertex; a unitary charge; a diagonal gauge-invariant mass, bounded by `M₁`, which may have any sign and needs no lowest state; couplings `a₀ ≤ a_e ≤ a₁`, `|β_p|, |t_e| ≤ B`, with no condition of strong coupling or heavy matter. Hypotheses on `Ω`: it is an eigenvector in the physical states with a gap `Δ` on them (`physicalSubspace`), and `P(ev(k_e) > ε) ≤ 1/4` for every link, the form of (M) that is used. The gauge transformations are a local symmetry by `MatterSites.isUnitaryProductFamily` (`Models/YangMills/MatterSitesSymmetry.lean`, `Reduction/SiteProductSymmetry.lean`). The group `U(1)` is included, but (M) is not proved for it.

*Data.* A planar Hamiltonian as in `LGT.LocalCutoff.IsPlanarHamiltonian`, `HasSiteProducts` for its terms, and unitary operators `Θ_v(g)`, products over sites near the position `v`, that commute for different `v`, are closed under the adjoint, and commute with the terms and with the heights.

*Hypotheses.* `Ω` is normalized, `H Ω = E₀ Ω`, `Θ_v(g) Ω = Ω`; `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the finitely supported `y ⟂ Ω` with `Θ_v(g) y = y`; and (M) with the constant `ε`. For a nonabelian group also a bound of the dimension of the representations of a site by the exponential of its height.

*Conclusion.* `S(A) ≤ C |∂A|`, with `C` depending on the bounds, `Δ` and `ε` only. With one family `Θ` that is trivial this is the present theorem, since the gap on all states implies (M). The pure theory is an instance without penalties, so that `exists_finset_penalized_gap` is no longer needed for it.

## Order

1. The concentration of the height from the physical gap ("The cutoff"). **Done.**
2. The constraints with `1 - P_v` (step 4), and the tail of the surprisal (step 5). **Done**, before the cutoff and the plane.
3. The filters in `𝒜_D` (step 6). **Done**, with the cost of the symmetry as a hypothesis.
   The cost for a local symmetry: **done** at the abstract level.
4. The assembly for the area law: **done** for planar Hamiltonians with (M) as a hypothesis, in the weak form of heights bounded with probability `3/4`. The instance for a compact matrix group with commuting matter: **done**. The theories without matter and with heavy matter use the case of a gap on all states of the same theorem. Then PEPS: steps 10–12, the assembly for planar Hamiltonians and the same instance: **done**. Fermions with a parity element: **done**, area law and PEPS. Left: groups without a parity element, and (M).

If step 3 turns out too long, there is an intermediate theorem with the initial bound as a hypothesis: `LGT.LocalCutoff.exists_configEntropy_le_of_initial` with the physical gap.
