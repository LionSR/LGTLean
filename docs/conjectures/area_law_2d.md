# The entanglement area law of gauge theories in two space dimensions

Record of 2026-12-25.

## The claim

The most precise statement found is in Abrahamsen, Tong, Bao, Su and Wiebe,
arXiv:2203.16012v2, `TEXT_main.tex`, line 6:

> It has long been conjectured that for a wide range of quantum systems
> described by gapped local Hamiltonians, the entanglement entropy with respect
> to any bipartition of the system scales as the boundary area.

and, line 14, "The entanglement area law is a prerequisite for the ground state
to be efficiently approximable by a tensor network state". They prove it in one
space dimension, with infinite-dimensional links. Lines 18–24 name the
difficulty: the known bounds depend on the dimension of the local space.
Jha, Taher, Bakalov and Kemper, arXiv:2612.04479v1, `v1.tex`, line 119, for a
gauge theory in three space dimensions: "the entanglement of a gapped ground
state across a plane is conjectured to obey an area law".

The survey *Yang–Mills for probabilists* of Chatterjee was suggested as a source;
its area law is Wilson's, for loops, and not a statement about entanglement.

**Novelty.** Searches of 2026-12-25 found no proof in two space dimensions for
gauge theories. The search was not exhaustive. Close results: Michalakis,
arXiv:1206.6900v2, Theorem `thm:area-law`, transports an area law along a path
of gapped Hamiltonians; strong-coupling expansions of the entropy to a finite order,
known to us from abstracts only; area laws for harmonic lattices. The method
used here, an expansion about a product state, is standard, and an area law for
weakly perturbed product states is not a surprise to experts. What we did not
find stated is a constant that does not depend on the local dimension.

## Proved in Lean

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`. `∂A` is
the set of links of `A` that share a plaquette with a link outside `A`. The
entropy is that of the tensor product of the link spaces. All bounds are for the
Rényi entropy of order 1/2, hence for the von Neumann entropy.

**(a) Area law, no hypothesis on the gap, constant independent of the volume,
of the dimension of space and of the cutoff.**

| Theory | Condition | Bound | Declaration |
|---|---|---|---|
| any weakly perturbed product state | `2 e v d (k+1) ≤ ρ Δ`, `2 ρ k d ≤ 1` | `(4ρ/k) \|∂A\|` | `LGT.ProductVacuum.IsWeakPerturbation.exists_areaLaw` |
| `SU(2)`, spins `≤ N/2`, any lattice | `4 e \|β\| (5/2)^k d (k+1) ≤ ρ (3/8) g²` | `(4ρ/k) \|∂A\|` | `LGT.SU2Lattice.Untruncated.exists_areaLaw` |
| the same, open hypercubic lattice | `ρ = 1/16` in two dimensions | `ρ \|∂A\|` | `LGT.SU2Lattice.Untruncated.exists_areaLaw_hypercubicOpen` |
| compact QED, fluxes `≤ M` | `4 e d (k+1) ≤ ρ g⁴` | `(4ρ/k) \|∂A\|` | `LGT.StrongCoupling.hasAreaLaw_hamiltonianKS` |
| `ℤ_N`, no truncation | `2 e \|β\| d (k+1) ≤ ρ λ (1 - cos(2π/N))` | `(4ρ/k) \|∂A\|` | `LGT.StrongCoupling.hasAreaLaw_hamiltonianZN`, uniformly in `N`: `hasAreaLaw_hamiltonianZN_coupling` |
| compact QED **without a cutoff** | as with the cutoff | `Σ_i s_i ≤ exp((2ρ/k) \|∂A\|)` for the Schmidt coefficients | `LGT.StrongCoupling.cutNorm_groundVector_hamiltonianKS_le`, and for the entropy `eventually_regionEntropy_hamiltonianKS_le` |

The ground state is that of the Hamiltonian on all of the link space. It is
unique there, so no penalty for the Gauss law is needed; that it is gauge
invariant is proved in `exists_isGappedVacuum` and `exists_isConfiningVacuum_*`.

The couplings are strong: on the square lattice compact QED needs
`g⁴ ≥ 640 e`, `g ≥ 6.5`, with the constant `1/16`. No attempt was made to
improve this.

*Proof* (`Reduction/ProductVacuum/CutNorm.lean`, `EntropyBound.lean`). The
ground vector is `e^{a†(T)} |o⟩`, with creation operators of excitations of the
links over the state without flux. Each creation operator is a product of two
contractions, one on each side of the cut, so it does not increase the sum of
the Schmidt coefficients. Split `T` into the parts in `A`, outside `A`, and
across the cut. Without the last part the vector is a product; so
`Σ_i s_i ≤ e^{2τ}`, with `τ` the sum of `|T(x)|` over the excitations across the
cut, and `S ≤ S_{1/2} = 2 log Σ_i s_i ≤ 4τ`. The coefficients `T(x)` are analytic
in the couplings, and vanish across a shell whose couplings are zero; the
Schwarz lemma gives a factor `ρ` for every shell between a link and the cut.
Summing over the layers gives `τ ≤ const |∂A|`. The number of states of a link
does not enter.

**(b) Approximation within `1/L` by PEPS with bond dimension at most `C L^c`**,
for the open `L × L` square lattice, `L ≥ 2`, no hypothesis on the gap:
`LGT.PlanarLinks.exists_peps_hamiltonianKS` (compact QED with fluxes `≤ M`,
`40 e ≤ g⁴`), `exists_peps_hamiltonianZN` (`20 e |β| ≤ λ (1 - cos(2π/N))`),
`exists_peps_SU2` (spins `≤ N/2`, `40 e |β| (5/2)⁴ ≤ (3/8) g²`).
**`C` and `c` depend on the cutoff** and on the couplings.

Every vertex carries its right and its upper link, `q²` states in all; the
links that leave the square carry an electric energy only. A plaquette then has
range two, and TNLean's `rangePolynomialPEPSApproximation` applies without
grouping sites to nearest-neighbour form.

**The conditional theorem, at any coupling.** For Hermitian terms of bounded
norm and range on the same lattice, a unique ground state and a gap `Δ` on the
full link space imply an area law (`LGT.PlanarLinks.exists_areaLaw_of_gapped`)
and the approximation by PEPS (`LGT.PlanarLinks.exists_peps_of_gapped`). The
constants depend on `q`, the range, the norms and `Δ`. These are corollaries of
the theorems on spin systems in TNLean, `uniformAreaLaw` and
`rangePolynomialPEPSApproximation`. A theory with a gap on the gauge-invariant
states only needs a penalty for the Gauss law first; this is not done.

## Without a cutoff, at any coupling with a gap: a sub-volume law

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What is proved.** Assume a unique ground state with a global gap `Δ`. Then the entropy of a square of
side `r` is at most `C r^(1 + e₀)` with `e₀ < 1`, and `C`, `e₀` depend neither on the number of states of
a site, nor on the size of the on-site terms, nor on the volume. **This is weaker than an area law.** The
trivial bound is `const r²`. `1 - e₀` is exponentially small in `N² J / Δ`.

| Statement | Declaration |
|---|---|
| Range `R` in the plane; terms across a cut have norm `≤ J` and are sums of at most `N²` products of norm `≤ J`; **on-site terms arbitrary**; entropy of a site `≤ s`: `S ≤ C (1 + s) r^(1 + e₀)` | `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow` |
| Any ground state: `S(x) ≤ 2 β k + log Σ_a exp(-β f(a))`, `f` the on-site energy of `x`, `k` the norm of the interaction at `x`; no gap needed | `LGT.SiteEntropy.regionEntropy_singleton_le` |
| The two together: on-site energy `f` with `Σ_a exp(-β f(a)) ≤ Z`: `S ≤ C r^(1 + e₀)`, `C` and `e₀` functions of `R, N, J, Δ, β, Z` | `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow_of_onsite` |
| Abelian gauge theories on the open `L × L` lattice, any finite set of fluxes, uniformly in it and in `L` | `LGT.PlanarLinks.exists_regionEntropy_le_rpow_abelian` |
| Compact QED on `ℓ²` of the integer fluxes, no cutoff, any `g ≠ 0`, given the gap **among the states that obey the Gauss law without charges** | `LGT.CompactQED.exists_entropy_restrictVector_le_rpow` |

The third statement covers rotors, bosons with a growing on-site repulsion and an interaction by bounded
operators, and the links of an abelian gauge theory. It does not cover hopping `a†_x a_y` of bosons, which
is unbounded.

*Proof.* It is the first step of the proof of the area law for spins (OpenAI, *A two-dimensional area law
from a global spectral gap*, Lemmas 3.1, 3.2 and Proposition 3.3, as formalized in QICLean and TNLean),
with three observations.

1. *On-site terms cross no cut.* In the moment bound for the marginal and in the energy of the optimal
   filters, a term on one side of the cut contributes nothing. QICLean's statements ask for a bound of its
   norm; replacing it by `K` copies of its `K`-th part removes this hypothesis.
2. *The dimension enters through the number of products only.* The conjugation of a crossing term by a
   filter is bounded by `a² Σ ‖c‖ ‖d‖` for any decomposition `Σ c ⊗ d`. A plaquette term is a sum of two
   products of shifts, whatever the cutoff.
3. *The entropy of one site is bounded by its on-site energy.* Moving the site to the state of lowest
   on-site energy changes only the interaction terms at the site. So `⟨f⟩ ≤ 2 k`, and the Gibbs inequality
   gives the entropy. This replaces a flux tail.

The cutoff is removed at fixed `L` (`LGT.FluxTail.exists_isGapped_boxMatrix`), so no relation between the
cutoff and `L` is used. The statement bounds `p S(Ω_K / √p)`, `p = ‖Ω_K‖²`, for every restriction
`Ω_K` to finitely many fluxes, and `p → 1`. The same bound for the entropy of `Ω` itself is
`LGT.CompactQED.exists_fluxEntropy_le_rpow`.

*The Gauss law.* The projection onto the states without charge at a vertex is an average of products of
phases, and their number grows with the cutoff. Instead the Hamiltonian is given the term
`λ Σ_v (1 - cos(2π ρ_v / K))`, `ρ_v` the divergence of the flux, a sum of three products at every vertex
(`LGT.CompactQED.isGappedGroundState_penalized`). It does not see the charges that are multiples of `K`.
These cost electric energy: the shift of one flux by one unit commutes with the plaquettes, so
`D (⟨H⟩ - E₀) ≥ (g²/2)(2 |ρ_v| - D)` for a vertex with `D` links
(`LGT.CompactQED.mul_sub_le_form_of_divergence`). That charges do not lower the energy was known in the
library (`LGT.StrongCoupling.minMaxValue_fluxSector_zero_eq_leastEnergy`). So `K` and `λ` depend on `g` and
`Δ` only.

**Not proved.** The gap is a hypothesis. For compact QED in 2+1 dimensions a gap that is uniform in `L` is
expected at every coupling and is proved in the library at strong coupling only: for `40 e ≤ g⁴`, on all integer
fluxes, with the gap `g²/2 - 4 e/g²` for every `L` (`LGT.CompactQED.exists_isGappedGroundStateOn_square`). So the
hypothesis is not empty, and for these couplings the sub-volume law has no hypothesis
(`LGT.CompactQED.exists_fluxEntropy_le_rpow_of_strong`). The area law itself is proved by (a) above for `640 e ≤ g⁴`; for
`40 e ≤ g⁴ < 640 e` only the gap and the sub-volume law are. The entropy is that of the tensor product of the spaces of the links.

## The constant of the area law for spins

TNLean's `uniformAreaLaw_closed` gives `S(A) ≤ C(q, R, J, Δ) |∂A|` with the explicit
`uniformAreaLawConstantClosed`. **It is not polynomial in `q` or `J`.** This was read off the definitions;
no lower bound for the constant is proved in Lean.

* The step responsible is the first one. `ManyBody.initialPaddingScale` contains the term
  `32 B q^(2 v) J / Δ` with `v = 1 + 2R(R + 1)`, and `initialPaddingConst`, the width of the buffer, is its
  exponential. For the plaquettes of the square lattice `R = 2` and `v = 13`.
* The gain of the first step is the inverse square of this width (`initialBoxProb`), so the initial
  exponent is `1 - e₀ ≈ exp(-c q^(2v) J / Δ)`. The number of rounds of the bootstrap and its power
  `1 / (1 - e₀)` are then exponential in `q^(2v) J / Δ`, and `physicalBoxConstantElementary` is a further
  exponential of that.
* `J` bounds all terms, the on-site ones included, so `J ≥ g² M² / 2` for fluxes up to `M`.

**Consequence.** With a cutoff `M_L ~ log L / log log L` from the flux tail, `C(M_L) |∂A|` is larger than the
trivial bound `min(|A|, |Aᶜ|) log q ≤ const L log q |∂A|`. A theorem "area law with the constant `C(M_L)`"
would be true and without content. It was not formalized.

**What can be improved.** The first step holds with constants that do not depend on `q` or on the on-site
terms, by the section above. QICLean has a version with `log² q` in place of `q^(2v)`
(`Entropy.two_mul_condEntropy_le_logarithmic`), for general terms. In the later steps `q` and `J` enter,
as far as the definitions show, through `log q`, through `J (‖f‖₁ + 1)` in `positiveNormalization`, through
the velocity in `latticePositiveConstraintRate`, and through thresholds that are powers of these with
exponents fixed by `e₀`. **Expected, not proved:** repeating the later steps for terms as in the section
above gives a constant polynomial in `log q` and in the norm of the on-site terms, hence an area law with
a power of `log L`. The later steps are stated for all interactions with `‖h‖ ≤ J`, through a supremum over
this class (`TNLean.PEPS.AreaLaw.boxEntropy`). So the improved first step cannot be inserted; they have to
be restated for the smaller class.

## The strict area law, with a constant independent of the cutoff

**Open.** Two routes were compared on paper.

### (a) Interpolation between cutoffs

| Step | Status |
|---|---|
| Lieb–Robinson bound that does not see the on-site terms | proved here for matrices, `LGTLean/Net/OnSitePropagation.lean`; in the literature arXiv:1810.02428v2, whose scope is "lattice models with possibly unbounded single-site Hamiltonians and bounded interactions" (`main.tex`, line 1096) |
| Spectral flow for this class | treated in arXiv:1810.02428v2 for paths of bounded interactions (`main.tex`, line 4921 and the subsection that begins there); here the *on-site* terms change along the path, which was not found there; not formalized |
| Small incremental entangling with a constant times `log` of the dimension | known result, no reference was opened; not formalized |
| Uniform gap for all cutoffs `M ≥ M₀` and along the path | **an additional hypothesis; it does not follow from a gap without a cutoff** |

The last line is decisive. *Example, on paper.* Let a site have the states `(σ, n)`, `σ = ±`, `n = 0, 1, …`,
with on-site energy `n`. Let the bounded terms be a ferromagnetic coupling of the `σ`, constant on aligned
neighbours, an energy `-δ` of `(-, 0)`, and an amplitude `t` between `(+, 0)` and `(+, m)`. The `σ` are
conserved. The lowest energy of a site is `(m - √(m² + 4t²))/2 ≈ -t²/m` for `σ = +` and `-δ` for `σ = -`.
Take `t²/m ≈ 2δ` and `δ = Δ/L²`, so that `m ≈ t² L² / (2Δ)`. Then all sites `+` is the unique ground state
and the gap is of order `min(Δ, coupling)`, uniformly in `L`. With any cutoff `M < m` the energy of `+` is
zero, and the ground state is all sites `-`, orthogonal to the first. Raising the energy of the level `m`
continuously, the two cross and the gap closes. So a uniform gap without a cutoff gives neither a gap along
the path nor a cutoff `M₀` independent of `L` with nearly the same ground state. The terms of the example
depend on `L`, as the uniform statement allows; for one fixed translation-invariant model the question is
open. The entropy in the example is zero: this limits the method, not the conjecture.

### (b) The proof for spins with unbounded on-site terms

This route needs no further hypothesis and was chosen.

| Step of the proof for spins | With unbounded on-site terms |
|---|---|
| 1. Moments of the marginal, buffer, initial bound `r^(1 + e₀)` (Lemmas 3.1, 3.2, Prop. 3.3) | **proved here**, constants without `q` and on-site terms |
| 2. Entropy of a site in place of `log q` | **proved here**, `LGT.SiteEntropy.regionEntropy_singleton_le` |
| 3. Locality of the filtered terms (Prop. 4.3) | **proved here**, `LGT.ProductTerms.norm_heisenberg_sub_regionExpectation_le_onsite`: velocity and prefactor without the on-site terms |
| 4a. Positive constraints `k_i = \|M_i\| / c`, `Σ k_i ≥ (Δ/c)(1 - \|Ω⟩⟨Ω\|)` (Prop. 4.3) | **proved here**, `LGT.ProductTerms.exists_positiveConstraints_onsite`: `c` and the tails without the on-site terms; there are `⌈‖K_x‖/J⌉ + 1` constraints at the site `x` |
| 4b. On-site terms cut at a height of order `log n` near a region of size `n` | **proved here for compact QED**, `LGT.CompactQED.exists_isGapped_boxMatrix_logHeight`: gap `Δ/2`, ground state within `n^{-s}`, for every `L` |
| 5a. Truncation near a set, amplification (Prop. 4.5, 10.2) | **proved here for compact QED**, `LGT.LocalCutoff.exists_scan_vector`, `LGT.LocalCutoff.exists_amplification`: data that are powers of `log n` at the scale `n` |
| 5b. Bootstrap and collar (Prop. 9.5, 9.6) | **proved here for compact QED**, from the two bounds of the scan, `LGT.LocalCutoff.exists_roughScanBound`, `LGT.LocalCutoff.exists_sharpScanBound` |
| 6. Geometry of the two families (Prop. 11.2) | the constants before enter through the stopping scale `S_*`, and not polynomially (`area_law_log.md`). Harmless here, where `S_*` is a function of `g` and `Δ`; not harmless for a cutoff that grows with `L` |

*Step 4.* The constraints of Proposition 4.3 have a gap `Δ/c`, with `c` of the order of the largest norm
of a term. Two changes remove the on-site terms from it.

* *Copies.* An on-site term `K_x` is a sum of `m_x` equal terms of norm at most `J`, with `m_x ≈ ‖K_x‖ / J`,
  and each has its own constraint. Then `c` is that of the interaction. What grows is the number of
  constraints at a site.
* *A height that grows with the distance.* For a region of size `n` around a point, cut the flux of the
  link `e` at `M_e = ⌈log (n + d(e, c))⌉`. The error of a cutoff is a sum over the terms that cross the
  boundary of the box, each weighted with the part of `Ω` outside at its own sites
  (`LGT.FluxTail.exists_isGapped_boxMatrix_of_crossing`); the norm of the whole interaction does not
  enter. For compact QED this weight decays faster than every exponential in `M_e`, hence faster than every
  power of `n + d(e, c)`, and the sum over the plane converges. With one height for all links the
  same estimate needs a height that grows with `L`.

Together: near a region of size `n` a link has `O(log n)` states and `O((log n)²)` constraints, the gap of
the sum of the constraints is a constant, and nothing depends on `L`.

The round of the bootstrap is stated in `area_law_bootstrap.md`, with the proof that the recursion closes
once the round is known. The truncation of the constraints near a set is proved for a number of constraints
that grows with the distance (`LGT.ProductTerms.exists_truncation`), and the thresholds of the round are
proved to be met at every large scale (`LGT.BootstrapScales.exists_bootstrapThreshold_le`).

*What step 5 needed* (the plan, made before the proof; the result is below). The truncation of the constraints near a set (Prop. 4.5) sums the tails
over the anchors. With `O((log (n + d))²)` constraints at distance `d` the sum
`Σ_d (d + 1)² (log (n + d))² e^{-c √d}` still converges, and the radius is still of order `(log n)²`. The
budget of a cut already contains the factor `(log n)^{12}` and gains the number of constraints and the
square of the logarithm of the number of states. So the losses at the scale `n` are powers of `log n`. The
later steps gain powers of `n`. The expectation was: the losses are absorbed at every
scale, and the strict area law follows for compact QED, given the gap, with a constant that depends on `g`
and `Δ` only. The plan was:

1. The statements after Proposition 4.3 for site spaces of different dimensions, for a number of
   constraints at a site that depends on the site, and for one Hamiltonian in place of a supremum over all
   `‖h‖ ≤ J`.
2. The Hamiltonian now depends on the region and on the scale. Each estimate has to be made for the
   Hamiltonian of its scale and carried over to `Ω`. **For the entropy and the mutual information the
   transfer is proved**
   (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`): for a set `B` of links at distance at
   most `n` from `c`, the entropies on `B` of `Φ_n` and of the normalized restriction of `Ω` to
   `|l_e| ≤ M'_e` differ by at most `n^{-s}`, for all heights `M'` above `⌈log (n + d(e, c))⌉`, for
   `n ≥ n₀(g, Δ, s)` and every `L`. Only the tails of the links of `B` enter, because the heights of the
   other links can be raised without changing the dimension of the space of `B`. The mutual informations
   `I(B : J)` differ by at most `n^{-s}` as well, for every set `J` of links disjoint from `B`, of any
   size. The exponent `s` is arbitrary; `n₀` and the penalty depend on it. It remains to use this at every
   scale, for the regions of the proof. The same holds for the entropy of `Ω` itself
   (`LGT.CompactQED.exists_abs_fluxEntropy_logHeight_sub_le`).
3. A check that no constant of the later steps is exponential in the number of states, in the number of
   constraints at a site or in `log n` to a power above one. `area_law_log.md` lists two places where the
   constant of the theorem for spins is of this kind. The first is replaced by step 1 above. The second,
   the stopping scale of the two families, is a fixed scale and must stay one here.

**An obstruction in the amplification, found by an audit of the later steps.** With the lemmas as they are
formalized the recursion does not close. The omission estimate of Lemma 10.1, in QICLean
`domain_integrable_and_integral_channelWordOmissionDefect_le` (`ManyBody/PoissonWord/LatticeOmission.lean`),
assumes at most `μ` constraints at *every* site of the domain, and `μ` enters the exponent
`exp (v t - γ r^α)` through `v`. With `O((log (n + d))²)` constraints at distance `d` the supremum grows with
`L`, and so does the radius `r`. An additive error `n^{-s}` does not help.

*Repair, proved in Lean* (`LGTLean/Net/PoissonWordOmission.lean`).
The difference of the full and of the retained word is an integral over the time of the omitted event, and
only retained events occur before it. So the rate `v` contains the number `μ` of the *retained* constraints at
a site, those within the distance `r` of the support, and is linear in `μ`. The number of all constraints at
distance `d` may grow as `ν e^{δ d^α}`, `δ` a fixed fraction of the decay rate, and enters by the prefactor
`ν` (`ManyBody.domain_channelWordOmissionDefect_le_of_growth`, and
`ManyBody.domainConstraintWord_omission_of_growth` for the products of the roots). `ManyBody.sq_log_add_le`
gives `ν = O((log n)²)` for a number `O((log (n + d))²)`, and `ManyBody.exp_channelOmissionRate_le` the radius,
`r^α ≥ (2/γ) (μ v₁ + 1) t_*`. `L` does not enter. The bound is used in `LGT.AreaLawInterface.amplificationAt`,
the amplification with these data.

The exponent `α = p / (p + 1)` of the tails has to be close to one here, `p = 10⁶` in the proof for spins,
while `p = 1` is enough for the truncation (Prop. 4.5). `exists_positiveConstraints_onsite` holds for every
`p ≥ 1`. In the other steps the audit found only powers of `log n`.

**What has to be restated in TNLean and QICLean.** A second reading, of the 93 theorems of the later steps with a
hypothesis on the norms of all terms or on the number of constraints at every site, found no further
obstruction. It followed the uses of these hypotheses by a text search and read the base lemmas, not every
proof in between. The norms are used only through the constraints: a finite family `k_i` with anchors,
`0 ≤ k_i ≤ 1`, `k_i Ω = 0`, `Σ k_i ≥ g (1 - |Ω⟩⟨Ω|)`, and the truncation estimate of Prop. 4.5.

1. Prop. 4.5 (`latticeFiniteSetTruncation_of_locality`, `card_label_shell_le`) for a number of constraints that
   grows with the distance. **Done**, for sites of different dimensions: `LGT.ProductTerms.exists_truncation`.
2. Lemma 3.1 for the Hamiltonian (`surprisalTail_regionState_le`), with the norms of the terms that cross the
   cut only. **Proved for one cut** (`LGT.CrossingTerms.surprisalTail_regionState_le`).
3. The terms of the scanner (`Scanner/Statuses/ActualEnergyTerms.lean`) from a family of constraints in place of a
   Hamiltonian, and their consumers. **Done for the terms and their marginal tails**, with sites of different
   dimensions (`LGTLean/States/PEPS/SiteDimensions/`, see `area_law_site_dimensions.md`).
4. The number of constraints at the sites near the region only, in `card_chargeCandidates_le` and the histories.
   The proof counts no others.
5. The omission estimate above and its use in the amplification. **Done**, for sites of different dimensions
   (`LGT.AreaLawInterface.amplificationAt`).
6. **Spaces of different dimensions at the sites.** The configurations are functions to `Fin q` with one `q` in
   47 files, about 18000 lines. One `q` for all links would bring in `log log (n + L)`. This is the
   largest item, and is work on the statements rather than mathematics. It touches QICLean as well. The plan, with
   the order of the steps, is in `area_law_site_dimensions.md`.

The geometry (`BirthRegions/`, 76 files) contains no `Fin q`.

**The last step, without a Hamiltonian, is proved** (`LGT.AreaLawInterface.exists_regionEntropy_le`). Let `Ω` be a
unit vector on the sites of a connected region of the plane, with arbitrary finite-dimensional spaces at the
sites and site entropies at most `s`. If `Ω` satisfies for a set `A` the collar bound (Prop. 9.6) with constants
`C₁`, `N₁` and the amplification bound (Prop. 10.2) with constants `C₂`, `N₂`, then `S(A) ≤ C |∂A|`, with `C` a
function of these constants and of `s`. So two estimates of the mutual information of `Ω` are what remains to
be proved, at every scale `n ≥ N` and with constants that depend on `g` and `Δ` only:

* `LGT.AreaLawInterface.CollarBound`: `I(A ∩ T : complement of the collar) ≤ C₁ n^{1-ε}` for the templates `T` at the
  scale `n`;
* `LGT.AreaLawInterface.Amplification`: such a bound implies `I ≤ C₂ n^{-100}` outside a neighborhood of the collar.

**The strict area law, given the gap, is proved in Lean for compact QED at every coupling**
(`LGT.CompactQED.exists_fluxEntropy_le`, `LGTLean/Examples/CompactQEDAreaLaw.lean`; see `area_law_result.md`): for
every `g ≠ 0` and `Δ > 0` there is `C` with `S(A) ≤ C |∂A|` for every `L`, every ground state with a gap `Δ` among the
states without static charges, and every set `A` of vertices with their outgoing links. **The gap is a hypothesis.** For
`g⁴ ≥ 40 e` it is proved, and so is the area law without a hypothesis
(`LGT.CompactQED.exists_fluxEntropy_le_of_strong`).

Its inputs besides the gap, all proved:

1. the bootstrap round, statement (R) of `area_law_bootstrap.md`. With it the bound `E(r) ≤ C r^{1 + boxError}` follows
   (`LGT.BootstrapScales.exists_le_rpow_of_round`). For a unit vector the round follows from
   `LGT.AreaLawInterface.RoughScanBound`, the first use of the scan (`LGT.AreaLawInterface.exists_safeBoxBound`);
2. the collar bound. For a unit vector it is derived in Lean from the bound in 1 and from
   `LGT.AreaLawInterface.SharpScanBound`, the second use of the scan
   (`LGT.AreaLawInterface.collarBound_of_sharpScanBound`).
   The statement, and the check on paper that it needs one lemma of the scan only, are in `area_law_collar.md`;
3. ~~the amplification~~ **proved** (`LGT.LocalCutoff.exists_amplification`), with the omission lemma of
   `LGTLean/Net/PoissonWordOmission.lean` and a padding of the sites to one dimension; see `area_law_amplification.md`.

The scan is proved for a unit vector with a gapped family of local terms on sites of different dimensions
(`LGT.AreaLawInterface.scanStatement`, see `area_law_scan.md`). It is applied to the ground state of the truncated
constraints (`LGT.LocalCutoff.exists_scan_vector`), and the two bounds are transferred to the restrictions of `Ω` to all large
heights. `LGT.LocalCutoff.exists_configEntropy_le_of_initial` then gives the bound for `Ω` itself.

They are needed only for targets at distance more than `2 n^β` from `∂A`. So `2 n^β` is less than the extension
of the lattice (`exists_lt_supDist_of_isClear`), and `Ω` may be the restriction of the ground state to fluxes below a
height chosen for the size of the lattice, as long as `C₁`, `C₂` do not depend on this height.

The example in (a) is not in conflict with this. There one interaction term raises the on-site energy by the
amount `m`, which grows with `L`, and the weight at large on-site energy decays like `1/m²` only. In compact
QED a plaquette changes a flux by one.

**Conjecture.** For a Hamiltonian in the plane with product terms (`LGT.ProductTerms.HasProductTerms`), an
on-site energy with `Σ_a exp(-β f(a)) ≤ Z` and a unique ground state with gap `Δ`, `S(A) ≤ C |∂A|` with `C`
a function of `R, N, J, Δ, β, Z`. The case in which every interaction term changes the on-site levels by a
bounded amount, as in a gauge theory, is the one that the two results on step 4 support. Without this
condition the ground state has only `⟨f⟩ ≤ 2 k` at a site, hence a weight at most `2k/h` above the height
`h`, and the cutoff of order `log n` is not available.

## Literature for infinite-dimensional sites

Searches of 2026-12-25, not exhaustive; the entries below were read as abstracts, except where a line is given. They found no area law, and no sub-volume law, for interacting
systems in two space dimensions with infinite-dimensional sites, given only a gap. Under other hypotheses there are such
results, see the first entry. The comparison in detail is in `area_law_result.md`.

* Brandão and Cramer, arXiv:1409.5946, Proposition `thmAreaLaw`: any dimension, unbounded Hamiltonians with interactions of
  neighbours, translation invariance, a hypothesis on the specific heat at low temperature in place of the gap. An
  exponential decay gives `l^(d-1) log l`, a power law gives a sub-volume law.
* Kim and Kuwahara, arXiv:2411.02157: bosons with long-range interactions in one dimension, from a gap. The number of bosons at
  a site is cut at a bound that grows polylogarithmically with the distance from the cut, with the gap and the ground
  state preserved up to an error. The bounds of the boson numbers hold in every dimension. So a logarithmic cutoff that grows with the
  distance is a known idea.

* Abrahamsen, Tong, Bao, Su and Wiebe, arXiv:2203.16012: one space dimension, gauge theories and bosons.
* Cramer, Eisert, Plenio and Dreissig, arXiv:quant-ph/0505092, and Cramer and Eisert,
  arXiv:quant-ph/0509167: harmonic lattices, in any dimension and on general graphs.
* Lemm and Siebert, arXiv:2207.07760: a thermal area law for lattice bosons in any dimension, for the mutual
  information of Gibbs states.
* Anshu, Arad and Gosset, arXiv:2103.02492: frustration-free spins in two dimensions with a local gap.
* Kuwahara, arXiv:2610.15199: for every Rényi order below one, gapped spin systems in two and more
  dimensions that violate the area law. The
  sub-volume law is for the von Neumann entropy. The strong-coupling bounds above are for the
  order `1/2`; they concern perturbations of a product state.

## On paper only

*The PEPS can be taken gauge invariant*, with error `2/L` and bond dimension at
most `q² C L^c`. Let `Φ` be the normalized PEPS, `‖Φ - e^{iθ} Ω‖ ≤ 1/L`, and
`P = ∏_v P_v` the product of the commuting projections onto the Gauss law. As
`P Ω = Ω`, `‖P Φ - e^{iθ} Ω‖ ≤ 1/L`, and normalizing at most doubles the error.
`P_v` acts on the two links of `v` and on one link of each of the vertices to the
left and below. So it is a tensor network operator with bonds from `v` to these
two vertices, of dimension at most `q²`, the dimension of the operators on one
link. Every edge of the lattice is used by one `P_v` only.

In Lean, with `q⁴` in place of `q²` and for any finite set of states of a link:
`LGT.LocalCutoff.HasNearbyPEPS.exists_invariant`, see `peps_without_cutoff.md`.
It has not been applied to the theorems (b) here.

## Open

* The gap of compact QED for `g⁴ < 40 e`, uniformly in the size of the lattice. It is the only hypothesis
  of the area law above.
* The area law from a gap for other gauge theories with infinite-dimensional links, and with matter.
* Constants independent of the cutoff in (b). A cutoff growing with `L` in the
  constants of TNLean gives nothing, by the section on the constant.
* `SU(2)` without a cutoff. The bound does not depend on the cutoff; the passage
  to the limit is done for compact QED only.
* `SU(N)` and `U(N)`. Their gap (`Models/YangMills/`) uses operator norms and the
  Euclidean norm of the coefficients of `T`, which does not bound the sum of
  `|T(x)|` uniformly in the cutoff. Expected: a bound of the column sums of the
  plaquette operator in a suitable basis, or a norm adapted to the cut, repairs
  this. Nonabelian finite groups: likewise not done.
* The torus for (b).
* Entropies of a gauge theory defined by the algebra of gauge-invariant operators
  of a region.
