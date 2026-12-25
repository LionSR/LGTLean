# The amplification for compact QED without a cutoff

**Status.** The statement (Amp) below is **not proved**. In the form of the interface
(`LGT.AreaLawInterface.Amplification`) it is derived in Lean from the gap and from (Amp\*) of `area_law_scan.md`:
`LGT.CompactQED.exists_amplification`. (Amp\*) is proved for sites of one dimension only. That the proof goes through
for sites of different dimensions is an argument on paper,
from a reading of the formalized proof for spins (`AmplificationProof`, `AmplificationProofSteps`, `RadiusBound` in
TNLean, `PoissonWord/LocalConstraintProducts` in QICLean). The gap is a hypothesis. It is the third of the open
statements listed in `area_law_2d.md` under "What is left".

**Update.** The statement on local constraints from which (Amp) was derived is now proved
(`LGT.AreaLawInterface.amplificationStatement`), so (Amp) follows from the gap alone, by
`LGT.CompactQED.exists_amplification`. The gap remains a hypothesis.

## The statement

Setting and notation of `area_law_bootstrap.md`: `𝒢(g, Δ)` is the set of pairs `(L, Ω)` of a lattice and a ground
state with a gap of at least `Δ` among the states without static charges; a vertex carries its two outgoing
links. `Ω^M'` is `heightState Ω M'`, and `I^M'(X : J)` its mutual information. The heights at the scale `n` about the
point `c` are `h^{n,c}_e = ⌈log (n + d(e, c))⌉`. The exponents are those of TNLean, `ε = 10⁻⁵`,
`β = 1 - 2·10⁻⁶`, and `T_L` is the enlargement of `T` by `L` in the maximum distance.

The constants, each a function of the ones before it:

1. `g ≠ 0`, `Δ > 0`, the power `M ≥ 1` of the conclusion (the assembly uses 100);
2. the penalty `λ`, `k`, and then `R`, `J`;
3. the exponent `p` of the constraints, `α = p / (p + 1)`; the gap `γ` of the constraints and the constants of
   their tails, at this `p`; the constant `B` of their numbers;
4. the constants `C₀ ≥ 1`, `A₀ ≥ 0`, `a` of the hypotheses;
5. the power `s ≥ M + 2` of the transfer between `Ω` and `Φ_n`;
6. `N`, which does not depend on `L`, `Ω`, `A`, `T`.

**Statement (Amp), open.** Let `n ≥ N`, `(L, Ω) ∈ 𝒢(g, Δ)`, `A` a set of vertices, `T` a nonempty set of points of
diameter at most `n`, `c ∈ T`, `X = A ∩ T`, `S₀ = A ∩ T_{⌊n^(1-ε)⌋}`. Assume

- `|S₀| ≤ C₀ n²`, and `X`, `S₀ ∖ X`, `S₀` have at most `C₀ n` boundary edges;
- `I^M'(X : S₀ᶜ) ≤ A₀ (1 + log n)^a n^(1-ε)` for one family of heights `M' ≥ h^{n,c}`.

Then there is `r` with `4 r ≤ n^β` such that `I^M''(X' : J) ≤ n^(-M)` for all `X' ⊆ X`, all `J` disjoint from the
`2r`-neighbourhood of `S₀`, and all heights `M'' ≥ h^{n,c}`.

*Proof, on paper.* Transfer the hypothesis to the ground state `Φ_n` of the Hamiltonian cut at `h^{n,c}`
(`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`), run the proof for spins for `Φ_n` with the power
`M + 1`, and transfer back.

## The uniform hypotheses in the proof for spins

| Step | What it uses | With data that grow with the distance |
|---|---|---|
| decay of the excited part | `0 ≤ k_i ≤ 1`, `k_i Φ = 0`, the gap `γ` of `Σ k_i` | unchanged |
| omission of distant constraints | the number of constraints at every site | `ManyBody.domainConstraintWord_omission_of_growth` |
| truncation of the retained ones (`domainConstraintWord_truncation`) | the same | counts only sites within `r` of `S₀`: `domainConstraintWord_truncation_sites` |
| typical projections of `X`, `S₀ ∖ X`, `S₀` | dimensions and terms near three cuts | powers of `log n`; `LGT.ProductTerms.cutLogBudget_le` |
| continuity of the entropy | `log dim X` | `C n² log log n` against a power of `n` |

The dimension of `J` occurs nowhere.

## The radius

Let `t_* = (6/γ)(I + n^{3/5} + K log n)` be the running time, `I` the mutual information of the hypothesis, and
`μ_n = B' (1 + log n)²` a bound for the number of constraints at the sites within `C n` of `c`. The number `μ_n` is
fixed before `r`, so the choice is not circular; that `r ≤ n` is checked afterwards. All conditions on `r` (the
rate and the size of the omission error, the truncation error) follow from

`r = ⌈(C' (1 + log n)² (t_* + K log n))^{1/α}⌉`, hence `r ≤ C (1 + log n)^{(a+2)/α} n^{(1-ε)/α}`.

`4 r ≤ n^β` for large `n` needs `(1 - ε)/α < β`, that is `p ≥ 124999`. For `p = 10⁶`, the value of the proof for
spins, the margin of the exponents is `7·10⁻⁶`. `p = 1` is not enough, so the constraints of the
truncation (Prop. 4.5), where `p = 1` suffices, and those used here are two families for the same `Φ_n`.

*With the interface.* `LGT.AreaLawInterface.Amplification` asks for `r ≤ C n^ρ` with `ρ = (1 - ε)/α` at `p = 10⁶`, without
logarithms. With the constraints at `p = 2·10⁶` the exponent is smaller by `5·10⁻⁷`, and this absorbs the
logarithms. `exists_positiveConstraints_onsite` holds for every `p ≥ 1`.

`N` is finite but enormous: `log n` has to be of the order `10⁶` to `10⁷` or more.

## The assembly

The pieces have different scales and centres, and the assembly needs one vector: take heights above all
`h^{n_i, c_i}`; the conclusion does not depend on them. The entropy of one site is bounded for this
vector, uniformly in the heights (`LGT.CompactQED.exists_vertex_bounds`), and the assembly is in Lean
(`LGT.CompactQED.exists_regionEntropy_le_of_scan`), with the bounds of the scan and the amplification as hypotheses.

## The hypothesis on `I`

It is supplied by the collar bound (Prop. 9.6), see `area_law_collar.md`, with `a = 0`.
