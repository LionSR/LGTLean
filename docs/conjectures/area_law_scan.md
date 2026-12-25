# The two statements that carry the strict area law

**Status.** Both are proved in Lean: (Amp\*) as `LGT.AreaLawInterface.amplificationAt`, (Scan\*) as
`LGT.AreaLawInterface.scanStatement`. They are formulated from the formalized proof for spins in TNLean,
for one unit vector and a finite family of local terms, on sites of different dimensions. The two statements were the
two inputs that the strict area law of compact QED (`area_law_2d.md`) needed besides the gap:

- the bootstrap round (R) of `area_law_bootstrap.md` and the collar bound (Col) of `area_law_collar.md` both follow
  from **(Scan\*)**, by arguments about the entropies of a state;
- the amplification of `area_law_amplification.md` follows from **(Amp\*)** (proved in Lean,
  `LGT.CompactQED.exists_amplification`).

**The first derivation is in Lean for a vector with terms as in (Scan\*)** (`LGTLean/States/ScanBounds.lean`):
`LGT.AreaLawInterface.exists_regionEntropy_target_le` (the use in the
bootstrap) and `LGT.AreaLawInterface.exists_regionMutualInformation_collar_le` (the use in the collar bound). So the
numbers of (Scan\*) suffice for both uses, with data that are powers of `log n`. The application
to the ground state of compact QED cut off near the region, and the way back to `Ω`, are in
`LGTLean/Examples/CompactQEDScan.lean` (`LGT.CompactQED.exists_roughScanBound`, `LGT.CompactQED.exists_sharpScanBound`).

The parts that do not look into the scan are in Lean as well:
`LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` derives the area law of a unit vector, on sites of arbitrary
dimensions, from the initial bound, the amplification and two bounds of the vector, `RoughScanBound` (what (a) and (b)
have to give) and `SharpScanBound` (what (a) and (c) have to give). Both have the same input, `ScanInput`: the geometry
of `T` and the entropies of the target and of the shells. The ground states of gapped spin systems satisfy both
(`exists_roughScanBound`, `exists_sharpScanBound`). For compact QED they are proved as well, given the gap; so are the other hypotheses of
the theorem, the amplification from (Amp\*) (`LGT.CompactQED.exists_regionEntropy_le_of_scan`,
`LGT.CompactQED.exists_regionEntropy_le_of_scanBounds`,
`LGT.CompactQED.exists_fluxEntropy_le_of_scanBounds` for the entropy of `Ω` itself). The end of the proof is
in Lean as well: `LGT.AreaLawInterface.exists_regionEntropy_le`,
`LGT.BootstrapScales.exists_le_rpow_of_round`, and the data for compact QED,
`LGT.CompactQED.exists_constraints` and `LGT.CompactQED.exists_truncated_constraints`.

In TNLean the scan is called once for each of the two: `sourceTarget_selected_actualCharge_rough_comparison_explicit` by
the bootstrap, `sourceTarget_selected_actualCharge_sharp_comparison_explicit` by the collar bound. Both use the same
state, labels and selection, and differ in the exponents and in the weight `W`.

## (Scan\*)

*Data.* `Λ ⊂ ℤ²` finite; sites `Fin (q v)`; a set `A`; a nonempty `T` with `|T| ≤ C_T n²`; the depth is the maximum
distance to `T`. Exponents `F = (ℓ, κ, μ, ν, e)`, and `L`, `m`, `K`, `D` as in TNLean; a radius `r₀`; `S₀ = A ∩ T_L`; at most
`n` points in each layer of `T` up to `L`; `T` farther than `2 L + 10 r₀` from the boundary of `A`.

*Terms.* `t_i` with anchors `a_i`, `0 ≤ t_i ≤ 1`, supported on `designatedSupport S₀ r₀ a_i`. **Near the
target only:** at most `μ₀` anchors, `μ₀ ≥ 1`, at every site of `Λ` with depth in `[1, L]`, also outside `A`; and
`log q v ≤ λ₀` at the sites within graph distance `2 r₀` of `S₀`. `C₁ = 3 μ₀`.

*State.* A unit vector `Ψ` with `Σ t_i Ψ = e Ψ`, `e ≥ 0`, `Σ t_i - e ≥ g' (1 - |Ψ⟩⟨Ψ|)`, `g' > 0`; with
`S(A ∩ (T_j ∖ T)) ≤ B_sh` for `j ≤ L`; and a set of eigenvectors of its state on `A ∩ T`, of size `d` and mass `z > 0`.

*Growth.* `μ₀, λ₀, r₀ ≤ B₀ (log n)^b`.

*Conclusion.* For `n ≥ N(F, P, g', C_T, B₀, b)`, `W ≥ 1`, `a = W / K` with `a (1 + (2 r₀ + 1)² λ₀) ≤ c_t`, `0 < p₀ < p₁ < 1` and
`η > 0` there are `δ ≥ 0` and a tree of partitions with entropies `S_ent`, `G_pre`, `G_post`, `g_max` such that

- (a) `g' δ ≤ e + C W² n^ℓ D² (log n)^{C_l} (Q^{1/8} + n^{-P} + p₁) + η`, where
  `Q = 2 (C₁ + 1) / (W n m (p₁ - p₀)) · [2 log d - log z + W (B_sh / z + 1 + 3 n D λ₀) + 2 n m G W a^{1/4}]`,
  `G = C_ent (1 + (2 r₀ + 1)² λ₀)^{e_ent}`;
- (b) for `W = 4`, `K ≥ 8` and all `τ ∈ (0, 1/2]`:
  `4 S_ent - 6 (τ log d + h(τ)/a) - 6 (δ/τ) S_ent ≤ 2 log d - log z + 4 (B_sh / z + 1 + 3 n D λ₀) + η`;
- (c) for `10 a ≤ min(1, 1 / (32 √((1 + 1/g') B_m)))` and all `τ ∈ (0, 1/2]`:
  `2 S_ent + G_pre - G_post ≤ 2 (2 log d - log z)/W + τ G_pre + 2 τ log d + (3 + 1/a) h(τ) + 37 (512 e/g') B_m a - (log z)/a + (δ/τ) max(0, 2 S_ent + g_max) + η`,
  where in `512 e / g'` the letter `e` is Euler's number and `B_m` bounds the budgets of the cuts.

The bootstrap uses (a) and (b) with `p₀ = n^{-ν}`, `p₁ = 2 p₀`, `P = 100`; the collar bound uses (a) and (c) with `P = 1`.
The constant `C` in (a) is linear in `μ₀`, with powers of `λ₀` and `r₀`. In Lean `C > 0` is part of the statement: `B_m` contains
`C`, and for `C = 0` the condition of (c) would never hold.

*The number of replicas* `k` is a parameter in TNLean and is eliminated here. The order of the choices is: `n`, `Λ`,
the sites, the terms, `Ψ`, `T`, `A` and the eigenvectors; the sequence of labels; `p₀ < p₁`; `η`; and then `k`, before
`n → ∞`. The remainders are functions of `k` that tend to zero uniformly in the stage, in the probability and in
`τ`, and they are added, never divided by `τ`. The selection gives for `k` large a stage and a probability at which
(a) holds with `η` in place of the remainders, and (b), (c) hold at every stage, with the same `δ`. The dimension of
the whole system enters the size of `k` and nothing else. So no statement may tie `k` to `n`.

*In Lean.* `LGT.AreaLawInterface.ScanStatement` (`LGTLean/States/ScanStatement.lean`) is the definition of this statement,
and `LGT.AreaLawInterface.scanStatement` (`LGTLean/States/ScanProof.lean`) its proof. The gap of the sum of the terms is a
hypothesis. Three points differ from the text above.

- The terms are given in two families: `t_i` with an anchor within distance `r₀` of `S₀`, on the ball of radius `r₀`,
  and terms outside `S₀`. The scan runs over the first family. At most `μ₀` anchors at a site are asked for in this
  family only, and nothing for the second.
- All coefficients (`C (log n)^{C_l}`, `G`, `B_m / (n D)`) are the same `C (log n)^k`, with `C`, `k` depending on
  `F, P, g', C_T, B₀, b`.
- The tree is any tree on the terminal partitions.

## (Amp\*)

*Data.* `Λ`, `q v` as above; a unit vector `Ω`; a finite family with anchors, `0 ≤ k_i ≤ 1`, `k_i Ω = 0`,
`Σ k_i ≥ g (1 - |Ω⟩⟨Ω|)`, and `‖k_i - E_{B(a_i, l)} k_i‖ ≤ C₃ exp(-c₃ l^α)`, `0 < α ≤ 1`. Sets `X ⊆ S₀`, `Y = S₀ ∖ X`.
Numbers `r`, `t ≥ 0`, `M`, `n ≥ 2`, `K = 4 (M + 2)`. At most `μ₀` anchors at a site within `r` of `S₀`; at most
`ν₀ exp(θ d(x, s)^α)` at any site `x`, for `s ∈ S₀`, `θ` as in `LGTLean/Net/PoissonWordOmission.lean`;
`log q v ≤ λ₀` on `X` and `|X| λ₀ ≤ C₂ n²`. A width `w` such that the states on `X`, `Y`, `S₀` have weight at most
`n^{-2K}` outside `|-log p - S| ≤ w`.

*Conditions.* With `I = I(X : S₀ᶜ)` and `M₀ = exp((I + 3 w)/2)`, each of

- `M₀² exp(-g t)`,
- `A ν₀ t |S₀| M₀ exp((v₁ μ₀ + 1) t - γ₀ r^α)`,
- `A μ₀ t |S₀| (1 + r)² M₀ exp(-(c₃/2) r^α)`

is at most `n^{-3K}`; `A`, `v₁`, `γ₀` are functions of `C₃`, `c₃`, `α`.

*Conclusion.* `I(X' : J) ≤ 24 (1 + C₂) n^{-M}` for all `X' ⊆ X` and all `J` disjoint from the `2r`-neighbourhood of `S₀`.

*In Lean.* `LGT.AreaLawInterface.AmplificationAt Λ q C₃ c₃ α A v₁ γ₀` (`LGTLean/States/AmplificationStatement.lean`) is this
statement for one region and one function `q`. It asks for `∑_{v ∈ X} log q_v ≤ C₂ n²` in place of `log q v ≤ λ₀` and
`|X| λ₀ ≤ C₂ n²`, which is weaker. **It is proved** (`LGT.AreaLawInterface.amplificationAt`,
`LGT.AreaLawInterface.exists_amplificationAt`), for `g ≤ 1`, `μ ≥ 1`, `ν ≥ 1`, every `α` with `0 < α ≤ 1`, every `q` and every
family of constraints; `A`, `v₁`, `γ₀` depend on `C₃`, `c₃`, `α` only. The proof for one dimension is that of TNLean with
the omission estimate for a growing number of constraints and with the retained constraints counted near `S₀` only.

*For compact QED.* **The amplification bound for the ground state of compact QED with a gap is proved**, with a threshold
that depends on `g`, `Δ` and the input constant only: `LGT.CompactQED.exists_amplification`.

## (Amp\*) without a change in QICLean and TNLean

`LGT.AreaLawInterface.amplificationAt_const` proves (Amp\*) for sites of one dimension `q`, with constants that do not
contain `q`. **For sites of different dimensions it follows by padding the sites to one dimension**
(`LGTLean/States/AmplificationPadding.lean`, `LGT.AreaLawInterface.amplificationAt`), if `g ≤ 1`,
`1 ≤ μ` and `1 ≤ ν`, with `2 A` and `2 v₁` in place of `A` and `v₁` and with the same `γ₀` and `24 (1 + C₂)`:

1. Let `N = ∏ q v`, and `Fin N ≅ Fin (q v) × Fin (N / q v)` at the site `v`. Put `Ω' = Ω ⊗ |0…0⟩`, `k'_i = k_i ⊗ 1`, and
   add at every site the constraint `1 - |0⟩⟨0|` of the second factor (`LGTLean/Net/PaddedSites.lean`).
2. The entropies, the tails of the surprisal and the mutual informations are the same, since the spectra change by
   zeros only. The normalized partial trace of `k ⊗ 1` is that of `k`, tensored with `1`, so the tails are the same. The
   gap is still `g`, because a violation of a new constraint costs the energy `1 ≥ g`. The number of
   constraints at a site grows by one.
3. The dimension was used in the last step only, the continuity of the mutual information. The proof for one
   dimension now ends before this step: the state of `Ω'` on `X ∪ J` is within trace distance `9 n^{-K/2}` of a
   product state (`LGT.AreaLawInterface.isNearProduct_of_amplification`, `LGTLean/Net/NearProductState.lean`). The partial
   trace over the second factors maps product states to product states, so the same holds for `Ω`, and there the
   continuity is used with the dimensions `q v`.

`N` depends on the size of the lattice, and it enters no estimate. No file of QICLean or TNLean is changed.

**The three hypotheses.** For `g > 1` one would need `⌈g⌉` copies of the new constraints, and `μ + ⌈g⌉` is not bounded by a
constant times `μ`. A family with a gap `g > 1` has the gap `1` too, and then the condition on the time has to hold
with `g = 1`. Whether the three hypotheses can be removed is open.

A second route to item 2, for the operators only, is `LGTLean/Net/PoissonWordOmissionSites.lean`: the omission and the
truncation of distant channels for sites of different dimensions
(`ManyBody.domainConstraintWord_omission_of_growth_sites`, `ManyBody.domainConstraintWord_truncation_sites`).

## (Scan\*) without a change in QICLean and TNLean

**Plan.** The transport theorem of TNLean (`FiniteFamilyTransportBound`) is stated for sites of arbitrary
dimensions, and its energy has labels of its own. This allows a formulation in which the far sites do not enter.

- *The scan has the near labels only*: those whose designated support meets `S₀`. Their anchors are within `r₀` of
  `S₀`. So the number of constraints has to be bounded there only, and not at all depths in `[1, L]`, and the 14
  files with the number of constraints, `AncestryCover` and `LabelPaths` are used as they are.
- *The energy has all terms.* A site outside `S₀` has the same status at all times, so that a term whose support avoids `S₀`
  never splits, whatever its support and the dimensions there, and does not enter the error of the energy.
- *An upper bound `q₀`* of the dimensions within distance `2 r₀` of `S₀` suffices for the sites that move and for the
  terms that split. `SubsystemDimension`, `SubsystemDimensionScale` and `TransportDimension` are used with `q₀`.

*Proved in Lean* (`LGTLean/States/PEPS/SiteDimensions/RoundTransport.lean`): the transport for all rounds of the scan in this
form, `actualRounds_transport_sites`, and the two remarks on the far terms. This was the place where the general
statement needed a new hypothesis.

*Proved in Lean as well*: general versions of all 14 files of parts b, c and d of the plan below, and of the one lemma
of QICLean. The selection of a charge with its entropy defect and its energy is `exists_charge_selection_sites`; the
error of the energy at a charge is bounded in `actualCharge_energyError_le_sites` and, at the scales of the source, in
`charge_energy_coefficients_of_threshold_le`. The steps after the scan, from its three comparisons to entropies of
regions, are in `LGTLean/States/ScanEntropies.lean`.

These are new files in `LGTLean/States/PEPS/SiteDimensions/`. They mention no gauge theory and belong in TNLean, in place of
the theorems for one `q`; the module docstrings say so.

| Part | Files of TNLean | General version |
|---|---|---|
| near labels | – | `NearTerms`, `ScanRounds` |
| c, coordinates | `AugmentedEnergyCoordinates`, `AugmentedReplicaPrevectorProperties`, `AugmentedRootCompression` | `AugmentedCoordinates` |
| b, rounds | `ActualRoundEntropy`, `ActualChargeEntropySum`, `ActualSelectedChargeEnergy`, `EnergyBalance` | `ChargeSelection`, `EnergyBalance` |
| b, rounds | `ActualScanMeasures` | `ScanRounds`, `RoughLowerPrevector` (mean energies), `LowDefectMass` |
| b, upper bounds | `ActualEndpointRoughBudget` | `EndpointRoughBudget`, with `q v ≤ q₀` on the truncation set only |
| b, upper bounds | `ActualSharpUpper` | `SharpUpper`; the choice of the labels is `SchmidtBellPrevector`, in place of `GlobalSchmidtBell` of QICLean |
| d, lower bounds | `ActualRoughLowerPrevector`, `ActualSharpLowerPrevector`, `ActualSharpComparison` | `RoughLowerPrevector`, `SharpLowerPrevector`, `SharpComparison` |
| d, energy | `GenericChargeEnergy` | `ChargeEnergyScales`; the threshold does not depend on the dimensions |
| e, assembly | `SourceSelectedSharpComparison`, the sharp comparison | `States/ScanSharp.lean` |
| e, assembly | `SourceRoughSelection`, and the choice of the stage | `States/ScanThresholds.lean`, `States/ScanRough.lean`: (a), (b); `States/ScanProof.lean`: (Scan\*) |

*Part (c) of the conclusion of (Scan\*) is proved* (`exists_sharp_scanOf` in `LGTLean/States/ScanSharp.lean`), for the scan of
the statement and in its form. The constants `C`, `k` and the threshold for `n` depend on the exponents, `B₀` and `b` only. For
all large numbers of replicas the comparison holds at every stage and every `p`, with the excess `δ` of the energy at that point.
The hypothesis on the state is its gap, in the form of `LocalTerms`. The objects that both halves use are in
`LGTLean/States/ScanReplicas.lean`, the scales in `ScanScales.lean`.

*Parts (a) and (b)* hold at one stage and one `p` for all large numbers of replicas (`eventually_exists_rough` in
`LGTLean/States/ScanRough.lean`), with the same `δ` and tree. So one number of replicas serves for (a), (b) and (c), and
**(Scan\*) is proved** (`scanStatement` in `LGTLean/States/ScanProof.lean`). TNLean fixes the radius
`r₀ = ⌈C_r (log n)²⌉` with a constant `C_r`; for `r₀ ≤ B₀ (log n)^b` with any `b` its thresholds are used with
`C_r = r₀ / (log n)²`, which depends on `n` (`LGTLean/States/ScanThresholds.lean`, `exists_scanThresholds`).

`exists_actualScan_schmidtBellPrevector_sharp_upper` of `ActualSharpUpper` has no general version. It joins the choice of
the labels and the sharp upper estimate, which are both there, and TNLean does not use it.

*Conventions for these files.* Namespace `LGT.SiteDimensions`, except for lemmas about `S : CollarScan V I` that are called
as `S.name`. The scan is `S : CollarScan ↥Λ I`, with `I` the near labels; the dimensions are `n : ↥Λ ⊕ Bool → ℕ`, in the
application `augmentedDims q aux`; the energy is `E : EnergyTerms (↥Λ ⊕ Bool) n ι` with its own labels `ι`; the hypotheses `hE`
and `hdim` are those of `actualRounds_transport_sites`. The bounds are explicit in `q₀`, in the number of constraints
and in the budget of the cuts. `augmentOperator`, `energyTerms` and `HasStatusMoments` are in the same directory.

## The reading of the proofs

*(Scan\*).* The proofs of the 26 files and of the 14 with the number of constraints were read in full, for sites of
different dimensions and data that are bounded near the target only. No step fails. Points to respect:

- `TransportDimension` and `ActualRoundTransport` are stated for arbitrary states of the scan. The sets that are moved
  lie near the target for the states that occur, so these have to be a hypothesis; `ActualRoundEntropy` likewise.
  Without it the general statements are false.
- The thresholds have to be used in the form `threshold n ≤ n` with explicit constants, not as "for all large `n`",
  which fixes `μ₀`, `λ₀` first.
- Several changes of coordinates are proved by `rfl` for one `Fin q`. These proofs hold for `Fin (q v)` as well.

*(Amp\*).* `AmplificationProof`, `AmplificationProofSteps`, `RadiusBound` and the truncation in `LocalConstraintProducts` were
read. The other files have not had a reading of this kind.

This reading was made before the reformulation above, which avoids the first point.

## What has to change in TNLean and QICLean

Counted by a walk through the dependency graph of the compiled modules from the two statements down. A file
counts if a statement or a definition in it fixes one `Fin q` for all sites, or uses such a definition.

| | files | declarations | their lines |
|---|---|---|---|
| (Scan\*), TNLean | 25 | 94 | 3949 |
| (Scan\*), QICLean | 1 | 1 | 117 |
| (Amp\*), TNLean | 7 | 55 | 1936 |
| (Amp\*), QICLean | 16 | 78 | 1848 |
| **total** | **49** | **228** | **7850** |

In 14 more files of TNLean (`Collar/ChargeSlots`, ten in `Scanner/Histories`, three in `Scanner/Rounds`) the bound on the
number of constraints at every site has to be restricted to depths in `[1, L]`. In most of them it is only passed
on. The proof of `BadHistoryProbability` changes: the union over the paths of labels has to run over the labels
that can be selected, whose depths are in `[1, L]` for times up to `n m`. For this `Scanner/Histories/AncestryCover`
(TNLean) and `Sites/Lattice/LabelPaths` (QICLean) need a version for a set of labels. So **65 files** at most.
The other modules in the closure, 64 in TNLean and 347 in QICLean, are used as they are.

The numbers count declarations whose statement changes, and are not an estimate of the effort. Proofs with
unchanged statements may need repairs. The present theorems for one `q` stay as special cases.

**(Scan\*), TNLean.** `CollarEntropy/ChargePoints`: `ActualChargeEntropySum`, `ActualSelectedChargeEnergy`,
`EnergyBalance`, `GenericChargeEnergy`, `RoughSelectionBudget`, `SourceRoughSelection`, `SourceSelectedSharpComparison`.
`CollarEntropy/NormComparisons`: `ActualEndpointRoughBudget`, `ActualRoughLowerPrevector`, `ActualSharpComparison`,
`ActualSharpLowerPrevector`, `ActualSharpUpper`, `SourceTargetSharpMoments`. `Scanner/Rounds`: `ActualRoundEntropy`,
`ActualRoundTransport`, `ActualScanMeasures`, `AugmentedEnergyCoordinates`, `AugmentedReplicaPrevectorProperties`,
`AugmentedRootCompression`, `TransportDimension`. `Scanner/Statuses`: `ActualEnergyTerms`, `StatusMarginalBudget`,
`SubsystemDimension`, `SubsystemDimensionScale`, `TargetTypicalWindow`.
**QICLean.** `Replica/LowDefect/GlobalSchmidtBell`.

**(Amp\*), TNLean.** `AmplificationProof`; `Operators/RestoringOperator`: `AmplificationProofSteps`,
`GoodRealizationUnitary`, `LatticeAncillaSites`, `LatticeAncillaTransport`, `LatticeRestoring`, `TypicalProjectors`.
**QICLean.** `Dynamics/ChannelWord`: `ComponentOscillation`, `ExponentialShells`, `GroundVectors`, `LocalOscillation`,
`LocalRootChannel`, `Observables`, `ShellOscillation`, `WeightedRow`; `PoissonWord`: `LatticeOmission`,
`LocalConstraintProducts`, `Omission`, `SpatialGrowth`, `SpatialOmission`, `Thinning`; `Sites`: `SiteOscillation`,
`SpectatorSiteExpectation`.

**The order of the constants.** The pilot of `area_law_site_dimensions.md` found that this is the main work, more
than the dependent types. TNLean fixes `q` first and then a scale `N` that depends on it, while here `λ₀` and `μ₀`
grow with the scale `n`. The thresholds are named definitions with explicit arguments, so the question is
whether they stay below `n` when `log q` and `μ` are bounded by a power of `log n`. For the bootstrap this is
proved, for the definitions of TNLean as they are (`LGT.BootstrapScales.exists_bootstrapThreshold_le`). The
same is proved for the collar bound (`LGT.CollarScales.exists_collarThreshold_le`) and for the amplification
(`LGT.CollarScales.exists_amplificationThreshold_le`), there with an arbitrary prefactor and rate of the omission
estimate, bounded by a power of `log n`, and a fixed decay. So the order of the constants is not an obstacle, once
the theorems are stated with the thresholds as they are and with the coefficient of the budget as an argument.
These are statements about numbers; `LGTLean/States/ScanProof.lean` uses such thresholds for (Scan\*).

The derivations of (R) and (Col) from (Scan\*) also have one `Fin q` in TNLean, in some 12 files. They are arguments about a
state and can be proved in LGTLean.
