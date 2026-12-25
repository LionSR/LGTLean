# Sites of different dimensions in the two-dimensional area law

**Status.** A plan of work in QICLean and TNLean, with a pilot in LGTLean (below). Nothing has been done in
the two repositories themselves, which needs the decision of their owner. It serves the strict area law for
compact QED without a cutoff (`area_law_2d.md`, route (b)), which is not proved.

Step 9 of the table below, the amplification, is not needed: it is proved for sites of different dimensions by
padding, without a change of the two repositories (`area_law_scan.md`, section on (Amp\*)).

## Why

At the scale `n` the flux of a link at distance `d` from the region is cut at `⌈log (n + d)⌉`, so the number of
states of a site grows with its distance. The proof of the area law for spins is formalized for
configurations `Λ → Fin q` with one `q`. With the largest number of states as `q`, `log q` is of order
`log log (n + L)`, and the constants of the area law depend on the lattice size `L`.

## The form of the generalization

Sites `Fin (q v)` with `q : Λ → ℕ`, and constraints given as a finite family `k_i` with anchors.

- The theorems for one `q` are the case `q = fun _ ↦ q`, by definition: `PlaneInteraction Λ q R` is an
  abbreviation of `Interaction (fun _ ↦ Fin q) _`. So the old statements stay, and there is no second copy.
- The replica library already takes the dimensions as a function to `ℕ` (`EnergyTerms`, `logDim`,
  `FiniteFamilyTransportBound`). Arbitrary site types would not fit there.
- In the bounds `log q` becomes `log q₀`, with the hypothesis `q v ≤ q₀` for the sites near the region only.

**Why not keep one `q` and sharpen the bounds.** `regionExpectation` is divided by the number of
configurations outside the region. If the constraints act on `n` of `q` states at every site, each traced site
gives a factor `n / q`, and the localization bound `‖k - E_D k‖ ≤ ε` is lost. The bound is a hypothesis of the
truncation (Prop. 4.5) and of the omission estimate, also of `LGTLean/Net/PoissonWordOmission.lean`. This can be
repaired by a padding of the site spaces, but the transport theorem takes the logarithm of the full
dimension of the sites that are moved, and would have to be proved again.

## What is general already

In QICLean: `Interaction`, `regionState`, `regionEntropy`, `regionMutualInformation`, `supportedOperators`,
`regionExpectation`, `cutLogBudget`, `surprisalTail_cut_le`, the continuity of the mutual information. In TNLean:
the geometry (`BirthRegions/`), the finite-family transport bound, the histories.

## Steps

Every step generalizes one group of files and keeps the old statement as a special case, so that the
library compiles after each. This was tried on small examples only.

| Step | Repository | Files | Needs |
|---|---|---|---|
| 1 | QICLean | `Models`: an interaction with site-dependent dimensions | |
| 2 | QICLean | `Constraint/`: truncation of the constraints, for a family with anchors. The core is `LGT.ProductTerms.exists_truncation` | 1 |
| 3 | QICLean | `SiteOscillation`, `SpectatorSiteExpectation`, `ChannelWord/`, `PoissonWord/`, with the estimate of `LGTLean/Net/PoissonWordOmission.lean`. **Not needed**: `LGTLean/Net/PoissonWordOmissionSites.lean` deduces the two bounds in use from those for one `q` | |
| 4 | QICLean | `Entropy`: `PlaneMarginalTails`, `CompressedTypicalSiteCoordinates`, `GlobalSchmidtBell` | 1 |
| 5 | TNLean | `Scanner/Statuses`, `Collar/ChargeSlots` with the number of constraints near the region | 2, 4 |
| 6 | TNLean | `Scanner/Rounds` | 5 |
| 7 | TNLean | `CollarEntropy/NormComparisons`, `CollarEntropy/ChargePoints` | 6 |
| 8 | TNLean | `CollarEntropy/BoxExponent`, `CollarEntropy/CollarInformation`, with the supremum for one state | 7 |
| 9 | TNLean | `Operators/RestoringOperator`, `AmplificationProof` | 2, 3, 4 |
| 10 | TNLean | `BoundaryTheorem`: one cut, with statements about the state as hypotheses | 8, 9 |

**The smallest part.** Not all of the steps are needed. Two statements about a unit vector and a family of
local terms suffice, and they need changes in 49 files, 7850 lines of declarations, and a weaker hypothesis in up to
16 more: see `area_law_scan.md`, which also has the lists. The numbers below are for the whole proof.

**Size.** By a text search, about 50 files with 19000 lines in TNLean and 47 files with 17000 lines in QICLean
mention one `Fin q`. This is an upper estimate of what changes: many of the files in QICLean prove the general
lemma and mention `Fin q` in a corollary. The counts do not show the cost of dependent types, which a
pilot has to measure.

## The pilot

Four files of step 5 and a part of step 4 are done in LGTLean, to be moved. Nothing in TNLean or QICLean was
changed.

**Lemma 3.1 with the norms of the crossing terms only** (`LGTLean/Net/CrossingTermTails.lean`, step 4).
`LGT.CrossingTerms.surprisalTail_cut_le` and its variants assume `‖h_i‖ ≤ c₀` for the terms that cross the cut,
`c₀ > 0`. The proof uses the theorem of QICLean as it is, for another decomposition of the Hamiltonian: a term
that does not cross the cut is replaced by copies of `h_i / m`.

**`Scanner/Statuses/ActualEnergyTerms.lean` and `ActualMarginalTails.lean`**
(`LGTLean/States/PEPS/SiteDimensions/{EnergyTerms,MarginalTails}.lean`), for sites `Fin (q v)` and a family
`k_i` with anchors, `0 ≤ k_i ≤ 1`, `k_i Ω = 0`, `Σ k_i ≥ g (1 - |Ω⟩⟨Ω|)` on any finite graph.

Lines of code without comments and blank lines, compared line by line:

| | old | new | unchanged |
|---|---|---|---|
| `ActualEnergyTerms`, the operators with auxiliary factors | 85 | 85 | 71 |
| `ActualEnergyTerms`, whole file | 181 | 170 | 82 |
| `ActualMarginalTails` | 269 | 146 | 15 |

- **Dependent types cost almost nothing here.** The proofs about the auxiliary factors are the old ones with
  `V → Fin q` replaced by `∀ v, Fin (q v)`. No cast occurs. `Sum.elim q aux` for the dimensions reduces by
  definition as before. No lemma of QICLean on configurations, regional states or the budget of a cut had to
  be generalized. The truncated constraint is the general one of `LGTLean/Net/ProductTerms/`, which existed. `X := fun v ↦ Fin (q v)` has to be given by name to `regionExpectation`, `IsSupportedOn`,
  `truncConstraint` and `exists_truncation` in some places, as the old files do with `fun _ ↦ Fin q`.
- **The one error met** was not about dimensions: two instances of decidability in the set of sites
  connected to the anchor. The hypothesis is now stated with `ManyBody.componentFinset`.
- **The old definitions are special cases by `rfl`**: `LGT.SiteDimensions.truncatedEnergyTerm_eq` and
  `energyTerms_eq`. The old theorem `surprisalTail_truncated_regionState_le` follows from the new one by an
  application whose only work is the support of the constraints; this was compiled, and is not kept.
- **What changes is the hypotheses, not the proofs.** The second file has few unchanged lines, because the
  Hamiltonian, its norm bound and the constant `Δ / positiveNormalization 1 (Δ / 2) J` are replaced by the
  family `k_i` and `g`. It becomes shorter: the two intermediate forms of the main theorem, with explicit
  constants, are not needed. The version with a named constant, for callers that need one, is
  `LGT.SiteDimensions.moment_tail_bounds_explicit`, from `LGT.ProductTerms.truncation_explicit`
  (`LGTLean/Net/ProductTerms/TruncationConstant.lean`).
- **The dimensions near the region only**: `LGT.SiteDimensions.surprisalTail_le_of_near` bounds the budget of a
  cut `B` with `log q₀`, `q v ≤ q₀` within distance `2 r₀` of `B`, and with the number of constraints within
  distance `r₀`.

### The first file that computes with the number of states

`Scanner/Statuses/StatusMarginalMoments.lean`, with the file `StatusMarginalBudget.lean` that it uses and where
`log q` enters, is generalized in `LGTLean/States/PEPS/SiteDimensions/StatusMoments.lean`. Lines of code: 155 and 303
old, 277 new, 51 unchanged.

- **How "near the region" is carried.** By one structure, `LGT.SiteDimensions.NearBounds S q L q₀ μ`: `q v ≤ q₀`
  within distance `2 r₀` of the compact set `S₀` of the scanner, and at most `μ` constraints at a site within
  distance `r₀`. The regions of all statuses, or their complements, are subsets of `S₀`. So the hypothesis is
  passed on unchanged, and is used in one lemma. The distance is `ManyBody.setEdist`, for which the triangle
  inequality needed is in QICLean.
- **The geometry needs no change.** The bounds of the cuts and the containments are stated in TNLean for any
  finite type of labels.
- **The number of constraints far away** may be up to `n² (d + 1)²` at distance `d`. This costs a factor four in the
  constant of the base radius, because the truncation is made with `n²` in place of `n`
  (`LGT.SiteDimensions.status_moment_bounds`).
- **The obstacle is the order of the quantifiers, not the types.** In TNLean `q` is fixed first, then
  constants, for example the coefficient of the budget, then a threshold `N` for `n`. Here `q₀` and `μ` grow with
  `n`, so a threshold that depends on them says nothing. In the pilot the threshold does not depend on `q₀` or `μ`, and
  the coefficient is an explicit function of both. That TNLean's
  thresholds are met all the same is proved for the numbers (see "Thresholds" below).

### Estimate for the files that mention `log q`

By text search in `TNLean/PEPS/AreaLaw`, comments removed: 32 files with 8517 lines of code.

| Group | Files | Lines | Expected work |
|---|---|---|---|
| Numbers only: no state, no Hamiltonian | 12 | 1603 | the statements hold for any number `q`, so `q := q₀`. One of them, `SubsystemDimension.lean`, has the dimension of a region as a power of `q`, and needs `∏ q v ≤ q₀ ^ card` |
| With states or constraints | 20 | 6914 | restated in full. In the pilot about one line in nine was kept word for word, and the new text has 0.6 of the length |

- **Thresholds.** In 19 of the 32 files a named threshold has `q` among its arguments (text search), in both
  groups. **This is no longer the main work.** The thresholds of the bootstrap, of the collar bound and of the
  amplification are at most `n` for `n ≥ n₀`, with `n₀` independent of `q` and of the number `m` of constraints, if `log q`
  and `m` are at most `B (log n)^k`. It is proved in Lean for the definitions of TNLean as they are:
  `LGT.BootstrapScales.exists_bootstrapThreshold_le`, `LGT.CollarScales.exists_collarThreshold_le`,
  `LGT.CollarScales.exists_amplificationThreshold_le`. The reason is that they are maxima of powers, with fixed
  exponents, of these numbers.
- **The exponent 12 of `log n`** in the budget can stay: its coefficient may be a power of `log n`
  (`LGT.CollarScales.exists_budgetThreshold_le`). In `targetTypicalWindowThreshold`, `targetSharpMomentThreshold` and
  `sourceFinalInformationThreshold` the coefficient is a fixed function of `q` and the range, with the number of
  constraints of a finite-range Hamiltonian. For a number `m` it has to become an argument. This is a change of three
  definitions, not of an estimate.
- **Size.** If the ratio of the pilot holds, the second group becomes 4000 to 5000 lines. If nothing gets
  shorter, 7000. The first group is mostly reusable.
- **What the estimate rests on.** One pilot with 458 old lines, of the kind "states and one bound". It did not
  touch a file of the group with thresholds in `q`, and none of the files on transport. That the exponents
  leave room for the powers of `log n` is proved for the thresholds and for the constant of the collar bound
  (`LGT.CollarScales.exists_collarConstant_mul_rpow_le`), not for every estimate between them.
- Files that do not mention `log q` but have configurations with one `q` are not counted here.

After step 10 the pins move in the order QICLean, TNLean, LGTLean.
