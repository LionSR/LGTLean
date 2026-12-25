# Sites of different dimensions in the two-dimensional area law

**Status.** A plan of work in QICLean and TNLean. Nothing of it has been done there, and it needs the decision
of the owner of these repositories. It serves the strict area law for compact QED without a cutoff
(`area_law_2d.md`, route (b)), which is not proved.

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
| 3 | QICLean | `SiteOscillation`, `SpectatorSiteExpectation`, `ChannelWord/`, `PoissonWord/`, with the estimate of `LGTLean/Net/PoissonWordOmission.lean` | 1 |
| 4 | QICLean | `Entropy`: `PlaneMarginalTails`, `CompressedTypicalSiteCoordinates`, `GlobalSchmidtBell` | 1 |
| 5 | TNLean | `Scanner/Statuses`, `Collar/ChargeSlots` with the number of constraints near the region | 2, 4 |
| 6 | TNLean | `Scanner/Rounds` | 5 |
| 7 | TNLean | `CollarEntropy/NormComparisons`, `CollarEntropy/ChargePoints` | 6 |
| 8 | TNLean | `CollarEntropy/BoxExponent`, `CollarEntropy/CollarInformation`, with the supremum for one state | 7 |
| 9 | TNLean | `Operators/RestoringOperator`, `AmplificationProof` | 2, 3, 4 |
| 10 | TNLean | `BoundaryTheorem`: one cut, with statements about the state as hypotheses | 8, 9 |

**Size.** By a text search, about 50 files with 19000 lines in TNLean and 47 files with 17000 lines in QICLean
mention one `Fin q`. This is an upper estimate of what changes: many of the files in QICLean prove the general
lemma and mention `Fin q` in a corollary. The counts do not show the cost of dependent types, which a
pilot has to measure.

After step 10 the pins move in the order QICLean, TNLean, LGTLean.
