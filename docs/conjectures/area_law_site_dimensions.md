# Sites of different dimensions in the two-dimensional area law

**Status.** A plan of work in QICLean and TNLean, with a pilot in LGTLean (below). Nothing has been done in
the two repositories themselves, which needs the decision of their owner. It serves the strict area law for
compact QED without a cutoff (`area_law_2d.md`, route (b)), which is not proved.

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

**The smallest part.** Not all of the steps are needed. Two statements about a unit vector and a family of
local terms suffice, and they need changes in 49 files, 7850 lines of declarations, and a weaker hypothesis in 14
more: see `area_law_scan.md`, which also has the lists. The numbers below are for the whole proof.

**Size.** By a text search, about 50 files with 19000 lines in TNLean and 47 files with 17000 lines in QICLean
mention one `Fin q`. This is an upper estimate of what changes: many of the files in QICLean prove the general
lemma and mention `Fin q` in a corollary. The counts do not show the cost of dependent types, which a
pilot has to measure.

## The pilot

Two files of step 5 and a part of step 4 are done in LGTLean, to be moved. Nothing in TNLean or QICLean was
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
  constants, are not needed. A caller that uses these constants (`truncated_regionState_moment_tail_bounds_explicit`)
  needs a version of `LGT.ProductTerms.exists_truncation` with a named constant; that proof gives one.
- **The dimensions near the region only**: `LGT.SiteDimensions.surprisalTail_le_of_near` bounds the budget of a
  cut `B` with `log q₀`, `q v ≤ q₀` within distance `2 r₀` of `B`, and with the number of constraints within
  distance `r₀`.

**What the pilot does not show.** The two files do not compute with the number of states. By a text search 32
files of `TNLean/PEPS/AreaLaw` contain `log q`, in 175 lines. There a bound on the dimension of a region has to be
replaced by one with `q₀`, and the hypothesis that the region is near has to be carried along. The next file,
`StatusMarginalMoments.lean`, is of this kind: its bound of the budget is stated for one `q`, a finite-range
Hamiltonian and the supports of the scanner.

After step 10 the pins move in the order QICLean, TNLean, LGTLean.
