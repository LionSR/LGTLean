# Wilson signs and cubical boundaries, run III

This branch preserves the state after [PR #33](https://github.com/LionSR/LGTLean/pull/33).
The [merged result](../../docs/new-results/dual_weight_bounds.md) is at
`36267082d95181794267dd562fac29c8b3147036`, merged as
`ff831cf0e0d22ec064d6a92f4137f62d516d100e`.
[CI on the submitted head](https://github.com/LionSR/LGTLean/actions/runs/52498970837)
passed. The local target build passed and `checks/public.lean` produced the
40 reports in `checks/merged-axioms.txt`. The independent local build of the
whole library ran out of disk space.

## What changed after submission

The submitted proof checks the sign of the vertex polynomial at all ranks
by an integer coefficient test. The working tree on this branch proves a
counting formula instead. Let the eight octants have the occupancy bits
of a star. Give each octant one of $N^2$ colors. Two adjacent empty
octants must agree. At each four-strand arm the two opposite empty
octants must disagree precisely when the arm is marked. Colors of
occupied octants are unconstrained. Write $Z(b)$ for the number of assignments
for marks $b$. The constant coloring shows $Z(0)>0$.

For $N\ge2$, `Cubical.vertex_coloring` gives
$P(b) Z(0)=N^{\ell(0)} Z(b)$, where the loop exponent and vertex include
the same unused corner slots. Releasing one equality corresponds to changing
the smoothing, with the extra factor of $N$ supplied by that channel.
Subtracting the equality tensor then counts unequal colors. The Lean kernel
checks the exponent comparison on all 256 stars. The independent script checks
all 656 distinct entries. The local target build with the coloring proof
completed successfully (8590 jobs). Replaying the commands below reproduced
the 40 public and nine additional axiom reports exactly. Each lists only
`propext`, `Classical.choice` and `Quot.sound`. This branch has no PR or CI run.

## Separate proof drafts

The files in `trials/` are outside the library entry point.

* `CubicalSmooth.lean` and `CubicalDiagonal.lean` compiled in isolation.
  The first allows independent marks at the two ends of each link.
  The sum of all end contractions below a marking $b$ is precisely
  $N^{r(b)}$, where $r$ counts smoothed loops including unused slots and
  adds one per selected singular end. The second restricts the Haar
  projector at a set of links and recovers the diagonal sum for the weight.
* `PowerCount.lean` compiled in isolation. For nonnegative entries on a
  finite partially ordered set whose cumulative counts are $N^{r(x)}$
  for every $N\ge2$, the entry at $x$ is zero whenever a strict predecessor
  has at least the same exponent. Otherwise the entry divided by $N^{r(x)}$
  tends to one.
* **Incomplete.** `CubicalProjectors.lean` stopped at line 41 in
  `dual_bounds`. See `trials/projector-error.txt`. The proposed bound
  from every smoothing, the optimum large-rank exponent for a fixed surface
  and its leading coefficient are unverified. The volume estimates in the
  merged work do not establish a thermodynamic limit of the sign rate.
  Fully contracted positivity or negativity for general three-dimensional
  occupations is also unresolved.

## Reproduce the checks

From the repository root, with the pinned Lean toolchain and the Mathlib
cache available, run the following on this archive branch. The two public
Python checks and the public Lean check also apply on the merged head.
The commands after the public check compile three draft modules into the
local Lake cache without importing them into the library root.

```sh
set -e
archive=research/dual-weight-run-iii
lake build LGTLean.DualWeights.ResolvedSign LGTLean.DualWeights.CubicalExamples \
  LGTLean.DualWeights.CubicalUpperBound LGTLean.DualWeights.ContractedSign
python3 scripts/check_double_disc.py
python3 scripts/check_cubical_weights.py
python3 "$archive/discovery/potts.py"
python3 "$archive/discovery/makeglues.py" | diff - "$archive/discovery/cert26.txt"
python3 "$archive/discovery/makecaps.py" | diff - "$archive/discovery/caps.txt"
lake env lean --stdin < "$archive/checks/public.lean"
for module in PowerCount CubicalSmooth CubicalDiagonal
do
  lake env lean -R "$archive/trials" -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -o ".lake/build/lib/lean/LGTLean/DualWeights/$module.olean" \
    "$archive/trials/LGTLean/DualWeights/$module.lean"
done
lake env lean --stdin < "$archive/checks/archive.lean"
```

The scripts in `discovery/` include the 26-face filling found by a mixed
integer search and the two reproducible gluing certificates. The first
solution was saved before interruption of the search. There is no minimality
claim. Running the optional search uses NumPy and SciPy. Older exploratory
scripts may also need SymPy and opt_einsum. The copies use paths relative to
this archive. The two overlapping drafts in `earlier/` predate the final
five-cube construction and are retained solely as working records.
