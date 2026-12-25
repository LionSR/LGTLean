# The bootstrap round for compact QED without a cutoff

**Status.** The bootstrap is proved in Lean for the ground state of compact QED, in the form of the first bound of the scan
(`LGT.LocalCutoff.exists_roughScanBound`) and of `LGT.AreaLawInterface.exists_safeBoxBound`. The statement (R) below, with a
supremum over ground states, is the form of the plan and was not formalized as such. The gap is a hypothesis throughout. The plan is step 5 of route (b) in `area_law_2d.md`.

## Setting

Compact QED on the open `L × L` lattice, on all integer fluxes, at a coupling `g ≠ 0`. `𝒢(g, Δ)` is the
set of pairs `(L, Ω)`, `Ω` a normalized ground state among the states without static charges with a gap of
at least `Δ` among these states. A vertex carries its two outgoing links. `S_Ω(X)` is the least upper
bound of `n_K² S(Ω_K / n_K)`, `n_K = ‖Ω_K‖`, over the restrictions `Ω_K` of `Ω` to finite sets of fluxes,
for the links of the vertices in `X`. For a clearance `D₀` let

`E(r) = sup S_Ω(A ∩ Q)` over `(L, Ω) ∈ 𝒢(g, Δ)`, all sets `A` of vertices and all rectangles `Q` of side
at most `r` that are safe for `A` with the clearance `D₀`.

The supremum is over the ground states of one theory. No Hamiltonian that is cut off occurs in `E`.

## Choice of the constants

Each depends on the ones before it, and all of them on `g` and `Δ` only.

1. The penalty `λ`, `k` (`LGT.CompactQED.exists_isGappedGroundState_penalized`); then the range `R = 2`, the
   norm `J` of the plaquette and penalty terms and their sum at a vertex.
2. The gap `γ = Δ / (2 c)` of the positive constraints, `c = positiveNormalization 1 (Δ/4) J`, and the
   constants `C₃`, `c₃` of their tails (`LGT.ProductTerms.exists_positiveConstraints_onsite` at the gap
   `Δ/2`). They do not depend on the on-site terms. This is for `p = 1`; the amplification needs a second family
   with `p` above `10⁵` (`area_law_amplification.md`).
3. `C₁`, the constant of the radius `r₀ = ⌈C₁ (log n)²⌉` (`LGT.ProductTerms.exists_truncation`).
4. `e₀ < 1` and `C₀` with `E(r) ≤ C₀ r^(1 + e₀)` (`LGT.CompactQED.exists_entropy_restrictVector_le_rpow`).
5. `ℓ = (1 - e₀) / 200000`, `μ`, `κ`, `ν`: the exponents of `BootstrapParameters` at `e₀`. They stay fixed
   in all rounds.

## The Hamiltonian at the scale `n`

For a rectangle `Q` with centre `c` and `n` its scale (24 times its side) cut the flux of the link `e` at
`h_e = ⌈log (n + d(e, c))⌉`. Then, for `n ≥ n₀(g, Δ)` and every `L`:

| Quantity | Bound | Source |
|---|---|---|
| distance of the ground state `Φ_n` to `Ω` | `n^(-s)`, `s` as large as needed; gap `Δ/2` | `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` |
| `log q_x`, `q_x` the number of states of a vertex at distance `d` from `Q` | `2 log (2 h + 1)`, so `O(log log n)` near `Q` | definition |
| number `m_x` of constraints at the vertex | `≤ B (1 + log n)² (d + 1)²` | `LGT.ProductTerms.copies_le`, for on-site terms of norm at most `v h²` |
| truncated constraints near `S₀`, `\|S₀\| ≤ C n²` | gap `γ/2`, error `n^(-1000)`, radius `O((log n)²)` | `LGT.ProductTerms.exists_truncation` with `n²` in place of `n` |

The last line uses `B (1 + log n)² |S₀| ≤ C' (n²)²`.

## The round

**Statement (R).** There are `A` and, for every `C ≥ 0`, a number `N(C)`, both functions of `g` and
`Δ` in addition, such that for every `η` with `boxError < η ≤ e₀`:

if `E(r) ≤ C r^(1 + η)` for all `r ≥ 1`, then `E(r) ≤ A (1 + C) r^(1 + (1 - ℓ/2) η)` for all `r ≥ N(C)`.

The theorem on spins is `sourceBootstrap_entropy_improvement_explicit` in TNLean, with `1 - ℓ` in place of
`1 - ℓ/2`. The proof of (R) is to run it for `Φ_n` at each scale `n`. What has to hold at the scale `n`, with
`q = q_n` and `m = m_n` the largest values near `S₀`:

| Condition | Reason | Form |
|---|---|---|
| density of the selected charge point | `C_δ = 8 (3m + 1)(6 C_e + 13 + 6 log q + 2 C_t)` | `2 C_δ ≤ n^ν` |
| energy of the selected point | `C ∝ m (1 + c log q)^p`, `p` universal | `192 C (log n)^p' ≤ n^(ν/4)` |
| transport at small weight | dimension of the balls | `C (1 + c log q) (log n)⁴ ≤ n^(1 - ℓ - μ)` |
| typical window | cut budget `B' m (1 + log q)² n (log n)¹²` | `exp(-c n^(1/20) / √(m (1 + log q)²)) ≤ n^(-100)` |
| histories | `3 m` charge slots for `m` constraints | the ratio is fixed |
| continuity of the entropy | `C n² log q` against `n^(-500)` | power of `n` |

**The thresholds, proved.** For `log q ≤ B (log n)^k` and `m ≤ B (log n)^k` all of these hold for `n ≥ n₀`:
`LGT.BootstrapScales.exists_bootstrapThreshold_le`, for the threshold as it is defined in TNLean, and for
the typical window with the factor `m`. No condition is exponential in `log q` or `m`.

**The new constant, proved.** The constant of a round contains `12 log q`. It multiplies `n^(1 + κ)`, and
`κ` is smaller than the new exponent. With `ℓ/2` in place of `ℓ` it is absorbed, uniformly in `η`:
`LGT.BootstrapScales.exists_restoredBudget_le`.

## The recursion closes

**Proved in Lean** with (R) as a hypothesis, for a function `E` of the scale:
`LGT.BootstrapScales.exists_le_rpow_of_round`. The argument is as follows. Assume (R). For `r < N(C)` the entropy of a vertex is at most a constant `s(g)`
(`LGT.SiteEntropy.regionEntropy_singleton_le`), so `E(r) ≤ s N(C)²`. Hence `E(r) ≤ C' r^(1 + (1 - ℓ/2) η)` for
all `r ≥ 1`, with `C' = A (1 + C) + s N(C)²`. Start with `η = e₀`, `C = C₀`. After `M` rounds, `M` the least
number with `(1 - ℓ/2)^M e₀ ≤ boxError`, one has `E(r) ≤ C_M r^(1 + boxError)`. `M` depends on `e₀` only,
and `C_M` is obtained from `C₀` in `M` steps. So `C_M` is finite and a function of `g` and `Δ`. The scale `n`
enters the constants nowhere: `log q_n` and `m_n` occur in the conditions for `n ≥ N(C)` and in the budget,
and both are absorbed there. `N(C)` grows at most like a fixed power of `C`, of the order `1/ν`; the
constants are very large.

This gives the exponent `1 + boxError` for rectangles, not the area law. The collar, the amplification and
the two families come after it.

## What is missing for (R)

1. The round of TNLean for sites of different dimensions `q_x` and with several constraints at a vertex. In
   TNLean a term is labelled by its support, with one term for each. The scan itself (`CollarScan`) takes an
   arbitrary set of labels, and the transport estimate (`FiniteFamilyTransportBound`) takes arbitrary
   dimensions, so the change is in the statements between them.
2. The bound of the surprisal for the truncated constraints. The cut budget is **proved** for sites of
   different dimensions and a number of constraints that depends on the site
   (`LGT.ProductTerms.cutLogBudget_le`); only the sites within distance `2 r₀` of the cut region enter.
3. The transfer from `S_Ω` to `Φ_n` and back at every scale. It is **proved** for the entropy of one region and
   one scale (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`).

What comes after the bootstrap is reduced to two bounds of the mutual information of `Ω`
(`LGT.AreaLawInterface.exists_regionEntropy_le`, see `area_law_2d.md`).

**The starting point is proved** (`LGT.LocalCutoff.IsPlanarHamiltonian.exists_constraints_of_isGapped`,
`LGT.LocalCutoff.exists_scan_vector`; compact QED is a planar Hamiltonian): for the heights `logHeight n c` and with the links grouped by vertices,
the constraints of `Φ_n`, their gap, their tails for every `p ≥ 1`, their number at a vertex, and their truncation
near a set of `O(n²)` vertices, with constants that depend on `g` and `Δ` only.
