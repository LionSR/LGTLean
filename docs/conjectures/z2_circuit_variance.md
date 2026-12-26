# Barren plateaus of the circuits GI and ZZ for the `ℤ₂` gauge theory

Question: arXiv:2507.19203v4 has the title "Barren-plateau free variational quantum simulation of Z2 lattice gauge theories". Is this compatible with the Lie algebras in
[`z2_pauli_circuits.md`](z2_pauli_circuits.md)?

**Answer.** Not for deep circuits. For circuits deep enough to be a 2-design on the group they generate, the variance of the cost decreases exponentially in the number of qubits, for both circuits. The source's own data for GI at 9 and 12 layers have already
reached this limit. For a fixed number `L` of layers the variance has a lower bound that does not depend on the size, and for `L = O(log n)` it decreases at most as a power of `n` (section on fixed depth; in Lean for one kind of angle on each lattice). So the title is correct for shallow
circuits, up to logarithmic depth, for the angles treated below, and wrong in the limit of many layers at fixed size. How the depth at which this limit is reached depends on the size is not proved.

| Statement | Status |
|---|---|
| The Lie algebras on the chain | Lean, `LGT.Z2Chain.giLie_restrict_bijective`, `mem_zzLie_iff_symplectic` |
| The limits for the variance below, from the Lie algebras | paper, by the theorem of arXiv:2309.09342; not in Lean |
| The Lie algebras on the ladder | exact computation for one and two plaquettes; for all sizes by the classification, see below |
| Fixed depth: for GI on the ladder with any number of plaquettes and `L` layers, `Var ∂C ≥ μ² 8^{-L}` for the angle of a plaquette gate | Lean, `LGT.Z2Ladder.variance_ladder_ge`; the method is known |
| Fixed depth: for GI on the chain, `Var ∂C ≥ μ² 4^{-L}` for the angle of a hopping gate on an interior bond | Lean, `LGT.Z2Chain.variance_chain_ge` |
| Fixed depth: the other angles of GI, and ZZ | paper |
| The number of layers at which the limit is reached | numerical |

## What the source claims

Line numbers refer to `article.tex`.

* Title (line 36). Abstract (line 58): "the scaling of gradients with the number of qubits is favorable for avoiding barren plateaus". Discussion (line 571): "the ansatz circuits themselves avoid barren plateaus"; line 587: "good scaling in the variance of the cost
  function with increasing system size for reasonable numbers of qubits and circuit depths".
* Definition (line 233): gradients "become exponentially suppressed with the system size".
* **Evidence**: one figure (lines 357–364, text lines 381–391). Ladder with 1 to 4 plaquettes, `n = 8, 13, 18, 23`; 3, 6, 9 and 12 layers; 500 samples (140 for `n = 23`); cost `H` with `J = m = μ = 1`; GI starts in the sector without charges. The distribution of the angles is not stated. The text calls the
  quantity the variance of the cost function, and the axis of the figure is labelled as the variance of `∂_{θ_N} C`. There is no proof.
* **Its own restriction** (line 391): "With more layers the VQE becomes un-trainable, although arguably in the context of NISQ, for deep circuits, sources of errors would dominate before the issue of barren plateaus can arise."
* Lines 242–245 say that a barren plateau can be diagnosed by the size of the Lie algebra, and lines 395–397 find exponential growth of this size. The source does not combine the two.

## The limit of deep circuits

Theorem `thm:variance-reductive` of arXiv:2309.09342v3 (`Arxiv_Final.tex`, line 674): if the circuit is a 2-design on the group and the observable is in the Lie algebra (times `i`), the variance of the cost is `Σ_j P_j(ρ) P_j(O) / dim 𝔤_j` over the simple components. By `th:design-layers` (line 879) the limit is
reached exponentially fast in the number of layers. arXiv:2309.07902 has the corresponding formula for the gradient (Theorem `thm:compact`).

All terms of `H` are, up to constants, strings in the Lie algebra. The initial state of GI is in one sector, of dimension `D`, so only one component has `P_j(ρ) ≠ 0`. The formula becomes

`Var C = c / (D + 1)`, where `c = tr(H₀²)/D` and `H₀` is the traceless part of `H` in the sector.

This can also be seen directly: `SU(D)`, and `Sp(D/2)`, act transitively on the unit vectors of `ℂ^D`, so the state is uniformly distributed on the sphere. For the penalty term, which is constant on the sector, nothing changes for GI. For ZZ, `D = 2^n` and every observable is covered.

| Circuit | Lattice | `D` | `c` for `J = m = μ = 1` | `Var C` |
|---|---|---|---|---|
| GI | chain, `N ≥ 3` sites, `n = 2N - 1` | `2^{N-1} = 2^{(n-1)/2}` | `(7N+2)/4` in the sector of the source, `7(N-2)/4` in the one with the opposite signs at the ends | `Θ(n 2^{-n/2})` |
| ZZ | chain | `2^n` | `(7N - 6)/4` | `Θ(n 2^{-n})` |
| GI | ladder, `P` plaquettes, `n = 5P + 3` | `2^{3P+1}` | `6P + 2` | `Θ(P 2^{-3P})` |
| ZZ | ladder | `2^n` | `6P + 2` | `Θ(P 2^{-5P})` |

(Each bond contributes `J²/2 + μ²`, each site `m²/4`, each plaquette `1`. At an end of the chain the Gauss law identifies the mass term with the electric term up to a sign, so the two are added before squaring: `(μ + m/2)²` in the sector
of the source, where the sites of even number start in `|1⟩`, and `(μ - m/2)²` in the sector with the opposite sign there. This changes `c` by `+1` or `-1` for each end. The chain data of `z2_gi_circuit_variance.py` are for the second sector, where the site `0` starts in `|0⟩`; on the ladder no terms are identified and `c` is the same in all sectors.
An earlier version of this page gave only the second value; another session found the error.) Restriction to the Gauss sector improves the exponent, from `n` to `n/2` on the chain, and does not remove the
exponential.

**The ladder.** The Lie algebra of GI is `su(2^{3P+1})` on each of the `2^{2P+2}` sectors, independently, and that of ZZ is `su(2^n)`. Checked exactly for `P = 1, 2` (dimensions `4080`, `1048512` and `65535`, `67108863`; `numerics/z2_ladder_lie_algebra.py`). The plaquette term has even weight, so there is no time reversal symmetry that pairs the
sectors. For general `P` it follows from Theorem `generators` of arXiv:2603.08373v1: the graph of the generators is connected and contains the graph for `P = 1`, which is not the line graph of a multigraph, since the Lie algebra for `P = 1` is not a sum of algebras `so(k)`. This argument is on paper only.

## Comparison with the data

`numerics/z2_gi_circuit_variance.py` and `z2_zz_circuit_variance.py` (floating point, uniform angles, 500 samples for `P ≤ 3` and 150 for `P = 4`; for ZZ 500, 200 and 40).

GI on the ladder, variance of the derivative with respect to a plaquette angle in the last layer. The source values are read off its figure, and agree with this choice of the angle; the source does not say which angle it uses.

| `P` | `n` | 3 layers | source | 9 layers | source | 12 layers | limit |
|---|---|---|---|---|---|---|---|
| 1 | 8 | 0.31 | 0.33 | 0.35 | 0.35 | 0.32 | 0.324 |
| 2 | 13 | 0.105 | 0.09 | 0.051 | 0.04 | 0.042 | 0.047 |
| 3 | 18 | 0.064 | 0.06 | 0.0058 | 0.0065 | 0.0058 | 0.0059 |
| 4 | 23 | 0.051 | 0.065 | 0.0011 | 0.0009 | 0.0007 | 0.0007 |

The limit, for a plaquette angle in the last layer and many layers at fixed size, is `5.5/17` for `P = 1`, `6/129` for `P = 2` and `6/(D + 1)` for the plaquette at the end of longer ladders. It includes the average over the angles of the gates that follow in the same layer.

* At 9 layers the variance drops by a factor between 5 and 9 for each plaquette; the limit `2^{-3P}` has the factor 8. By the definition of the source this is a barren plateau.
* The number of layers at which the variance of the cost is within 25 percent of the limit is `6, 9, 12` for `P = 2, 3, 4`: it grows roughly linearly with the size. On the chain with 11 sites, 12 layers are still a factor 6 above the limit and 48 layers have reached it.
* At 3 layers the variance is nearly constant from `P = 2` on.
* ZZ approaches its limit more slowly: at 12 layers the variance of the cost is `0.036, 0.0037, 0.0025` for `P = 1, 2, 3`, and the limits are `0.031, 0.0017, 0.00008`. The remark of the source that ZZ "may manifest larger gradients" (line 388) is an effect of this slower approach: for deep circuits the variance for ZZ is the smaller one.

## Fixed depth: a lower bound that does not depend on the size

Assumptions: the angles are independent and uniform on `[0, 2π]`, and the cost is `H`. The penalty term is constant on the sector for GI; it is left out for ZZ.

**The theorems for local 2-designs do not apply.** arXiv:2001.00550v3 (`Arxiv_Final.tex`, line 530) and arXiv:2011.10530v2 (`main.tex`, line 443) assume that every block of the circuit is a local 2-design, and arXiv:2203.06174v1 is for random circuits of such type. The gates of GI and ZZ are rotations `exp(-iθP/2)` with
one angle, and those of GI commute with the Gauss operators, so no block is a 2-design on its qubits. arXiv:2309.12681v3 (`no_bps_v2.tex`, line 192) treats rotations, but assumes that the circuit begins with two layers of single-qubit rotations around orthogonal axes, which GI does not have.

**A formula that applies.** For rotations around Pauli strings with uniform angles the second moments are given by a random walk. Go through the circuit backwards with a Pauli string `Q`, starting at a term `h_j Q_j` of `H`. At a gate with generator `P` nothing happens if `Q` commutes with `P`; if they anticommute,
`Q` stays or becomes `PQ`, with probability `½` each (from `cos²θ` and `sin²θ`; the mean of `cos θ sin θ` is zero). Then for the derivative with respect to the angle of the gate `k`

`Var ∂_k C = Σ_j h_j² · Pr[Q anticommutes with P_k at the gate k, and the last Q is ± an element of the stabilizer of the initial state]`.

This is Lemma `lem:two_variances_MPQC` of arXiv:2511.13408v3 (`SM/SM.tex`, line 344), for initial states that are stabilizer states. Terms `j ≠ j'` do not interfere if some generator commutes with one of `Q_j, Q_{j'}` and anticommutes with the other (`lem:orthogonality`, line 643). For ZZ this always holds. For GI it fails only
if `Q_j Q_{j'}` is a product of Gauss operators up to a phase, which happens for the mass term and the electric term at an end of the chain; these two are equal on the sector up to a sign and are to be added first.

**The bound.** All contributions are nonnegative, so every single path gives a lower bound: `h_j²` times `2^{-a}`, with `a` the number of gates on the path that anticommute with the string. Take the electric term `Q_j = X` on a link `l`, and the path on which it never changes. It ends in the stabilizer, as the initial state has
`X = 1` on the links. In each layer it anticommutes only with the gates that contain `Z` on `l`:

| Circuit, lattice | gates per layer that anticommute with `X_l` | angle | bound for `Var ∂_k C` |
|---|---|---|---|
| GI, chain | 2 (the two hopping strings) | hopping on a bond in the interior | `μ² · 4^{-L}` |
| GI, ladder | 3 for a horizontal link, at most 4 for a rung | plaquette | `2 μ² · 8^{-L}` |
| ZZ, chain | 1 | `ZZZ` on a bond | `μ² · 2^{-L}` |
| ZZ, ladder | 2 for a horizontal link, at most 3 for a rung | plaquette | `2 μ² · 4^{-L}` |

The bounds hold for every size, every position of the gate and every layer, and do not depend on the order of the gates in a layer; no light cone is needed. For `L ≤ κ log₂ n` they are at least a constant times `n^{-2κ}`, `n^{-3κ}`, `n^{-κ}` and `n^{-2κ}`.

For the other angles of GI the path has to change: from `X_l` at a hopping gate to the product of the two strings, which anticommutes with `Z` on both sites and with `X_l`, and back at a hopping gate of the layer before; in the last layer it starts at the hopping term of `H`. The number of anticommuting gates in a layer is
bounded, since the strings on the path live on one bond. So **for every angle of GI, `Var ∂_k C ≥ c · b^{-L}` with constants `c, b` that do not depend on the size** (here with the hopping gates before the `Z` and `X` gates in each layer, as in the figure of the source). For ZZ the angles of `X` on the links in the first layer have zero
derivative, since the initial state is an eigenvector. For ZZ with a single layer the angles of `Z` on the sites have zero derivative as well.

**In Lean.** `ManyBody.variance_deriv_cost_ge` (`LGTLean/Net/PauliCircuit.lean`) is the bound from one path for any circuit of Pauli rotations, any state and any combination of Pauli strings. The proof does not use the random walk: the cost is a combination of products of the functions `1, cos, sin` of the angles, these products
are orthogonal, so the variance is a sum of squares, and one square is kept. The gates are proved to be `exp(-iθP/2)` (`ManyBody.pauliRot_eq_exp`), the angles are independent and uniform on `[0, 2π]`, and the cost is `⟨Uψ, H Uψ⟩` with the Hamiltonian of the source after the Jordan–Wigner transformation, which was done by hand.
The order of the gates may differ from layer to layer, the occupation of the sites in the initial state is arbitrary, and so are `J`, `m`, `μ`. On the ladder the Lean bound has the constant `μ²`, from one horizontal link; the constant `2 μ²` in the table uses both.

The restriction to interior bonds on the chain is needed for this path: at an end the coefficient is `μ ± m/2`, which vanishes for `μ = m/2` in one of the sectors.

**The angles.** The uniform distribution on `[0, 2π]` is consistent with the data in the figure of the source, which does not state its distribution. Uniform angles on `[0, π]` are equally consistent with them and are not covered by the proof, since the mean of the sine does not vanish.

**Check.** `numerics/z2_circuit_pauli_walk.py` samples the walk. It reproduces the simulations above (`P = 1, 2, 3`: `0.342, 0.095, 0.035` at 3 layers for a plaquette in the middle). For 3 layers the variance for this plaquette is `0.022 ± 0.004` at `P = 8` and `0.024 ± 0.009` at `P = 20` for GI, and `0.090 ± 0.009` and `0.079 ± 0.016` for ZZ. For `P = 6`
and 3 layers all angles were sampled: the smallest variance for GI is `0.004`, and the only zeros for ZZ are the 19 angles named above.

**Together.** At fixed or logarithmic depth there is no barren plateau, and in the limit of deep circuits there is one. The data at 9 and 12 layers for at most 4 plaquettes are in the second regime, although the depth is a constant: the bounds `8^{-L}` are far below `2^{-3P}` there, and the variance only becomes independent of the
size for larger lattices.

**What is known.** The method (paths of Pauli strings with uniform angles, their orthogonality, and the resulting absence of barren plateaus at logarithmic depth for local terms) is in the papers cited here. Only the application to these two circuits, with the constants, is added.

## Not settled

* A bound for the number of layers that is needed for the limit of deep circuits; the numerical data suggest a linear growth with the size.
* Initialization near a solution, which the source discusses (lines 104 and 367), is not covered by statements about uniform angles.
* Trainability. A lower bound for the variance does not exclude local minima, and at logarithmic depth the expectation values of local terms may be accessible to classical simulation.
