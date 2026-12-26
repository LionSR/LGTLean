# Barren plateaus of the circuits GI and ZZ for the `ℤ₂` gauge theory

Question: arXiv:2507.19203v4 has the title "Barren-plateau free variational quantum simulation of Z2 lattice gauge theories". Is this compatible with the Lie algebras in
[`z2_pauli_circuits.md`](z2_pauli_circuits.md)?

**Answer.** Not for deep circuits. For circuits deep enough to be a 2-design on the group they generate, the variance of the cost decreases exponentially in the number of qubits, for both circuits. The source's own data for GI at 9 and 12 layers have already
reached this limit. At a fixed small number of layers (3) no decrease is seen, in the source and here; whether it is absent for all sizes is not proved. So the title is supported, by numerical data only, for shallow circuits.

| Statement | Status |
|---|---|
| The Lie algebras on the chain | Lean, `LGT.Z2Chain.giLie_restrict_bijective`, `mem_zzLie_iff_symplectic` |
| The limits for the variance below, from the Lie algebras | paper, by the theorem of arXiv:2309.09342; not in Lean |
| The Lie algebras on the ladder | exact computation for one and two plaquettes; for all sizes by the classification, see below |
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
| GI | chain, `N ≥ 3` sites, `n = 2N - 1` | `2^{N-1} = 2^{(n-1)/2}` | `7(N-2)/4` | `Θ(n 2^{-n/2})` |
| ZZ | chain | `2^n` | `(7N - 6)/4` | `Θ(n 2^{-n})` |
| GI | ladder, `P` plaquettes, `n = 5P + 3` | `2^{3P+1}` | `6P + 2` | `Θ(P 2^{-3P})` |
| ZZ | ladder | `2^n` | `6P + 2` | `Θ(P 2^{-5P})` |

(Each bond contributes `J²/2 + μ²`, each site `m²/4`, each plaquette `1`. At an end of the chain the Gauss law identifies the mass term with the electric term, which gives `-1` for each end.) Restriction to the Gauss sector improves the exponent, from `n` to `n/2` on the chain, and does not remove the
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

The limit is `5.5/17` for `P = 1`, `6/129` for `P = 2` and `6/(D + 1)` for the plaquette at the end of longer ladders. It includes the average over the angles of the gates that follow in the same layer.

* At 9 layers the variance drops by a factor between 5 and 9 for each plaquette; the limit `2^{-3P}` has the factor 8. By the definition of the source this is a barren plateau.
* The number of layers at which the variance of the cost is within 25 percent of the limit is `6, 9, 12` for `P = 2, 3, 4`: it grows roughly linearly with the size. On the chain with 11 sites, 12 layers are still a factor 6 above the limit and 48 layers have reached it.
* At 3 layers the variance is nearly constant from `P = 2` on.
* ZZ approaches its limit more slowly: at 12 layers the variance of the cost is `0.036, 0.0037, 0.0025` for `P = 1, 2, 3`, and the limits are `0.031, 0.0017, 0.00008`. The remark of the source that ZZ "may manifest larger gradients" (line 388) is an effect of this slower approach: for deep circuits the variance for ZZ is the smaller one.

## Not settled

* Fixed depth, all sizes: a lower bound for the variance that does not decrease with the size. This would be the precise form of the claim in the title.
* A bound for the number of layers that is needed for the limit.
* Initialization near a solution, which the source discusses (lines 104 and 367), is not covered by statements about uniform angles.
