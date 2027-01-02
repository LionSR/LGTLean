# The area law of `SU(N)` at strong coupling in any dimension, by the expansion

**Status, 2026-12-25: proved in Lean**, `LGTLean/Examples/CompactGroupExpansionAreaLaw.lean`, for any compact matrix group with a gap of the electric energy of a link, with `SU(N)` and the hypercubic lattices as corollaries. The text below is the argument on paper that the Lean proof follows. No search of the literature was made for this
statement, so nothing is said about novelty.

**Claim.** Let `H = (g²/2) ∑_e E_e² - (1/(2g²)) ∑_p (tr U_p + tr U_p†)` for `SU(N)`, `N ≥ 2`, on a finite lattice whose plaquettes have four different links, with at most `d ≥ 1` plaquettes at a link.
If

`g⁴ C_F ≥ 640 e d² N²`, `e = exp 1`,

then the ground vector `Ω` satisfies `S_link(A) ≤ S_{1/2}(A) ≤ |∂A| / (8 d)` for every set `A` of links, `∂A` the links of `A` in a common plaquette with a link outside `A`. On a hypercubic lattice of
dimension `D` one has `d = 2(D - 1)`, and the condition is `g⁴ C_F ≥ 2560 e (D - 1)² N²`. There is no cutoff and no assumption on the geometry. The planar theorem
(`area_law_compact_group.md`) has the weaker condition `20 N ≤ g⁴ C_F`, in two dimensions only. The lattice spacing is fixed, and nothing is said about a continuum limit.

## The norm

Fix the set `A`. A function `f` of the configurations is a matrix `f(x_A, x_{A^c})`; let `‖f‖_1` be its trace norm (`LGT.ProductVacuum.cutNorm`). With `P_I f` the part of `f` whose set of excited links is exactly `I`, put

`‖f‖_A = ∑_I ‖P_I f‖_1`.

It is not necessary to use the projective norm over all links of `I`. The iterates of the cluster equation, and their limit `T` (`LGT.ProductVacuum.dressing`), are defined without a norm. So the uniqueness of the ground vector and the
gap can be taken from the estimate for `p = 2`, and **the same `T` is estimated once more, in `‖·‖_A`, for each `A`**, with constants that do not depend on `A`.

**(a) Creation.** `‖a†(T) f‖_A ≤ ‖T‖_A ‖f‖_A`. For one block each, `T = ∑_j s_j u_j ⊗ v_j` and `f = ∑_k s'_k u'_k ⊗ v'_k` (singular values, unit vectors). Then
`a†(T) f = ∑_{jk} s_j s'_k (a†(u_j) u'_k) ⊗ (a†(v_j) v'_k)`, and `‖a†(u) u'‖_2 ≤ ‖u‖_2 ‖u'‖_2` if `u` and `u'` have one excited set each. In the same way `‖a†(T) f‖_1 ≤ ‖T‖_A ‖f‖_1` for every `f`, and `‖a†(T) f‖_2 ≤ ‖T‖_A ‖f‖_2`.

**(b) The energy denominator.** If the energy of an excited link is at least `Δ`, division by `ε(x)` on the block `I` has norm at most `1/(Δ |I|)`. There `ε(x) = α(x_A) + β(x_{A^c})` with `α ≥ α₀ = Δ |I ∩ A|`, `β ≥ β₀ = Δ |I \ A|`, and
`M_{ab}/(α_a + β_b) = ∫_0^∞ e^{-tα_a} M_{ab} e^{-tβ_b} dt` has trace norm at most `‖M‖_1/(α₀ + β₀)`.

**(c) A term.** Let `V` act on a set `s` of links, and `V = ∑_i A_i ⊗ B_i` with `A_i` on `s ∩ A`, `B_i` on `s \ A`, `∑_i ‖A_i u‖² ≤ a² ‖u‖²` and `∑_i ‖B_i v‖² ≤ b² ‖v‖²`. Then `‖V f‖_A ≤ 2^{|s|/2} a b ‖f‖_A`.
It is enough to take `f = u ⊗ v` in one block, with unit vectors. `A_i u` has at most `2^{|s ∩ A|}` blocks, so the sum of the norms of its blocks is at most `2^{|s ∩ A|/2} ‖A_i u‖`; the same holds for `B_i v`. With the Schwarz inequality in `i`
the sum is at most `2^{|s|/2} a b`.

**(d) The plaquette.** `‖tr(U_1 U_2 U_3† U_4†) f‖_A ≤ 4 N² ‖f‖_A`. The trace is the sum over `i = (i_1, …, i_4)` of products of one matrix element for each link. The multiplication operators `C_{ij}` of the matrix elements of a link satisfy
`∑_i ‖C_{ij} u‖² ≤ ‖u‖²` for every `j`, and the same with the sum over `j`. If `m ≤ 3` of the four links are on one side, the sum over the four indices of `‖∏ C u‖²` is at most `N^{4-m} ‖u‖²`: every link removes one index, since three links of the
cycle do not close it. So `a² b² ≤ N^{4-m} N^{4-(4-m)} = N⁴` for `1 ≤ m ≤ 3`. If all links are on one side, `V` itself has operator norm at most `N ≤ N²`. This holds with a cutoff as well, since the compressed `P C_{ij} P` satisfy the same inequalities. The count of the
`N⁴` products gives the bound `4 N⁴`; the Schwarz inequality improves it to `4 N²`.

So a term `V_p = -(1/(2g²))(tr U_p + tr U_p†)` has norm at most `v = 4 N²/g²`.

## The expansion

(a), (b), (c) are the properties that the proof of `LGT.ProductVacuum.IsWeakPerturbationIn.siteNorm_clusterStep_le` uses. The monotonicity of the norm in `|f(x)|`, which `‖·‖_A` does not have, is used in that proof only for the projections onto blocks and for the
energy denominator. So with `t_e(T) = ∑_{I ∋ e} |I| ‖P_I T‖_1` the cluster equation maps the ball `t_e ≤ 1/(2k)` into itself if `2 e v d (k + 1) ≤ Δ`.

*Decay.* With couplings `|c| ≤ ρ < 1` relative to this condition, the part of `T` that is excited at `e` and at a distance of at least `n` terms has norm at most `ρ^n/(2k)`. This is the argument of `IsWeakPerturbationIn.sum_dressing_far_le`, the
Schwarz lemma in the couplings of the shells. The phases of the single coefficients are replaced by a linear functional of norm one (Hahn–Banach in finite dimension).

*Entropy.* Let `T_c` be the part of `T` with excited links on both sides. `e^{a†(T - T_c)} |o⟩` is a product across the cut, and by (a) `e^{± a†(T_c)}` changes `‖·‖_1` and `‖·‖_2` by a factor of at most `e^{‖T_c‖_A}`. So
`S_{1/2}(A) = 2 log(‖Ω‖_1/‖Ω‖_2) ≤ 4 ‖T_c‖_A ≤ (2/k) ∑_{e ∈ A} ρ^{m(e)}`, as in `regionEntropy_dressed_le`. If `2 ρ k d ≤ 1`, this is at most `(4ρ/k) |∂A|`.

*The numbers.* `Δ = g² C_F/2`, `k = 4`, `v = 4N²/g²`, `ρ = 1/(8d)`. The condition `2 e v d (k + 1) ≤ ρ Δ` is `40 e d N²/g² ≤ g² C_F/(16 d)`, that is `g⁴ C_F ≥ 640 e d² N²`, and `4ρ/k = 1/(8d)`.

*Uniqueness and gap.* The estimate for `p = 2` needs a bound of a term by `4 · 2N/(2g²) = 4N/g² ≤ v`, so it holds under the same condition. The gap without a cutoff holds on every finite lattice for `10 d N ≤ g⁴ C_F` (`LGT.YangMills.IsLinkBasis.exists_groundVector_of_vacuumLinks`), which is weaker.

*Without a cutoff.* All constants are independent of the finite sets of states kept on the links. The normalized ground vectors with a cutoff converge to `Ω` up to phases, by the gap, and the sums of the Schmidt coefficients of finite sections pass to the limit.

## Lean

| Step | Declaration |
|---|---|
| The norm `‖·‖_A` and the properties (a), (b) | `LGT.ProductVacuum.IsExcitationNorm`, `LGT.ProductVacuum.isExcitationNorm_cutSeminorm` |
| (c) | `LGT.ProductVacuum.excNorm_cut_mulVec_le` |
| The invariance of the ball, for both norms | `LGT.ProductVacuum.IsWeakCoupling.excSiteNorm_clusterStep_le` |
| The decay and the entropy in `‖·‖_A` | `LGT.ProductVacuum.IsWeakPerturbationIn.excNorm_dressingWith_far_le`, `LGT.ProductVacuum.IsWeakPerturbationIn.cutNorm_le_boundary` |
| (d), between finitely many states of the links | `LGT.YangMills.IsLinkBasis.excNorm_cut_cutoffInteraction_le` |
| The theorem without a cutoff | `LGT.YangMills.IsLinkBasis.exists_groundVector_expansion` |
| `SU(N)` on any finite lattice | `LGT.YangMills.exists_groundVector_expansion_specialUnitary` |
| The open and the periodic hypercubic lattice | `LGT.YangMills.exists_groundVector_hypercubic_specialUnitary` |

The Lean statement gives the bound `exp(|∂A|/(16 d))` of the sum of the Schmidt coefficients for the restriction of `Ω` to any finite set of states of the links, the bound `|∂A|/(8 d)` of the entropy on `A`, and the same bound for the algebra of the gauge-invariant operators on `A`. The gap that it states is `(4/5) Δ`, that is `(2/5) g² C_F`, on all states. The infinite volume is not treated.
