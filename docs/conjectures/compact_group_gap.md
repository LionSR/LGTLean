# The strong-coupling gap for a compact gauge group in 2+1 dimensions: the constant

**Status, 2026-12-25: Theorem 1 is proved in Lean** for `10 d N B ≤ Δ`, on every lattice without loops, double links and triangles whose
plaquettes have four different links, with at most `d` plaquettes at a link, and for every representation of dimension `N ≥ 2` with scalar commutant:
`LGT.YangMills.IsLinkBasis.exists_groundVector_of_vacuumLinks`. On the square lattice `d = 2`, and for `SU(N)` this is `g⁴ C_F ≥ 20 N`:
`LGT.YangMills.exists_isGappedGroundState_specialUnitary`, and with the area law `LGT.YangMills.exists_configEntropy_le_specialUnitary`.
The rest of this file is on paper, by us and unrefereed, except where a declaration is named. The table of the declarations is at the end.

The Hamiltonian is `H = (g²/2) ∑_e E_e² - (1/(2g²)) ∑_p (tr U_p + tr U_p†)` for `SU(N)`, `N ≥ 2`, on the `L × L` square lattice with open
boundary. `C_F = (N² - 1)/(2N)`, and `κ = |β|/(a c) = 1/(g⁴ C_F)` is the ratio of the coupling `|β| = 1/(2g²)` of a plaquette to the least
energy `Δ = (g²/2) C_F` of an excited link. All statements are uniform in `L`.

| | Condition | For `SU(2)` |
|---|---|---|
| Before, for every compact matrix group with a link gap: `LGT.YangMills.IsLinkBasis.exists_groundVector_square` | `g⁴ C_F > 160 e N = 434.9 N` | `g⁴ > 1160` |
| **(a)** The same proof with careful counting | `g⁴ C_F ≥ 155.5 N` | `g⁴ ≥ 415` |
| **(b)** The method of `compact_qed_gap.md` with gauge-invariant functions and operator norms (Theorem 1, in Lean) | `g⁴ C_F ≥ 20 N` | `g⁴ ≥ 53.4` |

The conditions are sufficient. They come from the estimates and not from the model. Nothing here concerns weak coupling or the continuum
limit. On a cubic lattice in `D` space dimensions the theorem in Lean applies with `d = 2(D - 1)`, also at strong coupling and at a fixed spacing only. (b) does not become a proof at small `g` by better counting: for `κ → ∞` the ground state is not near the product
vacuum.

## (a) Where the factor `160 e` is lost

`Ω = e^T |o⟩`, `T` a combination of creation operators of excited links, `|o⟩` the state without flux. The norm is
`∑_I ‖P_I f‖₂`, `P_I f` the part of `f` whose set of excited links is `I`. The equation for `T` is solved in the ball
`t_e = ∑_{I ∋ e} |I| ‖P_I T‖ ≤ r`. `s` is the set of the four links of a plaquette, `T_s` the part of `T` excited in `s`. The proof bounds
`‖e^(-T_s) V_p e^(T_s)‖ ≤ ‖V_p‖ e^(2 ‖T_s‖)` and asks for `‖V_p‖ e^(2 ‖T_s‖) d (1 + 2r) ≤ Δ r`.

| Factor | Value | Origin |
|---|---|---|
| `2N` | norm of `tr U_p + tr U_p†` | on all states, although it is attained only if all four links are excited |
| `4 = √2⁴` | from the operator norm to the block norm | Cauchy–Schwarz over the 16 sets of excited links that a plaquette can reach |
| `e` | `e^(2 ‖T_s‖)` with `‖T_s‖ ≤ 1/2` | the radius `r = 1/8`, and `‖T_s‖ ≤ 4r` |
| `2` | plaquettes at a link | sharp |
| `10 = (1 + 2r)/r` | the ball is mapped into itself | the same radius |

The product is `8 N · e · 2 · 10 = 160 e N`. Two savings do not change the proof.

- *The radius.* The minimum of `16 e^(8r) (1 + 2r)/r` is `427.1`, at `r = 0.104`. This gains nothing.
- *Gauge invariance.* `T` can be sought among the gauge-invariant functions. Then `P_I T ≠ 0` only if no vertex has exactly one link in `I`,
  since a nontrivial irreducible representation has no invariant vector. So `|I| ≥ 4`, `‖T_s‖ ≤ ∑_{e ∈ s} t_e/4 ≤ r`, and the minimum of
  `16 e^(2r) (1 + 2r)/r` is `155.43`, at `r = 0.309`.

The remaining loss is the use of one norm for all states. `e^(-T)` acts on links that `V_p` has returned to the vacuum, and those were
filled by `e^T` before; and `V_p` has the norm `2N` only where all four links are filled. (b) uses both.

## (b) Is there an analogue of the method for compact QED?

**Yes, with two changes.** Positivity is not needed: the bounds (A) and (B) of `compact_qed_gap.md` are bounds of absolute values, and
positivity of the ground vector enters only the theorem on the decay in time there. What the proof uses of a plaquette term is

1. a link of the plaquette that is in the vacuum before is excited after;
2. a bound of the term in the norm in which the creation operators are multiplicative;
3. a space `L` of functions `T`, preserved by the equation, whose configurations have at least 4 excited links.

**The obstacle to a literal analogue** in the spin basis is in 2 and 3, not in 1.

- For `U(1)`, `U_p` permutes the flux configurations, so the bound in 2 is 1 in the `ℓ¹` norm. For `SU(2)` a matrix element of `U_p` between
  products of link states `|j m m'⟩` is a sum of products of Clebsch–Gordan coefficients, of both signs. `U_p` is not a permutation, and the bound in the
  `ℓ¹` norm is a column sum of absolute values. The library has the factor `(5/2)^k` for `k` links (`LGTLean/Models/SU2Lattice/`), `39` for a
  plaquette. In the basis of group elements `U_p` is diagonal and the heat kernel is positive, but there the vacuum is the constant
  function, no link is in the vacuum or excited in a configuration, and 1 has no meaning.
- For `U(1)`, Gauss' law selects configurations, the closed fluxes. For a nonabelian group it is not a condition on single
  configurations of link states. The charge that is one, the `N`-ality, allows a single link in the adjoint representation.

*Ways round.* In 2, `ℓ²` within a set of excited links and `ℓ¹` over the sets; the norm of the creation operators only needs the sets. In 3,
`L` is the space of gauge-invariant functions. A gauge transformation is a product over the links that fixes the vacuum of each link, so it commutes with
the creation operator of an invariant function, and the equation preserves `L`. The support has at least 4 links, as in (a).

### The bound of a plaquette

Let `J` be a set of excited links and `ψ` a function with this excited set, `j = |J ∩ s|`.

**Lemma 1.** *`‖tr U_p ψ‖ ≤ ‖ψ‖` if `j ≤ 3`, and `‖tr U_p ψ‖ ≤ N ‖ψ‖` always.*

*Proof.* If the link `e ∈ s` is in the vacuum, `ψ` does not depend on `U_e`, and `tr U_p = tr(U_e A)` with `A` unitary and independent of `U_e`. By
Schur's relation `∫ |tr (U A)|² dU = tr(A A†)/N = 1`. ∎

So `‖V_p ψ‖ ≤ 2|β| N^(j/4) ‖ψ‖`. The links of `s` outside `J` are excited in `V_p ψ`, because `∫ U_e dU_e = 0`. So the excited set `K` of a part of `V_p ψ` is
given by the links of `J ∩ s` that return to the vacuum. For `τ ≥ 1`, by Cauchy–Schwarz over their sets,

`∑_K τ^|s∖K| ‖P_K V_p ψ‖ ≤ 2|β| θ^j ‖ψ‖`, `θ = N^(1/4) √(1 + τ²)`.                                       (1)

### Exponentials

Let `t_e ≤ r` for all `e`, `σ = r/4`; so `∑_{I ∋ e} ‖P_I T‖ ≤ σ`.

**Lemma 2.** *Let `θ ≥ 1` and `x ≥ σ θ^i/i` for `1 ≤ i ≤ 4`. If `f` has the excited set `J`, then
`∑_I θ^|I ∩ s| ‖P_I e^(±T_s) f‖ ≤ θ^|J ∩ s| (1 + x)^|s∖J| ‖f‖`.*

*Proof.* Let `n = |s∖J|`. One factor `T_s` adds a set `I` with `i = |I ∩ s| ≥ 1`, disjoint from `J`. Counting `I` with weight `1/i` at each link of `I ∩ s`,
`∑_I θ^i ‖P_I T‖ ≤ n x`, and at most `n - 1` links of `s` remain free. By induction the `m`-th power has the bound
`θ^|J ∩ s| n(n-1)⋯(n-m+1) x^m ‖f‖`. The sum over `m` with the factors `1/m!` is `(1 + x)^n`. ∎

For `θ = 1` one can take `x = σ`. Put `τ = 1 + σ`, `q = 1 + x` for the `θ` of (1), `Q = max_{1≤i≤4} θ^i q^(4-i)`, `F_p = e^(-T) V_p e^T`.

**(A)** *`‖F_p |o⟩‖ ≤ 2|β| q⁴`.* Lemma 2 for `e^(T_s)|o⟩` with the weights `θ`, then (1), then Lemma 2 for `e^(-T_s)` with the weights 1, which gives the
factor `τ` for each link that returned to the vacuum.

**(B)** *If `f` has the excited set `I` with `j = |I ∩ s| ≥ 1`, then `‖[F_p, a†(f)]|o⟩‖ ≤ 2|β| M_j ‖f‖`, `M_j = θ^j q^(4-j) + σ Q/τ`.*
*Proof.* `a†(f)` commutes with `T`. The first part of the commutator is `e^(-T_s) V_p e^(T_s) f`, and Lemma 2 for `f` replaces `q⁴` by `θ^j q^(4-j)`.
The second is `e^(-T_s) a†(f) V_p e^(T_s)|o⟩`. Only the part of `V_p e^(T_s)|o⟩` counts in which the links of `I ∩ s` are in the vacuum. They were excited
before, by 1. Choose one of them, `e₀`. The part of `e^(T_s)|o⟩` with `e₀` excited is `e^(T_s) T'`, `T'` the part of `T` with `e₀` excited, and Lemma 2 bounds it by
`∑_{I' ∋ e₀} ‖P_{I'} T‖ θ^i q^(4-i) ≤ σ Q`. The links of `I` are occupied by `f`, so at least one factor `τ` less is needed for `e^(-T_s)`. ∎

### The fixed point and the gap

Let `μ ≥ M_j/j` for `1 ≤ j ≤ 4`.

**Theorem 1.** *If `4κ (q⁴ + μ r) ≤ r` for some `r > 0`, then `H` has a gap of at least `Δ (1 - 4κμ) > 0` above a unique ground state, among all states, with or without static
charges, for every `L`. Among the gauge-invariant states it is four times as large. For `N ≥ 2` the condition holds with `r = 3/(5N)` if `20 N κ ≤ 1`, that is*

`g⁴ C_F ≥ 20 N`,

*and then `1 - 4κμ ≥ 16/25`, with `μ = (9/5) N`.*

*Proof.* The equation is `ε(x) T(x) = - ⟨x| ∑_p F_p |o⟩`, `ε(x) ≥ Δ |x|` with `|x|` the number of excited links. So the new `t_e` is at most `1/Δ` times the norm of the part of
`∑_p F_p|o⟩` with `e` excited. The two plaquettes that contain `e` give `4|β| q⁴`. If `e` is not in `p`, let `n_e` be the projection on the states with `e` excited. It commutes with `V_p`,
and `e^(-T) n_e e^T = n_e + a†(T')`, `T'` the part of `T` with `e` excited. So `n_e F_p|o⟩ = [F_p, a†(T')]|o⟩`, and by (B) and `∑_p |I ∩ s_p| ≤ 2|I|` these plaquettes give at most
`2|β| μ ∑_{I ∋ e} 2|I| ‖P_I T‖ ≤ 4|β| μ r`. The ball is mapped into itself. Brouwer's theorem gives a solution in `L` if `L` has finite dimension. So all this is done
for the compression of `H` to finitely many states of each link, with `E²` below a cutoff. The compression does not increase the norm in Lemma 1, a link in the vacuum is still
excited or the term vanishes, and the cutoff commutes with the gauge transformations. So the constants do not depend on the cutoff, and the gap passes to the limit as in
`LGTLean/Models/YangMills/StrongCouplingGroundVector.lean`. For the gap, `e^(-T) H e^T - E₀ - ε` maps `f` to
`∑_p [F_p, a†(f)]|o⟩`, with norm at most `4|β| μ ‖ |x| f ‖`. The rest is as in `LGTLean/Reduction/ProductVacuum/Gap.lean`.

*Numbers.* With `r = 3/(5N)`, `σ = 3/(20N)`. All of `σ θ^i`, `1 ≤ i ≤ 4`, decrease with `N`, so `N = 2` is the worst case. There the least `μ` is `3.48`, with `q⁴ + μ r = 2.944 ≤ 3`.
For all `N ≥ 2` one can take `μ = (9/5) N`; then `q⁴ + μ r ≤ 1.902 + 1.08 ≤ 3` and `4κμ ≤ 9/25`. ∎

*The best that (1), (A), (B) give*, by a scan over `r`: `κ⁻¹ = 39.24` for `N = 2`, `51.24` for `N = 3`, and `κ⁻¹/N → 13.6` for large `N`. For `N = 1` it is `28.1`, against `19` in
`compact_qed_gap.md`; the difference is `√(1 + τ²)` per link in place of `τ`, the price of operator norms.

### What is not improved

- Lemma 1 is used as `N^(j/4)`, although the bound is 1 for `j ≤ 3`. For large `N` the condition should be of order `κ⁻¹ ~ 1` from the terms with `j ≤ 3`; the term `j = 4` alone gives the factor `N`.
- The counting lemma `2n - 3` of `compact_qed_gap.md` uses only the set of links and holds for gauge-invariant functions. Here `2n` is used.

## Declarations

| Step | Declaration |
|---|---|
| Lemma 1: a loop is an isometry when one of its links is without flux; it excites that link | `LGT.YangMills.IsLinkBasis.norm_loopOperator_of_vacuum`, `…loopOperator_apply_eq_zero_of_vacuum` (`Models/YangMills/VacuumLink.lean`) |
| (1) | `LGT.ProductVacuum.isFilling_two`, `LGT.YangMills.IsLinkBasis.isFilling_cutoffInteraction` |
| Lemma 2 | `LGT.ProductVacuum.blockNorm_weigh_exp_creation_le` |
| (A), (B) | `LGT.ProductVacuum.IsFilling.blockNorm_conjExp_ket_le`, `….blockNorm_commutator_le_of_block` |
| `n_e F_p\|o⟩ = [F_p, a†(T')]\|o⟩` | `LGT.ProductVacuum.weigh_conjExp_creation_ket` |
| At least four links | `LGT.YangMills.IsLinkBasis.four_le_card_of_mem_cutoffInvariants` |
| The fixed point and the gap | `LGT.ProductVacuum.IsFillingPerturbation.exists_isDressing` |
| The numbers | `LGT.YangMills.exists_isFillingBounds_plaquette` |
| The limit without a cutoff | `LGT.YangMills.IsLinkBasis.exists_groundVector_of_vacuumLinks` |

Not in Lean: the table of (a), the constants of the scan over `r`, the factor four for the gauge-invariant states, and the remarks on the obstacle.
