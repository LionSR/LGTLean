# A gap above two patterns: convergence of the local block-diagonalization

Status: **Theorem A is proved in Lean**, `LGT.PatternGap.exists_gap` (`Reduction/PatternGap.lean`), with small differences: the block `D` of the supports with at least `n₀` sites is carried along as a bounded operator of small norm, so the error enters the lower bound too. In Lean also: the exact eigenvectors, the gap above them and the energy of every local set in the low states (`LGT.PatternGap.exists_isGappedGroundSpaceOn`), and the steps for the flux in abstract form (`LGT.PatternGap.exists_flux_steps`, `LGT.PatternGap.IsFluxStage.convert`). Not in Lean: that the gauge theory satisfies the hypotheses. Section 3, the application to the gauge theory, is a paper proof (read once more, section 5). Constants `C` depend on the dimension and `N` only
and are not computed. It replaces 4.4 and 4.5 of `massless_quarks_gap.md`.

## 1. Abstract theorem

**Setting.** A finite set of sites with a net of local algebras `𝒜_X`; operators of disjoint sets commute (for fermions: the
even ones). `h_b`, `b ∈ 𝔅`, are commuting self-adjoint operators with discrete spectrum in `{0} ∪ [J, ∞)`, unbounded allowed,
each of a finite set `I_b`, with at most `C` of the `I_b` at a site. `H₀ = Σ_b h_b`, and

`E_X = Σ_{I_b ⊂ X} h_b`, `P_X` = projection onto `E_X = 0`. On `1 - P_X`, `E_X ≥ J`.

An operator `V` is **admissible** on `X` if `V ∈ 𝒜_X` and `V` commutes with every `h_b` with `I_b ⊄ X`.
`𝒞` is a class of admissible operators closed under sums, products, adjoints and multiplication by functions of the `h_b`,
`I_b ⊂ X` (here: even, gauge invariant, commuting with `C`), such that

(LI) for `V ∈ 𝒞` on `X`, `X` connected and not the whole volume, `P_X V P_X = c P_X`.

**Supports do not grow by collars.** If `V` is admissible on `X` and `W` on `Y`, then `V W` is admissible on `X ∪ Y`: from
`I_b ⊄ X ∪ Y` follow `I_b ⊄ X` and `I_b ⊄ Y`. A wall that crosses the boundary of `X` is an `h_b` with `I_b ⊄ X`; it commutes with
`V_X`, hence with everything built from it. The collar is paid once, in the initial supports.

**Norm.** Let `λ` run over the joint eigenvalues of the `h_b`, `I_b ⊂ X`, with projections `p_λ` and total energy `E(λ)`. Put

`[V]_X = sup_λ Σ_{λ'} ‖p_{λ'} V p_λ‖ / max(E(λ), J)`.

It is relative to the energy of the *initial* state, and `ℓ¹` in the final one. By admissibility it does not increase if `X` is
enlarged. For a family, `‖V‖_κ = sup_x Σ_{X ∋ x} e^{κ|X|} [V_X]`, and `‖V‖'_κ` has the additional factor `|X|`.

**Theorem A.** There are `κ₀` and `a₀ > 0`, which depend on `C` only, such that the following holds. Let `H = H₀ + Σ_X V_X`, `V_X ∈ 𝒞`
self-adjoint, `X` connected, `‖V‖_{κ₀} ≤ a ≤ a₀`. Then there are a unitary `U`, a product of exponentials of local operators, and a
number `E` with

`U H U* = E + H₀ + Σ_X V̂_X + D`, `V̂_X P_X = P_X V̂_X = 0`, `‖V̂‖_{κ₀/2} ≤ C a`,

where `D` acts between the ground states of `H₀` in the whole volume `Λ` only and `‖D‖ ≤ C J |Λ| e^{-κ₀|Λ|/2}`. Hence, if the smallest positive value of
`H₀` is `Δ₀`, all other eigenvalues of `H` lie at least `(1 - C a) Δ₀ - ‖D‖` above `E`.

*The last step.* `V̂_X` is self-adjoint, so with `v = ‖p_{λ'} V̂_X p_λ‖` symmetric and `Σ_{λ'} v ≤ [V̂_X] E(λ)` (it vanishes on `P_X`),
`|⟨ψ, V̂_X ψ⟩| ≤ ½ Σ v (‖ψ_λ'‖² + ‖ψ_λ‖²) ≤ [V̂_X] ⟨ψ, E_X ψ⟩`, and `Σ_X [V̂_X] E_X ≤ C a H₀`.

## 2. Proof

**2.1 Splitting.** By (LI) subtract `c_X` times the identity, `|c_X| ≤ J [V_X]`. Then `V_X = K_X + K_X* + V^d_X`,
`K_X = (1 - P_X) V_X P_X`, `V^d_X = (1 - P_X) V_X (1 - P_X)`. For creators `O_X = (1 - P_X) O_X P_X` put

`o_X = Σ_λ (E(λ)/J) ‖p_λ O_X‖`, `k_X = Σ_λ ‖p_λ K_X‖ / J`, so that `O = E_X^{-1} K` has `o_X = k_X`.

**2.2 Why the simple iteration fails.** With `S_X` from `[H₀, S_X] = K_X - …` only, the new creators contain `[S, V^d]`: linear in `K`, with
the constant factor `a`, and with one factor `|X|`, i.e. a loss of `κ`, in every step. A linear gain does not pay for infinitely many losses;
the bound grows like `n!`. So `V^d` has to be kept in the equation for `S`.

**2.3 The linear equation, without loss.** Look for `S = Σ_X (O_X - O_X*)` such that `K + [S, H₀ + V^d]` has no creators. For
`Z = X ∪ Y` the creator part of `[O_X - O_X*, V^d_Y]` is `-V^d_Y O_X P_Z`: the other three products vanish on `P_Z`, since
`V^d_Y P_Y = 0` and `O_X* P_X = 0`; and `P_Z V^d_Y = 0`. So the equation is

`E_Z O_Z + Σ_{X ∪ Y = Z} V^d_Y O_X P_Z = K_Z`.

Let `λ` be the final state of `O_X P_Z`. It is excited only at `b` with `I_b ⊂ X`. `V^d_Y` does not vanish on it only if one of them has
`I_b ⊂ Y`, and `Σ_λ' ‖p_λ' V^d_Y p_λ‖ ≤ [V^d_Y] E_Y(λ)`. Therefore

`Σ_Y [V^d_Y] e^{κ|Y|} E_Y(λ) ≤ Σ_b h_b(λ) Σ_{Y ⊃ I_b} e^{κ|Y|} [V^d_Y] ≤ ‖V^d‖_κ E(λ)`:

**the number of places where `V^d` can act is paid by the energy that the state has, and not by `|X|`.** This is where the `ℓ¹` sum over `λ`
is needed; with operator norms a factor `|X|^{1/2}` would remain. For `x ∈ Y \ X` the sum over the positions in `Y` gives
`‖V^d‖'_κ`. Altogether the map `O ↦ -E^{-1} Σ V^d O P` has the norm at most `C ‖V^d‖'_κ` for `sup_x Σ_{X ∋ x} e^{κ|X|} o_X`, at the *same*
`κ`. If this is at most `1/2`, the equation has a solution with `‖o‖_κ ≤ 2 ‖k‖_κ`.

**2.4 Products.** Column sums on `Z = X ∪ Y`, for an initial `λ` on `Z`:

- `V_Y` then `O_X` or `O_X*`: at most `o_X [V_Y] max(E(λ), J)`. For `O_X*` the column norm is `sup_λ ‖p_λ O_X‖ ≤ o_X`.
- `O_X` then `V_Y`: the final energy is that of `O_X` plus at most `E(λ)`, so at most `3 o_X [V_Y] max(E(λ), J)`.
- `O_X*` then `V_Y`: the energy went down, at most `o_X [V_Y] max(E(λ), J)`.

So `[[S_X, V_Y]]_Z ≤ C o_X [V_Y]`, with a universal `C`. **The two scales do not appear.** Summing over `X ∩ Y ≠ ∅` costs one factor `|X|` or `|Y|`:
`‖[S, V]‖_{κ-δ} ≤ (C/δ) ‖o‖_κ ‖V‖_κ`. The exponential series converges for `C ‖o‖_κ ≤ δ/2`; `[S, H₀]` is given by 2.3 and is not estimated as a
commutator with an unbounded operator.

**2.5 Quadratic convergence.** Conjugate with `e^S`. What remains besides `H₀ + V^d`:

- `K + K* + [S, H₀ + V^d]`: no creators; it adds to `V^d` a term of size `(C/δ) ‖o‖ ‖V^d‖`;
- `[S, K + K*]`, `½[S, [S, H₀ + V^d]]` and higher: of size `(C/δ²) ‖o‖² `, since `[S, H₀ + V^d]` is itself of size `(C/δ)‖o‖`.

So with `u_n = ‖k‖` and `v_n = ‖V^d‖'` at `κ_n`, `κ_{n+1} = κ_n - δ_n`, `δ_n = κ₀ 2^{-n-2}`:

`u_{n+1} ≤ (C/δ_n^4) u_n²`, `v_{n+1} ≤ v_n + (C/δ_n^4) u_n`.

`u_n` decays doubly exponentially, so the losses are harmless, and `v_n ≤ 2a·C` stays below the bound of 2.3. The terms with `X` the
whole volume have no (LI): `P_Λ V P_Λ` is collected in `D`. It enters the later steps with a factor `J|Λ|e^{-κ₀|Λ|/2}`. ∎

*Remark.* `[S, V^d]` contains `|X|` in 2.4 also when `V^d_Y` acts next to `O_X` on a state that is already excited in `Y \ X`. That part goes to
`V^d`, not to the creators, and it is added once per step with the factor `u_n`. This is the reason why the loss is allowed there.

## 3. The gauge theory

**3.1 The energies.** The sites are the *vertices*. `𝒜_X` contains the operators of the vertices in `X` and of the links with *both* ends in `X`.
On the gauge-invariant states, for `e = (x, y)`, `I_e = {x, y}` and

`h_e = (g²/2) E_e² + J w_e`, `w_e = 0` if one end is empty and the other full, `w_e = 1` otherwise,

*also if an end is coloured*. (With `w_e = 0` for coloured ends, `P_X` contains states coloured by flux outside `X`, and
(LI) fails. (An earlier version had this error.) For a connected set `X` with at least two vertices, `E_X = 0` means exactly the two patterns, with no
flux on the links inside `X`. The smallest positive value of `H₀` is `min(2DJ, E₁)` up to the wall energy at the flux: one flipped vertex has
`2D` walls, for sides `≥ 4`.

**3.2 (LI).** `V` commutes with `C`, which exchanges the patterns: the two diagonal elements agree. If `X` is not all of the torus, some `x ∈ X`
has a neighbour `y ∉ X`. A map from one pattern to the other changes `n_x`, and `V ∈ 𝒜_X` does not act on `y`. On a state in which `y` continues the
pattern, `w_e` would change from `0` to `1`. But `V` commutes with `h_e`, since `I_e ⊄ X`. So the off-diagonal elements vanish.
(With links as separate sites this fails for a set `X` of all vertices without one link. That is why the sites are the vertices.)

**3.3 Before Theorem A: finitely many steps for the flux.** After one dressing the elements from low to high are of size `J`. From a state with a wall
this is `J/J`, not small in the norm `[·]`. So first dress `m` times with respect to the flux alone: `P^E_X` = no flux on the links of `X`,
creators divided by the electric energy. This is an ordinary local Schrieffer–Wolff transformation with a *fixed* number of steps, each with a gain `x` and a
constant loss of `κ`. The low space is degenerate, so it could not be repeated for ever, but `m = 4` is enough. The initial supports are
chosen such that each term contains all links and neighbours of the vertices on which it acts; a coloured vertex there means a flux in the support.

| from → to | size | relative to the initial energy |
|---|---|---|
| low → low, after `J Σ w_e` and the constants | `C (x^{N-2} + x²) J` | `≤ C x`, if there is a wall; without a wall only creators, over `J`: the same |
| low → high | `C x^4 E₁` | `C x²` |
| high → low, high → high | `C x E₁` | `C x` |

The difference between `J w_e` and the true second order on coloured ends is of size `J`, on states with flux in the support: `C x²`.
A hop from a link with a given representation leads to at most `N` others, so the sum over `λ'` is finite, also without a cutoff.
Hence `‖V‖_{κ₀} ≤ C x`, for every `N ≥ 3`, even or odd.

**3.4 Result.** For `N ≥ 3`, `b ≤ K t`, even sides `≥ 4` and `x ≤ x₀(N, D, K)`: two eigenvalues whose distance is at most `C J |Λ| e^{-c|Λ|}`,
and all others at least `(1 - C x) 2 D J` above the lower one, up to the same error. There is no wall variable, no spin network, and no sign.
The bound of the splitting is exponentially small in the *volume*, stronger than the claim in section 1 there: to go from one pattern
to the other every vertex must be changed.

## 4. Where to attack it

1. 2.3 at `x ∈ Y \ X`, and that no other product has a creator part.
2. 3.2, and whether every operator that occurs is a function of the operators of `X` in the class `𝒞`.
3. 3.3: that `m` steps with the degenerate low space keep each term even, gauge invariant and commuting with `C`, and the third order of
   low → low (only the baryon hop for `N = 3`).
4. The powers of `δ` in 2.5 are generous but not computed.

What a Lean proof needs: the norm `[·]`, 2.3 as a contraction, and the recursion 2.5; then 3.2 and 3.3 for the model. Theorem A mentions no gauge theory.
Not compared with the literature yet.

## 5. Second reading

**Checked:** the four products of 2.3 on `P_Z`; that the final states of `O_X P_Z` are excited only inside `X`; the case `x ∈ Y \ X`; the column
sums of 2.4; the last step after Theorem A; 3.2. Not checked in detail: 3.3, and the powers of `δ` in 2.5.

**A repair in 2.5.** The term `D = P_Λ V P_Λ` gives the creators `O_X D`, which are linear in `u`, with the factor
`|Λ| e^{-(κ_m - κ_{n+1})|Λ|} ≤ C/δ`: a linear term with a loss, as in 2.2. Put `D` into the linear equation: solve for `S` such that
`K + [S, H₀ + V^d + D]` has no creators. Then `O_X D` belongs to the contraction, with the coefficient `|Λ| ‖D‖ / J`.

**Gauss' law is not needed.** For `N ≥ 3` the second order on *all* flux-free states of a link `e = (x, y)` is, from
`∫ U_ab Ū_cd = δ_ac δ_bd / N` and `∫ U_ab U_cd = 0`,

`-(t² / (N E₁)) [n_x (N - n_y) + n_y (N - n_x)]`,

diagonal in the quark numbers, also at coloured vertices. **In Lean** for `SU(N)`, `N ≥ 3`, on the untruncated link
space: `P T_e² P = (|t|²/N) [n_x (N - n_y) + n_y (N - n_x)] P` (`LGTLean/Reduction/SecondOrderHopping.lean`,
`corner_hopTerm_mul_hopTerm`; the integrals in `LGTLean/Models/YangMills/SpecialUnitarySecondOrder.lean`), and `w_e = 0` on `(0, N)`, `(N, 0)`
only, `w_e ≥ 1/N` otherwise (`inv_le_wallEnergy`). The first generator is explicit, `S_e = E₁⁻¹ (T_e P_e - P_e T_e)` with
`[H_E, S_e] = T_e P_e + P_e T_e` on the whole space (`LGTLean/Reduction/HoppingGenerator.lean`, `electric_lie_hopGenerator`). The steps and
their bounds are in Lean as well, see the end of this section.

**The operator `C` needs real coefficients.** It maps `t_e ψ†_x U_e ψ_y + h.c.` to the same term with the complex conjugate of `t_e`, and
`β tr U_p + β̄ tr U_p†` to the term with `β̄`. So `t_e` and `β_p` have to be real and the lattice bipartite; staggered signs `±1` are allowed.
**In Lean** (`LGTLean/Examples/ChargeConjugation.lean`, `IsLinkBasis.exists_chargeConjugation`): on the untruncated `ℓ²` of the
configurations, for `SU(N)` and other compact groups with such a conjugation, there is a unitary `C` that commutes with these terms, does
not change the electric energy of any link, and maps `n_x` to `N - n_x` at every vertex. It commutes with every `P_e`, and for `SU(N)` it maps
the gauge transformation `ḡ` to `g`, so that it preserves the gauge-invariant states. So it has matrix elements only between configurations with the same value of every `h_e`. The terms
which the steps of 3.3 produce commute with `C`, since they stay in the spaces of `LGTLean/Reduction/TwoPatterns.lean`. The second order is `-J` on `(n_x, n_y) = (0, N), (N, 0)` only. With

`w_e = 1 - [n_x (N - n_y) + n_y (N - n_x)] / N² ∈ {0} ∪ [1/N, 1]`

in place of the definition of 3.1, `P_X` on the whole Hilbert space is exactly the two patterns, colour and the flux outside `X` do not enter, and
the even operators of the whole Hilbert space are the net. The smallest positive value of `H₀` is `2DJ/N` on all states and `2DJ` on the
gauge-invariant ones (for `J` small against `E₁`), and since every step commutes with the gauge transformations, the bound of the gap holds on both with its own value.

**The flux steps of 3.3 need their own scale (a correction, now in Lean).** The generator `S_e = E₁⁻¹ (T_e P_e - P_e T_e)` has the norm `C x`, but it leads
from a state whose energy inside the support can be as small as `J/N = x² E₁` to one of energy `≥ E₁`. In the norm of section 1, relative to `max(E(λ), J/N)`,
the sum of the final energies is of size `x E₁ / (x² E₁) = 1/x`: the bound for the products in 2.4 does not apply to `S_e` with a small constant. So the
steps are done with the electric part of the `h_e` only and with `E₁` in place of `J/N`:

- In this norm `S_e`, `T_e` and (for `b ≤ K t`) the plaquettes are all of size `C x`, and 2.4 applies.
- The projection `P^E_X` onto no flux on the links of `X` has a degenerate range. Creators `(1 - P^E_X) V P^E_X` are divided by the flux energy; each step
  multiplies their size by `C x`, with a fixed loss of `κ`.
- *Low to low.* The second order comes from the first step and from one link at a time: in `P^E_X S_e T_e' P^E_X` with `e ≠ e'` the flux at `e'`
  is not removed, so this vanishes. The rest is of size `C x³ E₁`.
- *Return to the norm of section 1.* The final energies are then resolved by the values of the `w_e` as well. There are at most `K^{|X|}` of them, which
  costs a part of `κ`. Elements from a state with flux inside `X` keep their size, since the initial energy is `≥ E₁`; elements from low states are divided by `x² E₁`, which gives
  `C x` for low to low and `C x^{m-1}` for low to high after `m` steps. So `m = 2` would do for low to high; four is safe.

**The labels have to separate the representations (a second correction to 3.3, now in Lean).** The norm is a sum over the values of the final energies. The remark
"a hop leads to at most `N` others" concerns representations, not energies: one value of `E²` can belong to several representations, and a hop from all of them
together reaches more values. For one link this can be repaired by a count of the values near the initial one, but for a plaquette the four counts multiply. Repair:
write the energy of a link as `E² = (E² - g) + g`, where `g` is a function of the representation, `g = 0` for the trivial one, different for different representations,
and with values between two positive constants below `C_F` otherwise. Both parts are in `{0} ∪ [c, ∞)`, their sum is unchanged, and their values determine the representation.
The number of representations that one link variable reaches from `J` is at most `N²`: with the multiplicities `m_K` of `K` in `J ⊗ F`,
`Σ_K m_K² = ∫ |χ_J|² |χ_F|² ≤ N² ∫ |χ_J|² = N²`. So the column sum of a hop is at most `N²` times its norm, and that of a plaquette at most `N⁸` times, uniformly.

**Lean status of 3.3.** Two steps suffice. Proved without a truncation, with an explicit constant that does not contain the size of the lattice:

- the steps relative to the electric energies, `LGT.PatternGap.exists_flux_steps`, and the conversion to the energies with the walls,
  `LGT.PatternGap.exists_wall_form` (`LGTLean/Reduction/FluxWalls.lean`);
- the labels, with at most `4 N²` reached by a link variable: `LGT.YangMills.exists_isLinkBasis_isFluxLabel`. Lean counts the two orientations and a
  representation together with its dual, so the number is four times that of the text. For all terms the bound `(4 N² + 1)⁴` per energy is used, which is
  far from sharp;
- the second order, `J w_e - J` for a hop and `-2 |β_p|²/ε_p` for a plaquette, and the vanishing of the products of different terms
  (`LGTLean/Examples/PatternCreators.lean`). Two different plaquettes must have different sets of links;
- the result for the lattice, `LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le` (`LGTLean/Examples/PatternWallsUniform.lean`);
- the hypotheses on the energies, the link variables and the supports for `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)^D`, `L ≥ 2`: supports of at
  most `12 D` sites, at most `12 D²` of them at a site (`LGTLean/Examples/PatternTorus.lean`).

**Not yet in Lean:** the final theorem on the two vacua and the gap, from these statements.

**Why `N = 2` is excluded.** For `SU(2)` one has `∫ U_ab U_cd = ε_ac ε_bd / 2`, and two quarks hop together. **In Lean**
(`LGTLean/Examples/SU2SecondOrder.lean`, `corner_hopTerm_mul_hopTerm_two`, `isFluxFreeTwo_constProj`), with `B†_x = ψ†_{x0} ψ†_{x1}` and `B_x = ψ_{x0} ψ_{x1}`,

`P T_e² P = P [ (|t|²/2) (n_x (2 - n_y) + n_y (2 - n_x)) - 2 t² B†_x B_y - 2 t̄² B†_y B_x ]`.

*By hand, not in Lean:* on a gauge-invariant state without flux every vertex has 0 or 2 quarks, a spin 1/2 with `S^+ = B†`, `S^- = -B`. For real `t` the second order `-P T_e² P / E₁` is
`(t²/E₁)(4 S^z S^z - 4 S^x S^x - 4 S^y S^y - 1)`, and after a rotation by `π` about the `z` axis on one sublattice `(t²/E₁)(4 S_x · S_y - 1)`:
the Heisenberg antiferromagnet with the coupling `4 t²/E₁`. The baryon hop is of the same order as the energy of the walls, so it is not a small perturbation
of `H₀`, and it maps the two patterns to other states. The hypothesis of the reduction, a second order that is diagonal, is therefore false for `N = 2`.
*Expected, not proved here:* no gap uniform in the volume, because of the continuous symmetry of the effective Hamiltonian. That the reduction fails is not by itself
a proof that the gap of the full Hamiltonian closes.

## 6. Literature (short search; besides `massless_quarks_gap.md`, section on the literature)

Successive local block-diagonalization with bounds uniform in the volume: Fröhlich and Pizzo, arXiv:1812.02457 (chains, bounded interactions);
Del Vecchio, Fröhlich, Pizzo and Rossi, arXiv:1908.07450 (chains, unbounded interactions), arXiv:1908.07486 (chains, analytic in the coupling,
nondegenerate ground state), arXiv:2007.07667 (higher dimension). Theorem A is of this kind. In arXiv:2007.07667 the unperturbed Hamiltonian is a
sum of terms on single sites with a product vacuum (a parenthesis says that the methods extend to degenerate ground states);
unbounded interactions are deferred there to a paper in preparation (`main.tex`, line 492,
not looked up). Theorem A differs in the unperturbed Hamiltonian, which has the terms `h_b` on pairs of sites and a local ground space of
dimension two, and in the norm. The theorems were not compared line by line.
