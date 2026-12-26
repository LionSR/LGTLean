# Chiral order at positive temperature for massless staggered quarks

**Status, 2026-12-26.** The claim of section 1 is a paper argument, unrefereed, with one step (4.2) that rests on a form of an existing theorem that has to be checked. In Lean: the abstract theorem on reflection positivity of traces, also with fermions (section 6). Nothing else of this note is in Lean.

## 1. Claim

`SU(N)`, `N ≥ 3`, one massless staggered flavour, `D ≥ 2`, no cutoff of the links,

`H = a Σ_e E_e² + Σ_e t_e (ψ†_x U_e ψ_y + h.c.) + Σ_p β_p (tr U_p + h.c.)`, `|t_e| = θ`, `-K θ ≤ β_p = β ≤ 0`, `J = N θ²/(a C_F)`,

on a torus with **all lengths divisible by four** and the boundary conditions of 2.3: antiperiodic for odd `N`, periodic or antiperiodic for even `N`. Let `s_x = (-1)^x (2 n_x/N - 1)`. For `a ≥ a₀ θ` and `1/T ≥ b₀/J` the Gibbs state on the gauge-invariant states satisfies `⟨s_x s_y⟩ ≥ c₀ > 0` for all `x`, `y`, uniformly in the volume.

**Verdict on the proposed argument.** The idea works. Four points have to be changed:

1. The reflection exchanges particles and holes, so a full vertex has to be gauge invariant: the matrices need determinant one, or the odd sites a background charge. "Every compact matrix group" is false as stated (2.2).
2. The boundary signs are a real restriction for odd `N` (2.3).
3. The chessboard estimate for single vertices gives nothing for walls between two equal vertices, since each value `s_x = ±1` alone has probability close to 1/2. One needs blocks of two vertices, and lengths divisible by four (3).
4. In step 4 the event repeated over the lattice makes only half of the links of one direction bad (4.1). This changes constants only.

## 2. Reflection positivity

### 2.1 The reflection

Transform `ψ_x → i^{|x|} ψ_x`, `|x| = x_1 + ⋯ + x_D`. The hopping amplitudes `(-1)^{x_1 + ⋯ + x_{μ-1}} θ` become `iθ (-1)^{x_1 + ⋯ + x_{μ-1}}`. Let the plane cut the links between `x_1 = 0` and `x_1 = 1`, and let `x ↦ x'` be the reflection. The map `Θ` is antilinear and multiplicative on the operators of the left half, with

`Θ(ψ†_{x,a}) = ψ_{x',a}`, `Θ(ψ_{x,a}) = ψ†_{x',a}`, `Θ(f(U_e)) = f̄(U_{e'})`.

*Links in one half.* `Θ(τ ψ†_x U ψ_y + h.c.) = -τ ψ†_{x'} U ψ_{y'} + h.c.` So links parallel to the plane need `τ_{e'} = -τ_e`: this holds, because their sign contains `(-1)^{x_1}`, which changes under `x_1 → 1 - x_1`. A link in the direction 1 is also reversed, and needs `τ_{e'} = -τ̄_e`, which holds for `τ = iθ`. For a plane in the direction `ν > 1` use `Θ(ψ†_x) = (-1)^{x_1 + ⋯ + x_{ν-1}} ψ_{x'}`; the same check goes through. This is the flux `π` per plaquette of Lieb, arXiv:cond-mat/9410025.

*Mass.* `Θ(n_x) = N - n_{x'}` and `(-1)^{x'} = -(-1)^x`. So `m (-1)^x n_x` goes to `m (-1)^{x'} n_{x'}` plus a constant: a staggered mass is allowed. And `Θ(s_x) = s_{x'}`.

*Cut links.* Put a midpoint on the link, `U = U₁ U₂`. The map `f(U) ↦ f(U₁ U₂)` is an isometry onto the functions invariant at the midpoint, and `E² = E₁² = E₂²` there, so `a E² = (a/2)(E₁² + E₂²)`. With `A_c = Σ_a ψ†_{x,a} (U₁)_{ac}` one has `Θ(A_c) = Σ_b (U₂)_{cb} ψ_{x',b}`, so

`τ ψ†_x U ψ_{x'} + h.c. = τ Σ_c A_c Θ(A_c) - τ̄ Σ_c A_c† Θ(A_c†)`.

For `τ = ± iθ` both terms have the same coefficient. For real `τ` they have opposite signs, and there is no positivity in this form.

*Plaquettes through the plane.* `tr U_p = Σ_{cc'} M_{cc'} Θ(M_{cc'})` with an even operator `M` of the left half, and the same for the adjoint. In `-H` the coefficient is `-β_p`, so `β_p ≤ 0` is needed: this is the sign of the Wilson action.

*Fermionic sign.* `-H = -H_L - Θ(H_L) ± iθ Σ_c A_c Θ(A_c) + Σ_k B_k Θ(B_k)`, `A_c` odd, `B_k` even. In the Jordan–Wigner representation with the left half first, `A Θ(A) = A F ⊗ Ā`, `F` the parity of the left half. **Both signs `±` are allowed, if the sign is the same for all cut links**: a unitary operator on the right half maps `± i A F ⊗ Ā` to `(A F) ⊗ (A F)‾`. This is the theorem in Lean. It is the structure of Jaffe and Pedrocchi, arXiv:1305.1792.

### 2.2 The gauge-invariant trace

The projection onto the gauge-invariant states is the product of the averages over the gauge group at the vertices of the left half, their images, and at the midpoints `∫ dh R(h) Θ(R(h))`. This is a mean of operators `B Θ(B)` with even `B`.

**The condition on the group.** `Θ` maps the gauge transformation `Γ(D(g))` of the quarks at `x` to `det D(g)^{-1} Γ(D(g))` at `x'`. So the Gauss law is reflected to the Gauss law only if `det D = 1`, or if the odd vertices carry the background charge `det^{-1}`, that is the usual staggered Gauss law of `U(1)` and `U(N)`. For `SU(N)` there is no condition.

### 2.3 The second cut and the boundary signs

On a ring the plane has a second intersection, where the left end of a link is in the right half. There the coefficient of `A_c Θ(A_c)` is `-iθ` if it is `+iθ` at the first one. The two have to be equal, so **in the form with `iθ` the fermions have to be antiperiodic**. In the real form this means

* `L ≡ 2 mod 4`: periodic, `L ≡ 0 mod 4`: antiperiodic real amplitudes, in every direction.

A sign on all links through a plane can be moved by a gauge transformation, and commutes with all `n_x`. For even `N` it is absorbed by the center element `-1` of `SU(N)`, so for even `N` there is no condition. For odd `N` it is a twist by the baryon number, and a true condition.

### 2.4 Numerical check

`numerics/reflection_positivity_ring.py`: free fermions on rings with 4 and 6 sites. The matrix `tr(e^{-βH} A_i Θ(A_j))` over all even monomials of the left half is positive for antiperiodic `iθ` (smallest eigenvalues `2.6 · 10⁻³` and `3.0 · 10⁻⁶`, with a staggered mass `1.9 · 10⁻³` and `1.3 · 10⁻⁶`) and not for periodic `iθ` (`-4.6 · 10⁻²`, `-7.4 · 10⁻²`).

`numerics/reflection_positivity_z2_ladder.py`: the `ℤ₂` gauge theory with one colour on a ring of four rungs, 4096 gauge-invariant states, over all functions of the occupations and the electric fields in the left half. With flux `π` for the fermions and `β_p < 0`: positive (`1.4 · 10⁻⁶`, with a mass `6.4 · 10⁻⁷`). With `β_p > 0`, or without the staggering signs: not positive (`-1.0 · 10⁻⁴`). Reversing both gives a unitarily equivalent model, as it must. With the Gauss law without background charge even the symmetry under `Θ` fails; this is the condition of 2.2.

## 3. Chessboard and contours

*The defect of the first version.* A link is bad if `(n_x, n_y)` is not `(0, N)` or `(N, 0)`. For the bad pair `(N, N)` one has `s_x = 1`, `s_y = -1`. If the event is written as a product over single vertices, the chessboard estimate bounds it by the probabilities of `s = 1` everywhere and of `s = -1` everywhere, which are both about 1/2. So the link has to stay in one block.

*Blocks.* For the links of the direction 1 that begin at an even `x_1` take the blocks of these links, and in the direction 1 only the planes between the blocks, in the other directions all planes. Reflections in planes between blocks do not cut a block. The antipode of such a plane is one of them only if `L_1/2` is even. All directions are needed, so all lengths are divisible by four.

*Repeated event.* For a bad pair `(k, l)` the reflected pattern has all links of the blocks bad. The links between the blocks in the direction 1 may be good, for example `+ - | - + | + -` in `s`. So `P_univ` contains at least `V/2` bad links, and

`Prob(all links of γ₀ are bad) ≤ q^{|γ₀|}`, `q = (N + 1)² max_{(k,l)} ⟨P_univ^{(k,l)}⟩^{2/V}`

for every set `γ₀` of links in one of the `2 D` classes (direction and parity).

*Contours.* If `s_x = s_y = ±1` fails, then `x` or `y` is at a bad link, or a connected set of plaquettes dual to bad links separates them, or winds around the torus. A contour with `n` links contains `n/(2D)` links of one class, so its probability is at most `q^{n/(2D)}`. There are at most `V C_D^n` contours of size `n`; those that separate `x` from `y` are counted from `x` or `y` with the factor `n^D`, and the winding ones have at least `min L_μ` links. This needs `D ≥ 2` and `q ≤ q₀(D)`. Finally `⟨s_x s_y⟩ ≥ 1 - 2 Prob(not s_x = s_y = ±1)`.

All `n_x` commute with each other and with the gauge transformations, so these are probabilities.

## 4. The bound of `q`

**4.1.** Let `N_bad` be the number of the bad links, `0 < δ = c J/N`. `P_univ ≤ e^{βδ(N_bad - V/2)}`, and `N_bad` commutes with the projection onto the gauge-invariant states. By the Golden–Thompson inequality

`⟨P_univ⟩ ≤ e^{-βδV/2} Z(δ)/Z(0)`, `Z(δ) = tr e^{-β(H - δ N_bad)}`.

`Z(0) ≥ e^{-βE₀(0)}`, and `E₀(0) ≤ E₀(δ) + δ ε₁ D V` with the density `ε₁` of the bad links in a ground state of `H - δ N_bad`, by the variational principle.

**4.2. The step that needs an existing theorem in a new form.** `H - δ N_bad` differs from `H` by bounded diagonal terms of size `δ` on the links, which are symmetric under the charge conjugation. If the transformation used for the two vacua applies to it with constants that do not depend on the volume,

`H - δ N_bad ≥ E₀(δ) - η V + (1 - C a') U* H₀ U` on the gauge-invariant states, `a' = θ/a`,

with `H₀` the energy of the walls and of the flux, and with `ε₁` and `η/δ` small for small `a'`, then `Z(δ) ≤ e^{-β(E₀(δ) - ηV)} tr e^{-β(1 - Ca') H₀}`. The last trace is a classical sum: it is at most `2 exp(V r(βJ))` with `r → 0` as `βJ → ∞`; the flux contributes `Σ_{k ≠ o} e^{-β a ev_k/2}` per link, which is small since `βa ≥ βJ`. To be checked against `LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`: the term `δ N_bad` is not of the form of the hopping terms there, and is of the order of the walls, not smaller.

**4.3.** Together `⟨P_univ⟩^{2/V} ≤ exp(-βδ (1 - 2 D ε₁ - 2 η/δ) + 2 r(βJ)) · 2^{2/V}`, which tends to zero as `βJ → ∞`.

`N = 2` is excluded here only, and has to be: the second order is then a Heisenberg antiferromagnet with a continuous symmetry, and there is no order at `T > 0` to be expected for `D = 2`.

The decay of the correlations at high temperature is a separate statement. It is not proved here, so "phase transition" is not claimed.

## 5. The way to Lean

The states of a link are infinitely many. The restriction to a box of electric energies that is the same on both halves is `p ⊗ p̄`, and it maps `B ⊗ B̄` to `(pBp) ⊗ (pBp)‾`. So the restricted Hamiltonian has the structure of 2 *exactly*, and the theorem is needed for finite matrices only. The limit is the convergence of the Gibbs states of the restricted Hamiltonians, which the library has for thermal networks. Steps, in order:

1. finite matrices, with fermions (done);
2. the isometry `f(U) ↦ f(U₁ U₂)` on the representative functions, with `E²` and the projection at the midpoint;
3. the two halves of a lattice with a plane, the vertices of the left half first in the order, and `H` in the form of 2.1; other orders by the sign of the reordering;
4. the limit;
5. chessboard for blocks, contours, 4.2.

## 6. In Lean

`LGTLean/Net/ReflectionPositivity.lean`:

* `LGT.IsReflectionPositive.exp_add`: `exp (A ⊗ 1 + 1 ⊗ Ā + K)` is a sum of `B ⊗ B̄` if `K` is.
* `LGT.IsReflectionPositive.trace_exp_mul_nonneg`: `tr (e^{-βH} P (B ⊗ B̄)) ≥ 0`.
* `LGT.IsReflectionPositive.trace_exp_fermion_nonneg`: the same with the couplings `± i A_c F ⊗ Ā_c` of odd operators, for even `P` and `B`.

## 7. Sources

- arXiv:1305.1792v3 (Jaffe, Pedrocchi), `RP_for_Majoranas.tex`, lines 318–323: `0 ≤ Tr(A ϑ(A) e^{-H})` for `A` in the even algebra of one half, for finitely many Majoranas and restricted signs of the couplings; lines 326–331: it fails for odd `A` and for other signs. The couplings of odd operators across the plane have one common sign, of either kind (lines 206–215), as in 2.1. Statement read, proof not.

Checked by their abstracts only:

- arXiv:cond-mat/9410025 (Lieb): flux `π` minimizes the energy at half filling, also at positive temperature.
- arXiv:2209.06031v7 (Goto, Koma): order of staggered fermions with a strong four-fermion interaction in the Hamiltonian formalism, at low positive temperature for dimension at least three, by reflection positivity and the infrared bound. No gauge field.
- Salmhofer and Seiler, Commun. Math. Phys. 139 (1991) 395: Euclidean, strong coupling limit, `U(N)`, dimension at least four.

The papers of Dyson, Lieb and Simon and of Fröhlich and Lieb on spin systems were not opened. Two web searches (2026-12-26) found no statement of the claim of section 1 for the Hamiltonian gauge theory with quarks. That is no claim that it is new.
