# Extraction notes: gauged Gaussian fermionic projected entangled pair states

Sources, each read in full (body and appendices, without bibliography and figure code):

- **S** = arXiv:1607.08115, `SU2PEPS.tex` (Zohar, Wahl, Burrello, Cirac): `SU(2)`, two dimensions. Proposed key `zwbc16`.
- **U** = arXiv:1507.08837, `U1PEPS.tex` (Zohar, Burrello, Wahl, Cirac): `U(1)`, two dimensions. Proposed key `zbwc15`.
- **M** = arXiv:1710.11013, `MC.tex` (Zohar, Cirac): any gauge group, evaluation by sampling configurations. Proposed key `zc17`.
- **Z** = arXiv:2008.00882 (Emonts, Bañuls, Cirac, Zohar): the pure `ℤ₃` theory. Proposed key `ebcz20`.

Line numbers refer to those files. "[not in paper]" marks additions of these notes.

**Status.** Sections 5 and 6 are the list as it was before the Lean proofs. The outcome of each case, as far as decided, is in section 8; where the two differ, section 8 holds.
What section 8 does not mention is not verified. A doubtful formula is "suspected"; the proposition beside it is what Lean has
to prove or refute. Verdicts `\gapnote{..}{..}` are proposals, conditional on the Lean result. Formulas that look right are listed as propositions to prove (section 5),
also unverified. (Before this rule was set, small numerical scripts had been run on some of the formulas. Their output is not used as evidence here.)

**Citations.** `grep` for the four arXiv numbers in `TNLean`, `QICLean` and `LGTLean`: none of the three libraries cites any of the papers in Lean, blueprint or paper-gap notes.
The only mention is `docs/plan.md` of LGTLean, target 4 of Stage 17.

## 0. The four questions

**(1) Truncation (S 1028–1096).** The paper's argument is a complete proof as far as reading shows. The matrix `U` of a link enters only by `r†_m ↦ Σ_n U_{mn} r†_n` on the two
modes of the outgoing leg. The possible products are `1`, `r†_m`, `r†_1r†_2`; antisymmetry leaves for the last one only the determinant of `U`, which is 1. So `j ∈ {0, ½}` is claimed
exactly, with a link space of dimension 5. The claim on expectation values (1081–1091) is claimed exactly too, for observables with at most one matrix element `U_{mn}` on each link; the paper excludes
two factors on one link. Gaussianity is not used. The propositions are P1–P4 in section 5.

**(2) The Gauss law (S 944–974, U 1411–1467, M 407–414, Z 398–432).** The proofs use:
(a) `A(x)` is invariant under the virtual gauge transformation; (b) the replacement `r† ↦ U r†` turns left translations of `U` into the transformation of `r†` and right translations into the other
transformation (`Urrel`, S 929); (c) the bond functional is invariant under the simultaneous transformation of its two ends; (d) the transformations fix the virtual vacuum; (e) `A(x)` and the bond operators are even, so
those of different vertices or links commute. Not used: that `A` is Gaussian; the exclusion principle (it serves the truncation only). The fermionic structure needed is that even elements of the exterior
algebra on disjoint sets of modes commute, and that `Λ(D(g))` acts by algebra automorphisms.

**(3) Exact statements of M.** `Ψ = ∫dG |G⟩ ⊗ ψ(G)`, with `ψ(G)` a state of the matter.
Diagonal observables: `⟨F(U)⟩ = ∫F(G)p(G)dG`, `p(G) = ‖ψ(G)‖²/∫‖ψ‖²` (186–205). Strings with fermions at the ends: the same with a two-point function in `ψ(G)` (532–549). Operators not
diagonal in `G`: `F_O(G) = ∫dG'⟨G'|O|G⟩⟨ψ(G')|ψ(G)⟩/‖ψ(G)‖²` (567–584); a convention is needed where `ψ(G) = 0`. The "absence of the sign problem" is `p ≥ 0`, because `p` is a squared norm. The estimators
`F` need not be positive, or real. No statement is made on their variance.

**(4) The library.** `LGTLean/States/PEPS` has bosonic tensors on any finite directed multigraph: `LGT.PEPS.gaugeOp_gpeps` (local conditions imply the Gauss law), the converse (`GaugeNecessity.lean`,
`GaugeNecessityVertex.lean`), corollaries for normal tensors, and the gauging of a PEPS by a finite group (`LGT.PEPS.gaugingMap_peps`). The contraction is a sum over labels; there is no fermionic
contraction. Also present: `GroupElement.gauge_invariant_iff` (pure gauge, any group), `GroupElement.gauge_tensorBasis`; the fermion site `Λ(ℂⁿ)` (`FermionFock.Fock`, `cdag`, `c`, `secondQ`, `secondQ_mul_cdag`),
its occupation basis (`FermionFock.basis`) and Hilbert space (`FermionFock.hilbertCAR`, `CARFamily`); two colours in the basis of the sectors (`SU2Fermion.siteBasis`); fermions on several vertices through Jordan–Wigner
strings (`Gauge/JordanWigner.lean`); links with cutoff (`Realization/CutoffFlux.lean`); the untruncated link on functions (`RepFunctions.gaugeLink`, `coeff`); clock and shift operators (`Models/PureFlux/ZNClock.lean`).
Missing: a version of `gauge_invariant_iff` with matter, the truncation statement, contractions in an exterior algebra, Gaussian states, Pfaffian and determinant formulas for overlaps.

## 1. arXiv:1607.08115 (S): content

- `ℤ²`, spinors `ψ†_m` at the vertices, virtual spinors `l, r, u, d`. `R^a = ½α†σ^aα`, `L^a = ½α†σ^{aT}α` (162–199). Right: `Θ_g α†_m Θ_g† = α†_n D_{nm}(g)`. Left: `Θ̃_g α†_m Θ̃_g† = D_{mn}(g)α†_n`.
- `A = exp(T_{ij}α†_iα†_j)` (289); bonds `H = ½exp(ε_{mn} l†_m(x+e₁)r†_n(x))`, `V` (293–307); `ω = HhH†` (311); state (325). Statements 1–3 (333–410): global invariance from the virtual Gauss law.
- Form of `T`: `TSU2` (478), rotations (496–535), `Tgen` (551) with parameters `t, x, z`; `x = z = 0` if the particle number is conserved. BCS form, parent Hamiltonian (629–662), continuum limit (670–799).
- Gauge field: `G_a` (862), `Θ^P` (866); gauging `r† ↦ Ur†` on even, `Ūr†` on odd vertices (888); Gauss law (944–974); truncation (1028–1096), `Uop` (1071).
- Pure gauge theory: virtual particle–hole transformation, `(x,z) ↦ (x,z)/(x²−z²)` (1103–1201, `Hyptran`). Transfer matrices (1227–1366, 1389–1507), Wilson loops (1516–1627), static charges (1629–1652), theory with matter (1654–1745): the formulas of the transfer operators and their covariance are exact; the gaps, the perimeter law, the static charges and the theory with matter are numerical or estimates.

Conventions. The paper's `Θ_g|h⟩ = |hg⁻¹⟩` is the library's `right g`; its `Θ̃_g|h⟩ = |g⁻¹h⟩` is `left g⁻¹`, so `Θ̃` reverses products. The Gauss transformation at `x` by `g` is the library's gauge transformation by `g⁻¹`.
On odd vertices the matter and `U` are in the conjugate representation.

## 2. arXiv:1507.08837 (U): content

- One mode `ψ` with charge `s_xψ†ψ` at each vertex, eight virtual modes `l_±, …`; `A` (136), bonds `½exp(l†_+r†_+)exp(l†_-r†_-)` (158–166), state (175). Virtual fields `E = α†_+α_+ − α†_-α_-` and Gauss law `G_0` (270–283).
- `th:gauss` (301–337): `T` couples only modes of opposite sign. Global invariance (339–365), phases (368–455), rotations (498–612), final form `Tmatrix` (643) and its classification `th:Tmatrix` (660).
- Dispersion and BCS coefficients `α(k), β(k)` (999–1029), unpaired modes (1031), phase diagram (1060–1285).
- Links of spin `ℓ`, `Σ_± = L_±/√(ℓ(ℓ+1))`; for `ℓ = 1` the shifts of `E ∈ {−1,0,1}` cut off at the ends. `lemma:local` (1411–1445), replacements `reps` (1448), verification (1460–1467).
- 't Hooft loops (1595–1609); the case `z = 0` (1677–1698). Appendices: covariance matrix (1876–2187), Gaussian map (2197), determinants (2459–2667).

Conventions. The link with `ℓ = 1` is the library's cutoff link with flux set `{−1,0,1}`. The staggered charge `s_xψ†ψ` has no constant offset.

## 3. arXiv:1710.11013 (M): content

`Ψ = ∫dG|G⟩|ψ(G)⟩` (65, 176); diagonal observables (186–205); virtual spinors in any set of representations (107–170); `ψ(G') = θ_hψ(G)` (390–404) and gauge invariance (407–414); covariance matrices (420–523);
further observables (525–610); a `ℤ₃` example (612 ff.). Conventions as in S.

## 4. arXiv:2008.00882 (Z): content

`H = (g²/2)Σ_ℓ[2 − P − P†] + (1/2g²)Σ_p[2 − (Q†Q†QQ + h.c.)]` (208); algebra of `P, Q` (229); `Θ(x)` (239); `P|q⟩ = |q−1⟩` (264); `Ψ(G)` as a Gaussian network (303); `E_0, G_0` (330, 335); fiducial operator (345); gauging (370);
bonds pairing `l_+` with `r_-` (384); gauge invariance (398–432); norm (508), electric estimator (525); several layers (447, 722–747); `T(y,z)` (713). The rest is variational Monte Carlo for `L ≤ 6`.

## 5. Propositions to prove

Notation: `Λ(ℂⁿ)` is `FermionFock.Fock n`, `Λ(M)` is `FermionFock.secondQ M`, `|Ω⟩ = 1`. For a lattice, `h·G` is `GroupElement.gaugeAct`: `(h·G)(e) = h(src e)G(e)h(dst e)⁻¹`.

| | Proposition | Source | Library | Missing | Difficulty |
|---|---|---|---|---|---|
| P1 | For `D : G →* M_2(ℂ)` with `det D(g) = 1` and every linear `ℓ : End Λ(ℂ²) → ℂ`: `(g ↦ ℓ(Λ(D(g)))) ∈ span{1, D_{ab}}` | S 1034–1064 | `FermionFock.secondQ`, `RepFunctions.coeff` | nothing | low |
| P1' | [not in paper] For `M ∈ M_n(ℂ)`: `Λ(M)e_S = Σ_{\|T\|=\|S\|} det(M_{T,S}) e_T`; so for any `D` into `GL_n` the span in P1 is that of the minors of `D(g)`: on a link only the representations `Λ^k`, `0 ≤ k ≤ n`, occur | suggested by S | `FermionFock.basis`, `secondQ` | compound matrices | low to medium |
| P2 | On every link the gauged state lies in the span of P1 (P1') | S 1093 | P1 | the state as a function of `Λ(D(g_e))` | low, once the contraction exists |
| P3 | `P = P* = P²`, `PΨ = Ψ`, `O` a product of operators on distinct links ⇒ `⟨Ψ, ∏U_eΨ⟩ = ⟨Ψ, ∏(PU_eP)Ψ⟩` | S 1081–1091 | tensor-product operators | — | low |
| P4 | The five-dimensional `U` of `Uop` is `PUP` in the orthonormal basis `1, √2 D_{mn}`, and `(U_{11}U_{22} − U_{12}U_{21})\|000⟩ = \|000⟩`, `(U_{m1}U_{m2} − U_{m2}U_{m1})\|000⟩ = 0` | S 1053, 1071, 1076 | `Realization/SU2Half.lean` | comparison of bases | low |
| P5 | `D ε Dᵀ = (det D) ε` for `D ∈ M_2`; hence `ε_{mn}l†_mr†_n` is invariant (Statement 2) | S 362–395 | used in `FermionFock.secondQ_mul_cdag` | — | low |
| P6 | **Matter-valued criterion.** For a family `ψ : (E → G) → 𝓜` and gauge action `θ` on the matter: `Σ_G\|G⟩ ⊗ ψ(G)` is gauge invariant ⇔ `ψ(h·G) = θ_hψ(G)` for all `h, G` (⇐ in paper, ⇒ [not in paper]) | M 390–414 | `gauge_invariant_iff` (trivial matter), `gauge_tensorBasis` | the matter factor | low |
| P7 | For finite `G`: `⟨Ψ, F(U)Ψ⟩ = Σ_GF(G)‖ψ(G)‖²`, and `‖ψ(h·G)‖ = ‖ψ(G)‖` if `θ` is unitary | M 186–205 | — | inner product on the state space | low |
| P8 | `⟨Ψ, OΨ⟩ = Σ_G‖ψ(G)‖² F_O(G)` with `F_O(G) = 0` where `ψ(G) = 0` | M 567–584, Z 793 | — | as P7 | low |
| P9 | **Fermionic Gauss law.** For even `A(x)` in `Λ(legs at x) ⊗ (matter)`, any group, any finite graph, with (a)–(e) of section 0: `ψ(h·G) = θ_hψ(G)` | S 944–974, U 1411, M 390, Z 398 | bosonic `gaugeOp_gpeps` | contraction in the exterior algebra | medium |
| P10 | `lemma:local` (U 1411), conditions I–III ⇒ local Gauss law; `Σ_±` of `reps` satisfy II, III | U 1411–1467 | `CutoffFlux` | case of P9 | medium |
| P11 | 't Hooft operator: `∏_{b∈∂𝒟}e^{iqs_bΣ(b)} = ∏_{x∈𝒟}e^{iqQ_x}` on gauge-invariant states | U 1595 | flux statements in `Gauge/FluxCut.lean`, `Gauge/Divergence.lean` | corollary | low |
| P12 | `⟨Ω\|e^{A a_k a_{-k}}e^{B b_kb_{-k}}e^{C a†_kb†_{-k}}e^{D a†_{-k}b†_k}\|Ω⟩ = det(ADBCᵀ + 1)` for square complex matrices | U 2459–2570 | — | Cauchy–Binet with P1', or induction on modes | medium |
| P13 | `α(k)`, `β(k)` with the printed `A_i, B_i` (1002–1027); `α(0,0) = (1−(y+z)²)²(1−(y−z)²)²`, `α(π,0) = (1−y²+z²)⁴`; for `y = 1, z = 0` lines 1247–1248 | U | — | P12 and polynomial identities; the last three are identities in the `A_i` alone | low, little value |
| P14 | For `t = 0`, `x² ≠ z²`, on the torus: `Ψ_{x,z}(G) = c·Ψ_{x',z'}(G)` for all `G`, `(x',z') = (x,z)/(x²−z²)`, `c ≠ 0` independent of `G` | S 1103–1201 | — | complement duality in the exterior algebra | medium |
| P15 | `Tr(ρ_Γρ_M) = √det((1 − ΓM)/2)` for pure Gaussian states | M 520, Z 508 | — | Gaussian states, Pfaffians | high |
| P16 | Pure gauge, several layers: if each `Ψ_i : (E → G) → ℂ` is constant on orbits, so is `∏_iΨ_i` | Z 447–453 | `gauge_invariant_iff` | nothing | trivial |
| P17 | `∂_α⟨O⟩` formula (540) for finite sums; `∂\|Ψ\|²/\|Ψ\|²` (559); gradient (887) by `d Pf(X) = ½Pf(X)Tr(X⁻¹dX)` | Z | — | Pfaffians for the last | low / high |

## 6. Suspected errors

For each: line, printed statement, corrected statement, why doubtful, the deciding proposition with usable definitions, and the proposed note.

### 6.1 Claims that may be false as printed

**E1. M 607: the mass term needs no average over the gauge field.** Note `zc17_mass_term_average.tex`, `false-source`.
Let `Ψ = Σ_G|G⟩ ⊗ ψ(G)` and `n = Σ_mψ†_m(x)ψ_m(x)`. *Printed:* the expectation of `n` "does not even require Monte-Carlo integration, as it does not involve the gauge field".
*Corrected:* `⟨n⟩ = Σ_Gp(G)⟨n⟩_{ψ(G)}`, `p(G) = ‖ψ(G)‖²/Σ‖ψ‖²`. *Doubt:* `n` acts on the matter only, but the state `ψ(G)` depends on `G` through the holonomies, so `⟨n⟩_{ψ(G)}` need not be constant.
*Lean:* one vertex, one self-link, `G = ℤ₂ = {±1}`, gauge action on the matter by the parity `(−1)^{ψ†_1ψ_1+ψ†_2ψ_2}`, `ψ(g) = (1 + (1+g)ψ†_1ψ†_2)|Ω⟩ ∈ Λ(ℂ²)`.
Prove (i) `Σ_g|g⟩ ⊗ ψ(g)` is gauge invariant, (ii) `⟨n⟩_{ψ(−1)} = 0 ≠ ⟨n⟩_{ψ(1)}`, (iii) `⟨n⟩_Ψ` is neither of the two. To make it a state of the paper's form, also prove that `ψ(g) = ⟨Ω_v|e^{rl}(gauged by g)exp(ψ†_1ψ†_2 + ψ†_1l† + ψ†_2r†)|Ω⟩` up to
the sign `g ↦ −g`. *Uses:* `FermionFock.hilbertCAR`, `number`, `hilbertCAR_number_apply`, `parity`, `GroupElement.gaugeAct`.
The self-link is the torus of one site; if that is thought degenerate, use two vertices joined by two links, with `g` the holonomy.

**E2. Z 728: the norm of a state with layers is the product of the norms.** Note `ebcz20_layer_norm.tex`, `false-source`.
Let `Ψ(G) = ∏_iΨ_i(G)` and `‖Ψ‖² = Σ_G|Ψ(G)|²`. *Printed:* `⟨Ψ|Ψ⟩ = ∏_i⟨Ψ_i|Ψ_i⟩`. *Corrected:* `|Ψ(G)|² = ∏_i|Ψ_i(G)|²` for each `G`. *Doubt:* a sum of products is not the product of the sums; all layers share one gauge field. What follows (744–747) seems
to use fixed `G` only.
*Lean:* `G = ZMod 3`, a finite set `E ≠ ∅` of links, two layers with `y = z = 0`, so `Ψ_1 = Ψ_2 = 1`: `Σ_{G : E → ZMod 3}1 ≠ (Σ_G1)²`, that is `3^{|E|} ≠ 3^{2|E|}`. For normalized layers: `Σ_G|Ψ_1|⁴ = 1 = Σ_G|Ψ_1|²` forces `Ψ_1` to be supported on one configuration.
*Uses:* `Finset.sum`; no library definition.

**E3. U 1039: `α(k) ≥ 0` for all `y` and `z`.** Note `zbwc15_alpha_positive.tex`, `false-source`.
*Printed:* "`α(k) ≥ 0` for all the values of the parameters `y` and `z`". *Corrected:* for real `y, z`. *Doubt:* 654 has `y, z ∈ ℂ`, and `α(0,0) = (1−(y+z)²)²(1−(y−z)²)²` (1042) is then not real in general. Lines 1062–1067 restrict the phase diagram to real `y, z` for simplicity, but say that the definitions and the gapless condition hold for complex values.
*Lean:* (i) for `z = 0`, `y² = 1 − e^{iπ/4}`: `(1−y²)⁴ = −1`; (ii) for real `y, z, k_1, k_2`: `0 ≤ α(k_1,k_2)` with the printed `A_i` (1020–1023). *Uses:* Mathlib only.

**E4. M 571: the kernel of a local operator is a product over links.** Note `zc17_local_operator_kernel.tex`, `local-correction`.
*Printed:* for `O` acting on the links `ℒ`, `⟨G'|O|G⟩ = ∏_{e∉ℒ}δ(g_e,g'_e)∏_{e∈ℒ}f_O(g_e,g'_e)`. *Corrected:* `∏_{e∉ℒ}δ(g_e,g'_e)·f_O((g_e)_{e∈ℒ},(g'_e)_{e∈ℒ})`. *Doubt:* the printed form holds only for products of operators on single links.
*Lean:* `G = ZMod 2`, `ℒ` of two links, `O` the projection on `|00⟩ + |11⟩`: there are no `f_1, f_2 : ZMod 2 → ZMod 2 → ℂ` with `O_{(a,b),(a',b')} = f_1(a,a')f_2(b,b')`. *Uses:* `Matrix`, `kroneckerMap`.
For the electric energy, one link, both forms agree.

**E5. Z 345–354: the fiducial operator is invariant under `G_0`.** Note `ebcz20_virtual_gauss_signs.tex`, `local-correction` (the corrected signs are in U 270–283 and agree with Z 812).
Let `s = ±1` be the parity of the vertex and `n_c = c†c`. *Printed:* `E_0(k) = s(n_{k_+} + n_{k_-})` (330), `G_0 = E_0(r)+E_0(u)−E_0(l)−E_0(d)` (335), `A = exp(ΣT_{ij}a†_ib†_j)`, `a = (l_+,r_-,u_-,d_+)`, `b = (l_-,r_+,u_+,d_-)`, `T_{14} = T_{23} = z/√2` up to sign (713), and
`e^{iαG_0}Ae^{−iαG_0} = A` for all `α` (351). *Corrected:* `E_0(k) = s(n_{k_+} − n_{k_-})`. *Doubt:* with the printed sign `l†_+d†_-` has charge `−2s` and `r†_-u†_+` charge `2s`; the text calls `a` negative and `b` positive modes, which needs the minus sign.
*Lean:* on `Λ(ℂ⁸)`, `N = Σ_cw_cn_c` with integer weights `w`: (i) `e^{iαN}` acts as `Λ(diag(e^{iαw_c}))`; (ii) for the printed weights and `z ≠ 0` there is `α` (also `α = 2π/3`) with `Λ(diag)A|Ω⟩ ≠ A|Ω⟩`; (iii) for the corrected weights `Λ(diag)A|Ω⟩ = A|Ω⟩` for every `T`. It is enough to compare the coefficients of
degree 2, the matrix `T`: `w_{a_i} + w_{b_j} = 0` wherever `T_{ij} ≠ 0`. *Uses:* `FermionFock.secondQ`, `FermionFock.basis`, `FermionCharge`.

**E6. Z 370–373, 417–418, 425–432: gauging operator and bond identity.** Same note as E5.
*Printed:* `𝒰_G(ℓ) = exp(i s_x q(ℓ)δE_0(x,r))`, where `E_0` contains `s_x` already, and `ω e^{iδE_0(x−e₁,r)} = ω e^{−iδE_0(x,l)}`, for bonds pairing `l_±(x)` with `r_∓(x−e₁)`. *Corrected* (one consistent set, to be confirmed): `𝒰_G(ℓ) = exp(iq(ℓ)δE_0(x,r))` and `ω e^{iδE_0(x−e₁,r)} = ω e^{+iδE_0(x,l)}`, with the corrected `E_0` of E5.
*Doubt:* `s_x` appears twice and cancels; the sign in the bond identity does not match the corrected `E_0`; the signs `±, ∓` change between 417 and 418.
*Lean:* (i) for weights `w`, `ω` with `⟨ω| = ⟨Ω|(1 + r_-l_+)(1 + r_+l_-)`: `⟨ω|e^{iα(n_{r+}−n_{r−})} = ⟨ω|e^{−iα(n_{l+}−n_{l−})}`, and the staggered form at neighbouring vertices with opposite `s`; (ii) with the corrected set, `Ψ(h·G) = Ψ(G)` for every `N` and even periodic lattice (case of P9);
(iii) with the printed set and `y, z ≠ 0`, `Ψ(G') ≠ Ψ(G)` for some gauge transform `G'` on the 2×2 torus. (iii) is the only heavy one, 32 modes, and can be left out: (ii) and E5 (ii) suffice for a `local-correction`. *Uses:* `GroupElement.gauge_invariant_iff`, `FermionFock`.

### 6.2 Formulas with a suspected wrong sign or factor

**E7. M 538–543: two-point function.** Note `zc17_two_point_sign.tex`, `local-correction` (U 2019 has the form `iℛ_{kk} + ½`).
With `ℛ_{mn}(x,y) = (i/2)⟨[ψ_m(x),ψ†_n(y)]⟩` (107). *Printed:* `⟨ψ†_m(x)ψ_n(y)⟩ = −iℛ_{nm}(y,x)`. *Corrected:* `iℛ_{nm}(y,x) + ½δ_{mn}δ_{xy}`; the estimator 543 has the same sign. *Doubt:* the canonical anticommutation relations seem to give `[ψ_n,ψ†_m] = δ − 2ψ†_mψ_n`; also U 2019 differs.
*Lean:* in any `CARFamily`: `cdag a * c b = ½(δ_{ab} − (c b * cdag a − cdag a * c b))`; and the printed identity fails for `a ≠ b` in the one-particle state `(|a⟩+|b⟩)/√2`, for `a = b` in the vacuum, where the left side is 0. *Uses:* `CARFamily.c_cdag`, `FermionFock.c_cdag`.

**E8. S 866–872: Gauss transformation at odd vertices.** Note `zwbc16_odd_vertex_gauss_law.tex`, `local-correction`.
*Printed:* for `x` odd `Θ^P_g = Θ̃^s_gΘ̃^t_gΘ^{s†}_g(x−e₁)Θ^{t†}_g(x−e₂)Θ̃^{p†}_g(x)`. *Corrected:* the last factor is `Θ̃^p_g(x)`. *Doubt:* the odd charge is `−½ψ†σ^{aT}ψ` (211–221), so `−Q_a` in `G_a` (862) gives `+L^a(ψ)`; also 966 differs.
*Lean:* on `Λ(ℂ²)` with `Θ̃_g = Λ(D(g)ᵀ)`: (ψ†_m ↦ Σ_n D_{mn}(g)ψ†_n): the fiducial operator couples `ψ†` to the gauged leg by `K = Σ_mψ†_m ⊗ f_m`, where the physical left translation sends `f_m ↦ Σ_{m'}D_{m'm}(g⁻¹)f_{m'}` (935). Prove (i) `K` is invariant for all `g` when `Θ̃_g` acts on `ψ†`; (ii) `K` is not invariant for `D(g) = diag(i,−i)` when `Θ̃_g†` acts. *Uses:* `FermionFock.secondQ`, `secondQ_mul_cdag`, `RepFunctions.conj_leftHom_linkU`.

**E9. Z 229–234 with 264: the clock and shift relation.** Note `ebcz20_clock_shift.tex`, `local-correction`.
*Printed:* `P†QP = e^{iδQ}`, `Q|q⟩ = e^{iδq}|q⟩`, `P|q⟩ = |q−1⟩`, `δ = 2π/N`. *Corrected:* `P†QP = e^{−iδ}Q` with these `P, Q` (or `e^{iδ}Q` with `P|q⟩ = |q+1⟩`). *Doubt:* the exponent contains the operator `Q`; and lowering `q` seems to give the opposite sign.
*Lean:* on `ZMod N →₀ ℂ`, `N ≥ 3`: `P†QP = e^{−iδ}Q` and `P†QP ≠ e^{iδ}Q`. *Uses:* `Models/PureFlux/ZNClock.lean` (`clock`, `shift`, `clock_single`, `shift_single`).

**E10. Z 818–836: the matrix `M(Φ)` of the electric estimator.** Note `ebcz20_electric_kernel.tex`, `local-correction`.
Majorana operators `c_1 = c + c†`, `c_2 = i(c − c†)` (756), `p = 1 + e^{iΦ}`, `m = e^{iΦ} − 1`, `t = tan(Φ/2)`. *Printed:* the terms `+i(m/p)r_1r_2 + i(m/p)l_1l_2`, twice the monomial pattern `−i r_1l_1`, `−i r_2l_1`, and `M_{r_1r_2} = M_{l_1l_2} = it`. *Corrected:* `−i(m/p)(r_1r_2 + l_1l_2)`, `−i r_1l_2 − i r_2l_1`, `M_{r_1r_2} = M_{l_1l_2} = −it`.
*Doubt:* with 756, `c†c = ½(1 − ic_1c_2)`, so `e^{iΦc†c}` has `−i(m/p)c_1c_2`; the second term of 820 has `r_1l_1` where the matrix 835 has `r_1l_2`.
*Lean:* in the algebra of two modes: `e^{iΦr†r}(1+l†r†)rr†ll†(1+rl) = (p/4)[1 − (m/p)r_1l_1 − ir_1l_2 + (m/p)r_2l_2 − ir_2l_1 − i(m/p)(r_1r_2 + l_1l_2) − r_1r_2l_1l_2]`. A statement on 4×4 matrices. *Uses:* `FermionFock.occMatrix` or explicit matrices. Consequence to examine: whether 525 with the printed `M` gives the complex conjugate, which would not affect `P + P†`.

**E11. S 1573–1581: first correction of a plaquette.** Note `zwbc16_plaquette_expansion.tex`, `local-correction`.
*Printed:* `|Ψ⟩ ∝ |Ω⟩ + (z⁴/4)|W⟩ + (z⁴/4)|W†⟩ + …`, `⟨W⟩ ≈ z⁴/2`. *Corrected:* `|Ω⟩ + (z⁴/4)|W⟩ + …`, the same `⟨W⟩`. *Doubt:* for `SU(2)` the trace is real, so `W = W†` and the printed sum counts one state twice, while 1580 uses each term once.
*Lean:* (i) `tr A⁻¹ = tr A` for `A ∈ SL(2,ℂ)`; (ii) on one open plaquette with `x = 0`: `Ψ(G) = 1 + (z⁴/4)tr(U_1U_2U_3†U_4†) + O(z⁵)` as a polynomial in `z`. (i) is low, (ii) needs the contraction. *Uses:* Mathlib; `GroupElementWilson.lean`.

**E12. S 710–733: factor `i` in the continuum Hamiltonian.** Note only if the passage is used; `local-correction`.
*Printed:* `H_Δ = 4imt²aΣΨ†α·k̂Ψ` (715), then `4t²aα·k̂` inside `m[…]` (733). *Doubt:* the two lines differ by a factor `i`, and 715 as printed is not Hermitian. *Lean:* for Hermitian `h ≠ 0` and real `c ≠ 0`, `(i c h)ᴴ ≠ i c h`. The limit itself is not a formal statement.

**E13. U 1202–1206: dispersion on the lines `z = y ± 1`.** Same rule. *Printed:* `E(k) ≈ α_1²k⁴`. *Corrected:* `α_2²k⁴`. *Doubt:* the expansion has `α_0` and `α_2` (1186–1190) and no `α_1`; on these lines `α_0 = β_1 = 0` (1200). *Lean:* for `α = α_2k² + O(k⁴)`, `β = O(k³)`: `(|α|²+|β|²)/k⁴ → α_2²`.

**E14. U 711–717 and 1252–1255.** *Printed:* `𝔤(k)` has entries `±R_0 + I_0`; `ℋ = … R̃_0σ_x + Ĩ_0σ_y + P̃_0σ_x`. *Doubt:* the matrix should be antihermitian (`iP_0` on the diagonal), which needs `±R_0 + iI_0`; three real components need three different Pauli matrices, one of them `σ_z`.
*Lean:* `𝔤ᴴ = −𝔤` holds for `iI_0` and fails for `I_0 ≠ 0` real; `(aσ_x + bσ_y + cσ_z)² = (a²+b²+c²)1`, false for `aσ_x + bσ_y + cσ_x`. Note `zbwc15_bdg_matrices.tex`, `local-correction`.

### 6.3 Statements whose proof looks incomplete

**E15. S 355–361, Statement 1.** Note `zwbc16_left_right_singlets.tex`, `clarification`.
*Printed:* `A` invariant under `Θ̂_g` for all `g` ⇔ invariant under the transformation with left and right exchanged; the proof says that the singlets of the two algebras are the same. *Doubt:* no reason is given, and for a general group the claim needs that the set of matrices `D(G)` is closed under transposition. *Corrected proof:* `Θ̃_g = Λ(D(g)ᵀ)`, and `gᵀ ∈ SU(2)`.
*Lean:* if `D : G →* M_n(ℂ)` and for each `g` there is `g'` with `D(g') = D(g)ᵀ`, then for every `x ∈ Λ(⊕_iℂⁿ)`: `(∀g, Λ(D(g))x = x) ⇔ (∀g, Λ(D(g)ᵀ)x = x)`; the hypothesis for `SU(n)`, `U(n)`. A group for which it fails would make the restriction to `SU(2)`, `U(N)`, `SU(N)` visible. *Uses:* `FermionFock.secondQ`, `UnitaryLink.lean`.

**E16. U 325–337, Statement `th:gauss`.** Note not needed if the formal proof is by coefficients. *Printed:* "obtained if the commutators `[G_0,α†_iα†_j]` are c-numbers". *Doubt:* they must vanish; a nonzero c-number cannot occur. *Lean:* E5 (i), (iii) with the converse: `Λ(diag(e^{iαw}))e^{q}|Ω⟩ = e^{q}|Ω⟩` for all `α` ⇔ `w_i + w_j = 0` wherever `T̂_{ij} ≠ 0`.

**E17. M 382–384: no use for a finite subgroup.** Note `zc17_su2_subgroups.tex`, `clarification`.
*Printed:* the five-dimensional construction cannot be used for a subgroup "as there is no non-Abelian 5 dimensional subgroup of `SU(2)`". *Doubt:* "of order 5" seems meant; and restricting `G` to a finite subgroup seems to give a gauge-invariant state anyway, only not filling `ℂ[G]`. *Lean:* (i) P6 applied to the restriction of the family `ψ(G)` to a subgroup `H ≤ G`; (ii) for the quaternion group `Q_8 ⊂ SU(2)`, the functions `1, D_{ab}`
are linearly independent and span a space of dimension 5 in `ℂ[Q_8]`, dimension 8. *Uses:* `QuaternionGroup 2`, P6.

**E18. U 1629–1632.** The absence of topological order "can be ascribed to the non-unitarity" of `W`. An interpretation without a proposition; no note.

### 6.4 Suspected misprints without mathematical consequence

One `local-correction` note for each paper, only if the passage is cited: `zwbc16_misprints.tex`, `zbwc15_misprints.tex`, `zc17_misprints.tex`, `ebcz20_misprints.tex`.

| | Printed | Suspected correction | Why | Deciding proposition |
|---|---|---|---|---|
| S 401 | `e^{iφ𝒩}` | `e^{iφ_a𝒢_0^a}` | the right side is a gauge transformation | none |
| S 211 | `ψ†_mσ̃^aψ_n` | `σ̃^a_{mn}` | free indices | none |
| S 421 | `α^{Ri†}_m` in the middle | `α^{Li†}_m` | both sides have `L` | none |
| S 465 | `T̂^{LL}` | `T̂^{RL}` | conclusion from 461 | Schur: `M` commutes with all `D(g)`, `D` irreducible ⇒ `M = ρ1` |
| S 473–475 | `[G_z,a_i] = −a_i` | `[G_z,a†_i] = −½a†_i` for the listed creation operators | `G_z = ½(…)`, spin ½ | `[½(n_1−n_2), c†_2] = −½c†_2` (`FermionFock.oneBody_mul_cdag`) |
| S 921 | refers to `virtGl` | `virtG` | the transformation is that of `G^a` | none |
| S 1534 | (b) "gapped phase" | "gapless" | next sentences | none |
| S 2034 | `z → −x` | `z → −z` | the sentence before | `Ψ_{x,−z} = Ψ_{x,z}` up to a constant (as P14) |
| U 335 | see E16 | | | |
| U 430 | `exp(iT̃_{ij}a†_ib†_j)` | without `i` | definition of `A` (309) | none |
| U 764 | `P̂(x) − iÎ(x)` | argument `x'−x` | left side of the same line | none |
| U 1305 | `Σ_±\|m⟩ → \|m+1⟩` | `\|m±1⟩` | the two signs | `lim_{ℓ→∞}⟨m±1\|L_±\|m⟩/√(ℓ(ℓ+1)) = 1` for fixed `m` |
| U 1418 | `U_s = e^{iΣ^s}` | `e^{iφΣ^s}`, also `U_t` | `U_V = e^{iφE}` in the same line, 1462 | II of `lemma:local` |
| U 1441 | extra `U_ψ†(x)` in the second line | omit it | condition I has absorbed it | P10 |
| U 2516 | "cyclic/anti-cyclic" permutation | even/odd | the symbol is antisymmetric (2521) | `sign (finRotate 4) = −1` |
| U 2626 | `(1/N)²` | `(1/N!)²` | expansion of the exponentials, cf. 2480 | coefficient of the exponential |
| M 268 | `Θ̃_g\|h⟩ = D_{mm'}\|jm'n⟩` | `Θ̃_g\|jmn⟩` | the right side | none |
| M 697 | `e^{±…(−1)^{x_1+x_2}…}` | one of the two signs | staggering counted twice, or `±` undefined | as E6 |
| Z 468 | `n_links(2 − ⟨P+P†⟩) + n_plaq(…)` | factors `g²/2`, `1/(2g²)` | `H` in 208 | linearity of `⟨·⟩` |
| Z 504 | norm "larger than zero" | nonnegative | `ψ(G)` may vanish | P8 covers the case |
| Z 603 | `T(0,0) = 𝟙` | `T(0,0) = 0` | 713; `A = 𝟙` is meant | `exp(0) = 1` |
| Z 745 | index `i` both summed and fixed | sum over `i'` | notation | none |
| Z 816 | first factor `(1 + l†l)` | `(1 + l†r†)` | 385 | E10 |

## 7. Verdicts

- **S:** worth formalizing: P1, P1', then P9. The phase diagram, the laws for Wilson loops and the continuum limit are numerical or heuristic.
- **U:** P10 is P9 for `U(1)`; do the general statement once. P12 is a lemma on exterior algebras for a general library.
- **M:** P6 is short, exact and holds for any group. P7 and P8 are bookkeeping, worth it only if a later file uses them. E1 is the most substantial suspected error.
- **Z:** nothing new to formalize beyond P16; its value is in the notes E5, E6, E2.

First theorem: **P1/P1'**. Statement: for `n` a finite linearly ordered type, `M ∈ M_n(ℂ)` and `S ⊆ n`, `Λ(M)e_S = Σ_{|T|=|S|}det(M_{T,S})e_T`; corollary, for `D : G →* M_2(ℂ)` with `det D = 1` every matrix entry of `Λ(D(g))` is in the span of `1` and the `D(g)_{ab}`.
The `SU(2)` case alone follows from the definition of `FermionFock.secondQ`. Second: **P6**, by the proof of `gauge_invariant_iff`. Third: **P9**; the work is the contraction with signs, and `gaugeOp_gpeps` cannot be used directly.

## 8. Outcome in Lean

Refuted: the printed claim fails and a corrected statement is proved. Proved: the printed claim holds. Dropped: no Lean file, with the reason.

| Case | Outcome | Lean | Note |
|---|---|---|---|
| P6 | proved, both directions, for each gauge transformation, any group, any lattice and any matter | `Realization/GroupElementMatter.lean`: `gauge_eq_self_iff_matterComponent`, `Configuration.gauge_eq_self_iff` | none needed |
| P7 (matter operators) | proved: `⟨1 ⊗ T⟩ = Σ_G p(G)⟨T⟩_{ψ(G)}` | the same file: `Configuration.expectation_onMatter` | none needed |
| E1 | refuted. On a ring of two vertices with `ℤ₂`, `⟨n⟩_{ψ(G)}` is `0` or `8/5` and `⟨n⟩_Ψ = 4/3` | `Examples/PEPS/MassTermAverage.lean` | `zc17_mass_term_average.tex` |
| E7 | refuted: `⟨ψ†_aψ_b⟩ = iℛ_{ba} + ½δ_{ab}`; the printed identity holds exactly when `⟨ψ†_aψ_b⟩ = ¼δ_{ab}` | `Examples/PEPS/TwoPointFunction.lean` | `zc17_two_point_sign.tex` |
| E2 | refuted for every state with two or more nonzero gauge-invariant layers: `⟨Ψ\|Ψ⟩ < ∏⟨Ψ_i\|Ψ_i⟩`; corrected `\|Ψ(G)\|² = ∏\|Ψ_i(G)\|²` | `Examples/PEPS/LayerNorm.lean` | `ebcz20_layer_norm.tex` |
| E3 | for real `y, z` proved: `α ≥ 0`, the minimum at `(0,0)` or `(π,0)`, the condition for a vanishing energy. For complex `y, z` refuted, and with it the condition of line 1067: `y = 0`, `z² = i` | `Examples/PEPS/BCSAmplitude.lean` | `zbwc15_alpha_positive.tex` |
| E9 | refuted for `N ≥ 3`: `P†QP = e^{-iδ}Q` | `Examples/PEPS/ClockShift.lean` | `ebcz20_clock_shift.tex` |
| E4 | refuted for two or more links and every nontrivial finite group, also with a different function for each link; the corrected form characterizes the operators on the links | `Examples/PEPS/LocalOperatorKernel.lean` | `zc17_local_operator_kernel.tex` |
| E10 | refuted for `e^{iΦ} ≠ ±1`: `M_{r₁r₂} = M_{l₁l₂} = -it`; corrected operator formulas proved | `Examples/PEPS/ElectricKernel.lean` | `ebcz20_electric_kernel.tex` |
| E5 | refuted: invariant for all angles iff `z = 0`, and not for the angle `2π/3` if `z ≠ 0`; with `E_0 = s(n_+ - n_-)` proved for every `T` | `Examples/PEPS/VirtualGaussLaw.lean`, `Realization/FermionPairing.lean` | `ebcz20_virtual_gauss_signs.tex` |
| E6 (i) | the printed bond identity holds for the printed `E_0` and fails for the corrected one, for which the sign is `+` | the same | the same |
| E6 (ii) | proved: with `E_0 = s(n_+ - n_-)` and `s` once in the gauging operator the wave function is gauge invariant, on every finite graph with alternating signs, for every group with a character and every `T`. On the torus, `L ≥ 3`, the invariance for real `y, z ≠ 0` characterizes these signs; the printed ones, and either correction alone, are refuted for `N ≥ 3` and `U(1)` | `Examples/PEPS/GaussianZN.lean`, `Examples/PEPS/GaussianZNSigns.lean` | `ebcz20_virtual_gauss_signs.tex` |
| E6 (iii) | dropped: 32 modes, and E5 decides the case | | |
| E16 | decided with E5: invariance for all angles iff `W` couples only modes of opposite charge, so the c-numbers of the source vanish; no note | `Realization/FermionPairing.lean`: `forall_phase_exp_pairing_eq_self_iff` | none |
| E8 | refuted: with `Θ̃_g†` invariant iff `g² = 1`; with `Θ̃_g` proved for every unitary `g` | `Examples/PEPS/OddVertexGaussLaw.lean` | `zwbc16_odd_vertex_gauss_law.tex` |
| E15 | proved as printed for `SU(N)`, with the missing reason; fails for a subgroup of `U(2)` | `Examples/PEPS/LeftRightSinglets.lean` | `zwbc16_left_right_singlets.tex` |
| E11 (i) | the two printed corrections are the same state for `SU(2)`, and the printed expansion contradicts the printed value `z⁴/2` | `Examples/PEPS/PlaquetteExpansion.lean` | `zwbc16_plaquette_expansion.tex` |
| E11 (ii) | proved on the torus, `L ≥ 3` with a staggering, for `t = x = 0`: `a(z) = 1 + (z⁴/4) Σ_P tr G(P) + O(z⁵)`, uniformly in the field; `⟨W_P⟩ = Re(z⁴)/2 + O(z⁵)` for the normalized state. `⟨W(l × 1)⟩ = (4/3)(3z⁴/8)^l + O(z^{4l+2})` for real `z`, `1 ≤ l < L` (lines 1584–1586) | `Examples/PEPS/RectangleExpectation.lean`, `Examples/PEPS/PlaquetteCoefficient.lean`, `Examples/PEPS/PlaquetteExpectation.lean` | `zwbc16_plaquette_expansion.tex` |
| P1' | proved for every size: `Λ(M)e_S = Σ_{\|T\|=\|S\|} det(M_{T,S}) e_T`, and every linear functional of `Λ(D(g))` is a combination of minors of `D(g)` | `Realization/FermionFockMinors.lean`: `secondQ_basis`, `secondQ_mem_span_minors` | none needed |
| P1 | proved: for `D(g)` of size two and determinant one the span of `1` and `D_{ab}` | the same file: `secondQ_mem_span_coeff` | none needed |
| E12 | dropped: the continuum limit is not a formal statement in the source; that the printed operator is not Hermitian says nothing about it | | |
| E13 | dropped: an index in an asymptotic formula, not used in this library | | |
| E14 | dropped: misprinted matrix entries, visible from the lines around them and not used in this library | | |
| E17 | dropped: "subgroup of dimension 5" is a slip of wording. The gauge invariance for a subgroup is an instance of P6 | | |
| E18 | dropped: an interpretation without a proposition | | |
| 6.4 | dropped, no notes: typographical slips without mathematical consequence. The first factor in Z 816 is corrected in the note of E10, and U 335 is covered by E16 | | |
| P9, P10, Gaussian states | not done here: another branch formalizes the fermionic vertex states, their Gauss law, the contraction of the bonds and the covariance matrices | | |
