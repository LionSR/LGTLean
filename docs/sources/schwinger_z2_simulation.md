# Extraction notes: Schwinger model, Z₂ theories, quantum simulation (19 papers)

Line numbers refer to `Papers/<id>/*.tex`. **Everything marked "suspected" is a doubt from close reading, not an established error**; the proposition given decides it, once proved or refuted in Lean. Verdict lines `\gapnote{…}` are proposals conditional on that decision. (n) marks doubts for which a small numerical comparison was made before the instruction to leave the decision to Lean; it is not evidence for a note. Items marked "[not in paper]" are the reader's.

**Read.** All papers completely, except: 1702.05492 only the simulator sections (236–760) and the appendix on effective Hamiltonians (1014–1226), as asked; 1911.00003 (review): introduction, background, all of section 4.1–4.2 on tensor networks and all passages with Hamiltonians were read, the analog-simulation sections read once, the section on classical gauge potentials (756–822) and parts of the introduction only skimmed.

**Citations (checked 2026-12-24).** In LGTLean, Lean files or gap notes cite 2206.08909, 1611.00705, 1204.6574, 1208.4299, 1211.2241, 2007.11630 and, for the model and the Higgs part only, 1702.05492; the other twelve are cited nowhere in Lean or in a gap note. None of the 19 is cited in a Lean file or a gap note of TNLean or QICLean. 1611.01458 and 1810.12838 are entries of both `blueprint/library.bib` files without any formalized content. 1702.05492 is treated in `docs/sources/gaussian_states_and_higgs.md` (model and Higgs part, not the simulator). The review arXiv:1503.02312, already formalized in part, repeats much of 1204.6574, 1208.4299 and 1211.2241.

## A. Best targets

| # | Statement | Source | Status (2026-12-24) |
|---|---|---|---|
| T1 | `F`-flavour Schwinger model on an open chain: elimination of the gauge field, Jordan–Wigner form, `SU(F)` symmetry, conservation of each `N_f` | 1611.00705 (53–78, 153–181) | proved: `flavourHamiltonian_comp_speciesEmbed`, `flavourEffectiveHamiltonian_eq_spin`, `commute_flavourGenerator`, `commute_flavourNumber` |
| T2 | Fermionic `Z₂` theory on Gauss states is unitarily a local spin Hamiltonian on the links | 2206.08909 (193–253) | proved on even tori: `Examples/Z2Square/FermionSpinHamiltonian.lean`, `exists_spin_equivalence` |
| T3 | Second-order gauge theory from a Gauss penalty with finite-dimensional links and fermions, with explicit error | 1208.4299 (100–160, supplement 355–400), 1204.6574 (167–202) | proved: `Reduction/GaussPenaltyPlaquettes.lean`, `Examples/PenaltySpin*.lean` |
| T4 | Rayleigh–Schrödinger coefficients of the truncated and the untruncated model agree up to order `(l − n₀)/m` | 1204.6574, supplement 278–303 | proved: `Reduction/TruncatedSeries.lean` |
| T5 | No nonzero product vector obeys the Gauss law and has trivial holonomy | against 2007.11630 | proved: `Models/PureGauge/ProductStates.lean` |
| T6 | For total charge zero, `Σ_k (Σ_{m≤k} Q_m)² = −½ Σ_{n,m} \|n−m\| Q_n Q_m` | 1811.04899 (90–102) | proved, for vector-valued charges and on trees: `treeElectric_apply_eq_coulomb`, `treeElectric_chainTree_eq_coulomb` |
| T7 | Exact matrix product operator for `e^{−δH_z}` with bond `2L_cut + 1` | 1505.00279 (725–777) | open |
| T8 | Free staggered chain: spectrum, ground-state energy, condensate, thermodynamic limit | 1310.4118 (141–175) | done; section 14 |
| T9 | Ground space at the point `λ = 1` of a quantum link model | 1911.00003 (573–580) | done; section 19 |

## B. Effective Hamiltonians and `Reduction/Feshbach*`, `GaussPenalty*`

Exact input available: for `H₀ = λ Σ_n (G_n − q_n)²` and a perturbation `V` all of whose terms shift the generators by `δ` with `Σ δ_n² = c`, `PVP = 0` and the second-order operator is exactly `−(λc)⁻¹ P V² P`; a symmetric diagonal term commuting with the `G_n` is allowed (`FeshbachDiagonal`). Spectral statements in both directions with explicit errors: `exists_hasEigenvalue_secondOrder`, `abs_eigenvalues_sub_eigenvalues_effectiveOn_le`; at fourth order `exists_hasEigenvalue_fourthOrderOn` (needs `PVP = 0`, `PVRVRVP = 0`).

| Paper | `H₀` | `V` | `c` | Exact statement to prove | Extra |
|---|---|---|---|---|---|
| 1204.6574 | `λΣ(G_n − q_n)²`, spin-1 links | `ω Σ_diag (c†d' + h.c.)`, `c = L_−/√2` | 2 | `−(2λ)⁻¹PV²P` = plaquettes + a diagonal gauge-invariant term | `μΣL_z²` commutes with `H₀`; see S1204.1 for `ω` |
| 1208.4299 | `λΣG_n²`, spin-`l` links, two-component fermions | `ΩΣ(L_xL_x' + L_yL_y') + 2βΣL_x + iηΣ(ψ†_nσ_kψ_{n+k} − h.c.)` | 2 for each term | `−(2λ)⁻¹PV²P` = plaquettes + `H_D` + `β²`-, `η²`-terms | mass and `μΣL_z²` diagonal; mixed terms `Ωβ`, `Ωη` vanish by the shifts |
| 1211.2241 | `λΣχ†χ` (ancilla fermions, not a Gauss penalty) | hops `ε(ψ†Wχ + h.c.)` | – (gap `λ`) | `−λ⁻¹PV²P = H_β − (ε²/(√2λ))(…)` | second order on the space without ancillas; Gauss law exact throughout |
| 1407.4995 | – | – | – | none: the gauge symmetry is exact in the model, no penalty | – |
| 1702.05492 | `λΣN(N−1)`, one boson `χ` at each vertex | `ε(χ†_n 𝒰 χ_{n+k} + h.c.)` | – | second order: `E²`-term; fourth order: plaquette | bosonic version of the loop method; Hilbert space infinite unless the number of `χ` is fixed (it is conserved) |

All first four are finite-dimensional as printed (spin links, fermions), so the theorems of the library apply without cutoffs; this is an advantage over the bosonic proposal in 1503.02312, where a sector of fixed atom number was needed.

---

## 1. arXiv:2206.08909 (Irmejs, Bañuls, Cirac), key `ibc22`

**States.** Pure `Z₂` theory with `H = λ_EΣ(2 − P − P†) + λ_BΣ(2 − UUU†U† − h.c.)` (134–168), `U ↦ X`, `P ↦ Z`, Gauss operator `P_uP_rP_d†P_l† = e^{iπQ}`. Fermionic theory `eq:Hf` (173–176) on an even `M × N` torus. After the transformation of [Zohar–Cirac 2018] to hard-core bosons `η` the hops and plaquettes carry signs (196–203) `ξ_h = P_uP_lP_d(x)·P_d(x+e_1)`, `ξ_v = P_lP_d`, `ξ_p = P_{p1}P_{p2}P_{p5}P_{p6}`; edges of `p`: 1 lower, 2 right, 3 upper, 4 left, 5 and 6 the up and left links at the upper left corner. This is the order `torusOrder` of the library. Then `η` is eliminated by the Gauss law with `Π_{±1} = ½(1 ± G)` (207–222), and the hopping and plaquette terms become (231–251)
`H_H = −(ε/2)Σ(−1)^s Y_r(x)Z_d(x+e_1)(1 + Z_uZ_lZ_d(x)·Z_dZ_rZ_u(x+e_1))`, `H_V = −(ε/2)Σ(−1)^s Y_u(x)Z_r(x)(1 + Z_rZ_lZ_d(x)·Z_lZ_rZ_u(x+e_2))`, `H_B = −2λ_BΣ Y_{p1}Y_{p2}X_{p3}X_{p4}Z_{p5}Z_{p6}`.

**The simplification (special question 2).** It uses only this [abstract form not in paper]: let `X, Z` be involutions with `XZ = −ZX` (a link operator and its parity), `G₁, G₂` commuting involutions, each anticommuting with `X` and commuting with `Z`, `Π_g^i = ½(1 + gG_i)`. Then `Π¹_{−1} X = X Π¹_{1}`, hence for `ξ` commuting with everything in sight, `−i(Π¹_{−1}ξXΠ²_{1} − h.c.)` is, up to sign, `XZ·ξ'·(Π¹_1Π²_1 + Π¹_{−1}Π²_{−1})` with `ξ' = ξZ` on the relevant range, and `Π¹_1Π²_1 + Π¹_{−1}Π²_{−1} = ½(1 + G₁G₂)`; the link `Z` cancels in `G₁G₂`, which leaves the six remaining links. So the simplification is one lemma on two commuting involutions, applied twice. The plaquette simplification is only `ZX = iY` on the edges 1 and 2.

**Suspected.**
- **S2206.1, decided: false as printed; corrected** in `ibc22_z2_spin_hamiltonian.tex`, `\gapnote{local-correction}{resolved}`; Lean: `z2Hamiltonian_rect` with `plaquetteTerm` (`Examples/Z2Square/FermionSpinHamiltonian.lean`). Line 250. (n) Printed `H_B = −2λ_BΣYYXXZZ`; proposed `+2λ_BΣYYXXZZ`. Reason: with `ξ_p` as in 203 the term is `−λ_B(ξ_pUUU†U† + h.c.) = −2λ_B(Z₁X₁)(Z₂X₂)X₃X₄Z₅Z₆` and `(ZX)⊗(ZX) = (iY)⊗(iY)`. The sign of a sum over all plaquettes changes the physics unless a unitary removes it, so it is not a convention. Lean: `(Z*X) ⊗ₖ (Z*X) = −(Y ⊗ₖ Y)` for the Pauli matrices (`Matrix.kroneckerMap`, `decide`/`ext; fin_cases; simp`), and then the six-fold product. If the two Hamiltonians are to be shown inequivalent (needed for `false-source`): their spectra on the smallest torus differ; that is a harder statement and not needed.
- Slips, no note: `Π₀Π₀` (237) should be `Π_{−1}Π_{−1}`; `RX_{p3}(2θ)` in the circuit `V_2` (334) should be a rotation about `Z` after the basis change; wire labels of `V_5`; the constant `−M·MN/2` dropped in the mass; the count of `17L` gates (545) is asserted only; caption 487 lists `(1,1,0.2,1)`, the text elsewhere three numbers.

**Proved.** (a) `z2Hop_rect_eq_projectors`. (b) `exists_spin_equivalence`, T2, on even tori. **Not done.** (c) Each circuit identity `V†R V = exp(−iθ·Pauli string)`: easy; belongs in QICLean gates, low value.
**Verdict.** Done; (c) is an implementation detail.

## 2. arXiv:1607.03656 (Zohar, Farace, Reznik, Cirac), key `zfrc16`

The library's key `zfrc16` denotes the long companion arXiv:1607.08121. Same authors and year; a note for this paper would be `zfrc16_letter_…`.
**States.** Stators for the digital simulation of `Z_N`, mainly `Z₂`: link algebra (80–100), `H_E, H_B, H_GM`, Gauss law (109), `U_eq` (129–131), `S_□` (134–137), `Ṽ_B` (139–144), matter (154), sequence of a step (228), `Z₂` implementation (266–335).
**Library.** `Reduction/Digital/{Stator,ZNStator,Plaquette,Magnetic,GaugeMatter*,ZNGaugeMatterStator,FullStep,Trotter*}.lean` contain the exact statements. Nothing new.
**Suspected.**
- **S1607.1** `zfrc16_letter_magnetic_angle.tex`, `\gapnote{local-correction}{open}`. Line 139. Printed `Ṽ_B = exp(−2iλ_Bτ(Q̃ + Q̃†))` with `Ṽ_BS_□ = S_□e^{−iH_Bτ}`; `H_B = λ_BΣ(QQQ†Q† + h.c.)`. Proposed: no factor 2. Reason: `f(Q̃)S = S f(Q_□)` gives the exponent `−iλ_Bτ(Q̃ + Q̃†)`; the 2 is right only when `Q = Q†` is used to write `2Q̃`. Lean: `Matrix.IsStatorEigenpair.exp` applied to `λ_Bτ(Q̃+Q̃†)`, and `N = 3`, `λ_Bτ` generic for the refutation.
- **S1607.2** `zfrc16_letter_plaquette_phase.tex`, `\gapnote{local-correction}{open}`. Lines 266–280. (n) The printed sequence for `𝒰_□` has one factor `Ṽ_z(π/4)` for four links, while the sequence for one link has one each. Doubt: four links need `Ṽ_z(π/4)⁴`, a scalar. Lean: on `Fin 2` control and four `Fin 2` targets, the product of the four controlled gates equals the printed sequence with, respectively without, the factor.
**Verdict.** Nothing.

## 3. arXiv:1611.00705 (Bañuls, Cichy, Cirac, Jansen, Kühn), key `bccjk16`

**States.** `F` flavours on `N` sites, open chain. `hamiltonian` (53ff):
`H = −(i/2a)Σ_{n=0}^{N−2}Σ_f(φ†_{n,f}e^{iθ_n}φ_{n+1,f} − h.c.) + Σ_nΣ_f(m_f(−1)^n + κ_f)φ†_{n,f}φ_{n,f} + (ag²/2)ΣL_n²`,
Gauss law `L_n − L_{n−1} = Σ_f(φ†_{n,f}φ_{n,f} − ½(1 − (−1)^n))`. Dimensionless `W = (2/ag²)H` (64ff), `x = 1/(ag)²`, `μ_f = 2√x m_f/g`, `ν_f = 2√x κ_f/g`.
**The spin Hamiltonian (special question 3), lines 153–171.** `p = nF + f`, `φ_p = ∏_{l<p}(iσ^z_l)σ⁻_p`; in the sector of total charge zero with zero flux at the left end,
`W = −xΣ_p(σ⁺_p(iσ^z_{p+1})⋯(iσ^z_{p+F−1})σ⁻_{p+F} + h.c.) + Σ_nΣ_f(μ_f(−1)^n + ν_f)½(1 + σ^z_{nF+f}) + Σ_{n=0}^{N−2}(Σ_{k≤n}Q_k)²`, `Q_k = Σ_f½(σ^z_{kF+f} + (−1)^k)`.
The charge zero sector is enforced by `λ(Σ_nQ_n)²`; the operator has an exact matrix product form of bond `2F + 3` (168, asserted). Blocks `(N₀, N₁)` and `W = ν₀N₀ + ν₁N₁ + W_aux` (173–181), hence straight-line crossings (193–198).
Note: the elimination of the flux needs only the Gauss law and the value at the left end, not total charge zero; the library's version allows any boundary value.
**Suspected.**
- **S1611a.1, decided: slip in the range, no error in the Hamiltonian.** Line 160; the same in 1611.04791, line 133. Printed `Σ_{p=0}^{NF−1}`; the factor `σ⁻_{p+F}` exists only for `p ≤ (N−1)F − 1`. With this range the printed `spin_hamiltonian_raw` is right, with its sign `−x`, the string `(iσ^z)^{F−1}`, the masses and the flux. Lean (`Models/Schwinger/FlavourSpin.lean`): `flavourEffectiveHamiltonian_eq_spin`, for any number of flavours and any hopping amplitudes, diagonal masses, electric couplings and background charges; the elimination of the gauge field `flavourHamiltonian_comp_speciesEmbed` (`Flavours.lean`) with arbitrary mass and hopping matrices. One sentence in the module docstring, no note.
- Slip: 173 "in the sector of vanishing total charge conserves `N₀` and `N₁`"; it does so in every sector. Lean: `commute_flavourNumber`, `commute_flavourNumber_spin`.
**Proved (T1).** The sign `−x` and the string `(iσ^z)^{F−1}` in the printed form: `i(φ†_pφ_{p+F} − h.c.)` in the convention `φ_p = ∏(iσ^z)σ⁻`. This settles, at `F = 1`, also S2104.1 below.
**Verdict.** T1 done; the flavour symmetry `commute_flavourGenerator` as well. Open: the ground-state energy as the minimum over the blocks, concave and piecewise linear in `ν`, with the crossing points of lines 173–198 (easy); the matrix product form of bond `2F + 3` (168).

## 4. arXiv:1204.6574 (Zohar, Cirac, Reznik), key `zcr12`

**States.** Spin-gauge Hamiltonian `SG` (62–64) `H_l = (g²/2)ΣL_z² − (1/(2g²(l(l+1))²))Σ(L₊L₊L₋L₋ + h.c.)`, comparison with Kogut–Susskind as `l → ∞`; one plaquette with two charges, basis `|m, m−1, 1−m, 1−m⟩`, electric energy `4(m−¾)² + ¾`; atomic parameters (150–165); `H_eff^{(1)}` (167–178) `= λΣ(G_n − q_n)² + μΣL_z² + 2ΩΣ_diag(c†_nd_{n'} + h.c.)`, `c = L₋/√2` on horizontal and correspondingly `d` on vertical links; `H_eff^{(2)} = μΣL_z² + H_B + H_B'` (180–202), `H_B = −(8Ω²/λ)Σ(c†dc†d + h.c.)`, `H_B' = −(2Ω²/λ)Σ_diag(…)`, `α = 2μ/g² = 16Ω²g²/λ`; supplement theorem on truncation (278–303).
**Library.** `Examples/SpinGauge.lean` (`eq:HSG`), `Examples/PenaltyPlaquette*.lean` (bosonic links), `StrongCoupling*`.
**Suspected.**
- **S1204.1, decided: false as printed; corrected** in `zcr12_spin_penalty_coefficients.tex`, `\gapnote{local-correction}{resolved}`. Line 168 against 178. Printed `ΩΣ_diag(L_xL_x' + L_yL_y') = 2ΩΣ_diag(c†d' + h.c.)`. Lean (`Examples/PenaltySpinSpectrum.lean`, `exchange_eq_smul_iff`): the factor is `1`, for nonzero spins of any size. With the first line, `H_B` and `α` are too large by the factor four; with the second they are right. A reading with ordered pairs in the first sum would repair this term but break `2λΣL_zL_z' → λ(G−q)²` in the same line.
- **S1204.2, decided: one order missing; corrected** in the same note. Line 182. At every corner `P V² P` contains `c†c ⊗ dd†` and `cc† ⊗ d†d`; the printed `H_B'` has the first (`cornerDiagonal_eq`, `coe_effective_apply`).
- **S1204.3** clarification: the weak-coupling formula `⟨E₁⟩ = ¾ + (π/g⁴)((π²−4)/2)e^{−π²/(2g²)}`, quoted from the literature, comes from a Gaussian wave function; the text presents it as the behaviour of the exact ground state. The exponent of a true tunnelling correction in `2g²p² + (1−cos θ)/g²` need not be that of the Gaussian ansatz. No Lean target.
- Slip: supplement `a†|l⟩ = |0⟩` should be the zero vector.
**Proved.** The second-order Hamiltonian: spins of any size, possibly different on different links, any matter with a finite charge basis, any finite lattice without loops and parallel links whose plaquettes are determined by opposite corners; the effective Hamiltonian (`coe_effective_apply`) and its error with multiplicity (`abs_eigenvalues_sub_le`). T4 (`Reduction/TruncatedSeries.lean`, `IsSeries.eq_of_agree`): **the Rayleigh–Schrödinger series of the truncated and of the untruncated Hamiltonian agree in every order `n` with `n₀ + n m ≤ l`**, if the two perturbations have equal matrix elements below the cutoff. **Decided: no error, no note.** The hypothesis on the matrix elements is needed when the theorem is applied to spin weights, and the last paragraph of the supplement (lines 333–334) says so: it holds for `l = 1` only.
**Verdict.** Two coefficients corrected, the construction proved. Open: S1204.3 (no target), and the first step from atoms to the exchange (lines 121–173).

## 5. arXiv:1208.4299 (Zohar, Cirac, Reznik), key `zcr12b`

**States.** `ψ = (c, d)`, `Q = ψ†ψ − 1`; `Hpb1` (100–110) `Σ(μL_z² + 2βL_x) + ΩΣ_{⟨i,j⟩}(L_xL_x' + L_yL_y')`; `Hpf1` `iηΣ(ψ†_nσ_kψ_{n+k} − h.c.) + MΣψ†σ_zψ`; `G_n` = sum of the four `L_z` minus `(−1)^nQ_n`; `H_G = λΣG_n²`. Second order: `H_B = −(2Ω²/λ)Σ(L₊L₋L₊L₋ + h.c.)` (139), `H_D = −(iβη/λ)Σ(ψ†_nσ_kψ_{n+k}L_s − h.c.)` (142); sign change on alternate links (148, 156); `α = 2μ/g² = 4l²(l+1)²Ω²g²/λ = 2ηβ√(l(l+1))/λ = M/m` (166). Two-dimensional fermions with `σ_x, σ_y` hopping, two components at each site, no staggering.
**Suspected.**
- **S1208.1, decided: a convention, no note.** Lines 108, 139, 166. With every pair of neighbouring links counted once, `−(2λ)⁻¹PV²P` gives `−(Ω²/(2λ))(L₊L₋L₊L₋ + h.c.)` (`coe_effective_apply`); the printed `−2Ω²/λ` is right if `⟨i,j⟩` counts every pair twice, which the text leaves open.
- **S1208.2, decided: false as printed; corrected** in `zcr12_spin_penalty_coefficients.tex`, `\gapnote{local-correction}{resolved}`. Line 394. Printed `−(4β²/2λ){L₊, L₋}`. Lean: `P(2βL_x)²φ = β²{L₊, L₋}φ` for gauge-invariant `φ`, and no other multiple for `φ ≠ 0` and a nonzero spin (`starProjection_transverse_sq`, `starProjection_transverse_sq_eq_smul_iff`).
**Proved (right as printed).** `H_D = −(β/λ)(L₊X + L₋X†)` with the hop `X`, in `coe_effective_apply`; fermions with any number of modes at every vertex and alternating charges satisfy its hypotheses (`Examples/PenaltySpinFermion.lean`, `isHop_fermionHop`). Not done: the supplement's form with `χ_n = σ_x^{n₁+n₂}ψ_n`.
**Verdict.** One coefficient of the supplement corrected; the gauge–matter coupling from a penalty is proved with an explicit error, for any matter on any finite lattice with plaquettes.

## 6. arXiv:1211.2241 (Zohar, Cirac, Reznik), key `zcr12c` (published 2013; the review of the plan may prefer `zcr13b`)

**States.** `SU(2)` in 1+1 dimensions: link algebra (80–100), `|jmm'⟩`, `Q_a = ½ψ†σ_aψ`, Gauss law `L_n − R_{n−1} = Q_n`, `Hamiltonian` (142), `|vac⟩` with `ψ†ψ = 1 − (−1)^n`; Schwinger bosons with `U = U_LU_R`, factors `(N_L+1)^{−1/2}`, `(N_R+1)^{−1/2}`; ancilla fermions `χ`, `H_χ = λΣχ†χ`, hops `ints` (236); second order `H_f' = −(ε²/(√2λ))Σψ†ψ(N_{R,n−1} + N_{L,n}) + const`, cancelled by a counterterm, and `H_β = (β/√2)Σ(ψ†√(N_L+1)U√(N_R+1)ψ + h.c.)`, `β = −ε²/λ`.
**Library.** `Examples/SU2Prepotential.lean` (`U = U_LU_R`, unitarity on `N_L = N_R`, generator relations), `SU2Half.lean`, `SU2HalfHyperfine.lean`.
**Suspected.**
- **S1211.1, decided: false as printed; corrected** in `zcr12c_flux_bound.tex`, `\gapnote{false-source}{resolved}`. Lines 316–321, 490–496. Printed: the flux never exceeds `j = ½` under `H_β`, so the simulation is exact to all orders. Lean (`Examples/SU2FluxBound.lean`, on `Models/SU2Prepotential/*`): on every finite lattice with three consecutive links between four vertices, alternately empty and doubly occupied, the flux `j = 1` occurs in `H_β^4|vac⟩`, and `H_β^4|vac⟩ ≠ H_KS^4|vac⟩`; the open chain with at least four sites is an instance. Corrected: `H_β^k|vac⟩ = H_KS^k|vac⟩` for `k ≤ 3` on every lattice without loops and parallel links, and for all `k` as long as the flux is at most `½`; `2j ≤ 1 + K + Σ2j'` at every vertex with a static charge of spin at most `K/2`.
- Slip: 96 "three different integer quantum numbers `j, m, m'`"; half-integers occur.
**Open (looks right).** `W_LW_L† = N_L + 1`, `W_R†W_R = N_R + 1`; the second-order Hamiltonian as `−λ⁻¹PV²P` with the ancilla vacuum; the counterterm `γ = ε²/(√2λ)`.
**Verdict.** S1211.1 done. Open: the exact second-order statement by `Feshbach.lean`.

## 7. arXiv:1407.4995 (Kühn, Cirac, Bañuls), key `kcb14`

**States.** `hamiltonian` (59), `gausslaw` (64), truncated cQED links from two bosons `cqed_op` (76) `L⁺ = i a†b/√(l(l+1))`, `L^z = ½(a†a − b†b)`; `Z_d` links `zn_op` (96), Gauss operators `GL_Zn` (109); adiabatic preparation; noise `λx(t)(L⁺ + L⁻)` and the violation of the Gauss law at second order (237–273).
**Library.** `SchwingerBosons.lean`, `Models/Schwinger/*` (`ℤ_M` included).
**Suspected.**
- **S1407.1** `kcb14_boson_gauge_phase.tex`, `\gapnote{local-correction}{open}`. Lines 82–84. Printed `φ_n → e^{iα_n}φ_n`, `b_{n−1} → e^{iα_n}b_{n−1}`, `a_n → e^{−iα_n}a_n`; proposed `b_{n−1} → e^{−iα_n}b_{n−1}`. Reason: in `φ†_{n−1}a†_{n−1}b_{n−1}φ_n` the phases of `b_{n−1}` and `φ_n` must cancel. Lean: conjugation of that monomial by the printed transformation multiplies it by `e^{2iα_n}`; `SchwingerBosons.link` has the invariant form.
- **S1407.2** `kcb14_noise_double_sum.tex`, `\gapnote{local-correction}{open}`. Lines 258–268. Printed: `L̄^±_m|ψ₀⟩` is an eigenstate of `U_n` "with nonzero eigenvalue iff `m = n`". Reason: raising link `m` changes the Gauss law at both ends, sites `m` and `m+1`. Affects a constant, not the scaling. Lean: `G_{m+1}L^±_m = L^±_m(G_{m+1} ∓ 1)`.
- **S1407.3** `kcb14_massless_gap.tex`, `\gapnote{clarification}{open}`. Line 149: "the gap vanishes in the massless case" for `x = 0`. In the sector of the Gauss law and total charge zero, `W = ΣL_n²` has a zero-flux state unique up to the matter configurations with all partial charges zero. Lean: on the physical space of the library's Schwinger model (integer flux, zero boundary flux), `ΣL_n² = 0` has exactly one occupation as solution, and the next value is at least 1. If so, the gap does not vanish; the authors may mean the full space without the Gauss law.
- The sign `+x` in `dimless_hamiltonian` (237) with unspecified Jordan–Wigner convention: see S2104.1.
**Verdict.** Low priority. S1407.3 is easy with `Models/Schwinger/GaussLaw.lean`, `DiracSea.lean`.

## 8. arXiv:1702.05492 (González-Cuadra, Zohar, Cirac), key `gzc17`

**States.** Abelian Higgs model with two bosonic species per link: primitive Hamiltonian (289–300); maps to link variables (305–386); hard-core penalty `λΣN(N−1)` for auxiliary bosons `χ`, one at each vertex; `effective_plaquette` (515–517) `−(5/2)(ε⁴/λ³)(𝒰𝒰𝒰†𝒰† + h.c.)`; second order (542, 1085–1091) `(ε²/λ)(4/(N₀(N₀+2)))ΣE²`; pure gauge theory and coupling constants (555–626); finite `N₀` (627–688); matter (690–713).
**Library.** `Examples/LoopMethod*.lean`: loop method with distinguishable or fermionic ancillas; coefficients there differ because the ancillas do.
**Suspected.**
- **S1702.1** `gzc17_bosonic_enhancement.tex`, `\gapnote{local-correction}{open}`. Lines 515–517, 542, 566, 578, 632, 1085–1091, 1138. If `[χ, χ†] = 1` and there is one `χ` at each vertex, a hop has matrix element `√2` into the doubly occupied vertex, so `Pχ†_nχ_{n+k}χ†_{n+k}χ_nP = 2`. Doubt: the printed `H^{(2)}` seems to use 1; the same factors would alter the fourth-order coefficient. Which value replaces `5/2` is left to Lean. Lean: (i) on two sites, `⟨1,1|V R V|1,1⟩` with `H₀ = λΣN(N−1)`, `V = χ₁†χ₂ + χ₂†χ₁`; (ii) on the 4-cycle with one boson per vertex, the coefficient of the loop in `PVRVRVRVP`, by enumeration of the hop orders; `FeshbachFourth.lean` gives the link with the spectrum. If the authors take `χ` as hard-core at the level of matrix elements, then `N(N−1)` never acts and there is no process at all; so the bosonic reading is the only one that gives an effect. (n) Enumeration of the 24 orders of the hops on the 4-cycle: with all matrix elements equal to 1 the coefficient of `ε⁴/λ³` is `−5/2`, the printed one; with those of bosons it is `−11`.
- Slip: a double `Σ_nΣ_n` near 470.
**Provable.** The bosonic loop method on one plaquette: medium, a variant of `LoopMethod.lean` with interacting identical ancillas.
**Verdict.** Only if the loop method is extended; S1702.1(i) is a five-line check.

## 9. arXiv:2104.08170 (Papaefstathiou, Robaina, Cirac, Bañuls), key `prcb21`

Density of states of the Schwinger model by Chebyshev expansion with matrix product operators. Exact content: `eq: Schwinger lattice` (119), Jordan–Wigner `Φ_n = ∏_{k<n}(iσ^z_k)σ⁻_n` (128), `eq: Schwinger spin` (134–138), matrix product operator of bond 5, symmetric spectrum of the hopping term (`UWU† = −W`).
**S2104.1, decided: the sign for the stated map is `−x`.** With `−(i/2a)(Φ†_ne^{iθ}Φ_{n+1} − h.c.)` and `φ_n = ∏_{l<n}(iσ^z_l)σ⁻_n` the hopping term is `−x(σ⁺σ⁻ + h.c.)`; printed `+x`. Lean: `flavourEffectiveHamiltonian_eq_spin` with one flavour, where the string is empty. The two signs are equivalent by the rotation with `σ^z` on alternate sites, so no result changes and there is no note. 1310.4118 and 1505.00279 cite the transformation without a formula, so either sign may be meant there; 1611.00705 prints `−x`.
**Verdict.** Numerical; nothing but this sign.

## 10. arXiv:2007.11630 (Robaina, Bañuls, Cirac), key `rbc20`

`Z₃` theory in 2+1 dimensions with iPEPS. Exact content: `H = H_E + H_□`, `U|e⟩ = |e−1⟩`, `G(x) = e^{(2πi/3)(E_l + E_d − E_r − E_u)}`, stator identity `eq:stator_id`, projector identity `eq:proj_id`, `∂E/∂g² = (1/g²)⟨H_E − H_□⟩` (Method, appendix). The stator identity is `ZNStator.lean` for `N = 3`; the projector identity `P_q = (1/3)Σ…` looks right (a parenthesis missing).
**S2007.1, decided: false as printed; corrected** in `rbc20_weak_coupling_product_state.tex`, `\gapnote{false-source}{resolved}`. `Energy.tex` line 5, `appendix.tex` lines 38–39. Printed: for `g² → 0` "the ground state is again a product state". The product meant is over the links (the comparison is with zero flux on all links; the dual variables occur only in the next sentence). Lean (`Models/PureGauge/ProductStates.lean`): for every nontrivial group and every finite lattice without loops, no nonzero product over the links obeys the Gauss law, with or without static charges of one dimension, and has trivial holonomy around a plaquette that follows some link once. Without the Gauss law a product state exists.
**Verdict.** T5: done.

## 11. arXiv:1412.0596 (Saito, Bañuls, Cichy, Cirac, Jansen), key `sbccj14`

Thermal states of the Schwinger model, proceedings; numerical. Spin Hamiltonian (128–133), Gauss law `L(n+1) − L(n) = ½[(−1)^{n+1} + σ^z_{n+1}]` (138).
**S1412.1** `sbccj14_boundary_flux.tex`, `\gapnote{local-correction}{open}`. Line 139: "We take `L(0) = 0`". If `L(n)` is the link to the right of site `n`, as the sum `Σ_{n=0}^{N−2}` suggests, the charge of site 0 is then missing from the Gauss law, and `L(n) = ½Σ_{k=1}^n`, against `½Σ_{k=0}^n` in 1505.00279 (168). Proposed `L(−1) = 0`. Lean: with `N = 2`, the occupation "both empty" gives `L(0) = ½(1 + σ_0^z) = 0`, "site 0 occupied" gives 1; `LGT.Schwinger.flux_of_val_eq_zero`.
**Verdict.** Nothing.

## 12. arXiv:1511.00794 (same authors), key `sbccj15`

Continuation; exact form of `e^{−δH_z}` with a flux cutoff (285–305). Clarification only: 296 projects out "states where `l_n ≥ l_cut`", 288 says that the **absolute value** does not **exceed** `l_cut`. Nothing to formalize beyond 1505.00279.

## 13. arXiv:1505.00279 (Bañuls, Cichy, Cirac, Jansen, Saito), key `bccjs15`

Thermal chiral condensate at `m = 0`. `eq:H` (166–168) with boundary flux `ℓ`; purification and Trotter splitting; appendix: expansion of `H_z` (730–736), exact matrix product operator for `e^{−δH_z}` with virtual index the flux `L_n`, `L_n = L_{n−1} + ½((−1)^n + σ_n)`, bond `2L_cut + 1` (740–777).
**Suspected.**
- **S1505.1** `bccjs15_electric_expansion.tex`, `\gapnote{local-correction}{open}`. Line 735. Printed: `H_z = … + ¼Σ_n[(n+1) + 2Σ_{k<l≤n}σ_kσ_l] + Σ_{n even}(1 + 2Σ_{k≤n}σ_k)`; proposed `¼` also before the last sum. Reason: `L_n = ½(s_n + M_n)`, `s_n = Σ_{k≤n}(−1)^k ∈ {1,0}`, `M_n = Σ_{k≤n}σ_k`, so `L_n² = ¼(s_n + 2s_nM_n + M_n²)`. Lean: for `σ : ℕ → ℤ`, `σ_k² = 1`: `4·(½(s_n+M_n))² = (n+1) + 2Σ_{k<l≤n}σ_kσ_l + s_n(1 + 2M_n)` over `ℚ`; refutation at `N = 2`, `σ_0 = 1`: left `L_0² = 1`, printed `¼ + 3`.
- **S1505.2** `bccjs15_purification_beta.tex`, `\gapnote{clarification}{open}`. Lines 712–721: `e^{−βH̃}` with `H̃ = H⊗1 + 1⊗Hᵀ` applied to the vectorized identity is the vectorized `e^{−2βH}`. Either `β/2` is meant, or the vector is the purification of the state at `2β`. Lean: `vec(A X B) = (A ⊗ Bᵀ)vec X` and `exp` of a Kronecker sum (`QICLean.Analysis.Exponential.KroneckerExponential`).
**Verdict.** T7 (easy to medium), belongs with TNLean's matrix product operators.

## 14. arXiv:1310.4118 (Bañuls, Cichy, Cirac, Jansen, Saito), key `bccjs13`

Mass spectrum and condensate; numerical. Exact: free open chain (150–170), `E₀ = μN/2 − Σ_{q=1}^{N/2}√(μ² + 4x²cos²(qπ/(N+1)))`, `eq:freecond`, bulk limit with the elliptic integral `K`.
**S1310.1** `bccjs13_free_condensate_sign.tex`, `\gapnote{local-correction}{resolved}`. Lines 145–146, 156–157. `Σ̂ = (√x/N)Σ_n(−1)^n(1+σ^z_n)/2`, "computed from `dE₀/dμ`", printed `Σ_free = +(√x/N)Σ_qμ/√(…)`; proposed `−`. Reason: `Σ_n(−1)^n(1+σ_n)/2 = ∂H/∂μ − N/2`, and the ground state for `μ > 0` occupies the odd sites. A definition with the opposite overall sign (particle–antiparticle order) may be intended. Lean: `N = 2`, hopping 0, `μ > 0`: the ground state is (empty, occupied), `Σ_n(−1)^n(1+σ_n)/2 = −1 = −N/2`.
**In Lean, more general.** For every Hermitian matrix `h` the lowest energy of `ψ†hψ` is the sum of the negative eigenvalues, the ground space has dimension `2 ^ dim ker h`, and the one-body expectation values are those of the spectral projection (`Realization/FreeFermion.lean`: `isLeast_freeEnergy`, `finrank_groundSpace`, `expect_oneBody_of_ground`). For staggered fermions on every finite bipartite lattice in every fixed background, with the eigenvalues `y_j` of the kinetic term, the energy is `(m Tr β − Σ_j √(m² + y_j²)) / 2` and the condensate `(Tr β − Σ_j m/√(m² + y_j²)) / 2` (`Realization/StaggeredVacuum.lean`: `freeEnergy_eq`, `expect_massSign`). On the open chain of `N` sites the eigenvalues of the hopping term are `2x cos(qπ/(N+1))` in every unitary background, for any number of colours, and for even `N` the printed sums follow, the condensate with the sign `−` (`Examples/OpenStaggeredChain.lean`: `sum_eigenvalues_kinetic`, `freeEnergy_eq`, `expect_massSign`). This decides S1310.1.
**The bulk limit.** `(√x/N)⟨ψ†βψ⟩` differs from `−C` times the printed `eq:freecondbulk` by at most `3C√x/(2N)`, and for `x ≥ (m/g)²` the bulk value differs from `(1/2π)(m/g) log x` by at most `(m/πg)(|log(m/g)| + 3)` (`Examples/OpenChainCondensate.lean`).
**Verdict.** Done except for the bulk limit.

## 15. arXiv:1611.01458 (Bañuls, Cichy, Cirac, Jansen, Kühn, Saito), key `bccjks16`

Two flavours, condensate against position; numerical. Hamiltonian as in 1611.00705. Clarifications: the coordinate `y = 2n/√x` used with `n = 0, 2, 4, …` should be `n/√x`; the conclusion (112) says that the frequency increases with the isospin number and, one sentence later, shows "a linear decrease with the isospin density"; an increase is meant. No target.

## 16. arXiv:1611.04791 (Bañuls, Cichy, Cirac, Jansen, Kühn, Saito; proceedings), key as for paper 15, with a distinguishing topic

Overview of the Schwinger results; numerical. **S1611b.1** line 128: Jordan–Wigner printed with `Σ_{l<n}(iσ^z_l)σ⁻_n`, should be `∏`; no note needed. Line 133: range as in S1611a.1. No target.

## 17. arXiv:1811.04899 (Sala, Shi, Kühn, Bañuls, Demler, Cirac; proceedings), key `sskbdc18`

The key is in use for the long paper (`sskbdc18_static_charge_singlet.tex`); name notes `sskbdc18_pos_…`.
**States.** Kogut–Susskind Hamiltonian on an open chain for `U(1)` and `SU(2)` (66), Gauss law `G_n = L_n − R_{n−1} − Q_n`, `Θ = ∏_k exp(iθ_k·Σ_{m>k}Q_m)`, `H_Θ = Θ H Θ†` with only fermions and `ΣQ_nV_{nm}Q_m`, `V_{nm} = −½|n−m|` (95–103); ansatz `Θ†U_ext|GS⟩|0⟩` (106).
**Library.** `Models/Schwinger/GaugeRemoval.lean` and the `SU(2)` elimination of the long paper; `docs/sources/gauge_field_elimination_1d.md`.
**Suspected.**
- **S1811.1** (the correct form is proved, `treeElectric_chainTree_eq_coulomb`, with the factor `κ`; the note is not written) `sskbdc18_pos_coulomb_constant.tex`, `\gapnote{local-correction}{open}`. Lines 98–102. Printed interaction `−½|n−m|` without coupling; with the electric term `(g²/2)ΣL_n²` it should be `(g²/2)Σ_{n,m}Q_n(−½|n−m|)Q_m`. Lean: T6. Also: the formula needs total charge zero; for total charge `q ≠ 0` a further term appears.
- **S1811.2** clarification, line 69: printed `g = g₀²a`; since the Hamiltonian contains `(g²/2)ΣL_n²` and the continuum model `(ag₀²/2)ΣL_n²`, `g² = g₀²a` is meant.
- **S1811.3** clarification: the Hamiltonian after decoupling the charges is printed `U_extH_ΘU_ext†`; with the ansatz `Θ†U_ext|GS⟩` it is `U_ext†H_ΘU_ext`.
**Verdict.** T6 done (`Models/YangMills/ReducedHamiltonian.lean`, `OpenChain.lean`).

## 18. arXiv:1810.12838 (Bañuls, Cichy, Cirac, Jansen, Kühn), key `bccjk18`

Review of tensor network results. Hamiltonians `eq:schwinger`, `eq:schwinger-multi`, `eq:su2` agree with the originals. Slips: 261 `μ_f = 2√x m/g` for `m_f`; 285–287 index `ℓ''` in `Q^τ` and a sum over `ℓ` only (repeated in 1911.00003). No target.

## 19. arXiv:1911.00003 (Bañuls et al., review), key by the coauthors' house style, e.g. `qtflag19`

**Exact statements in the review.** `eq:schwinger` (110); gauge-invariant tensor networks for quantum link models (278–309); definition of the physical space for any group and its projector as a network of a copy tensor on links and an invariant tensor on vertices (311–358); `SU(2)` quantum link model (393–420); `eq:su2` (466–480); square ice `H = Σ(−f + λf²)` with a product-like ground state at `λ = 1` (573–580); triangular `SU(2)` plaquette in `Γ` matrices (661–685); effective constraint by noise (985–1003).
**Suspected** (all in passages quoted from other papers; check the original before writing a note).
- **S1911.1** `qtflag19_noise_rate.tex`, `\gapnote{local-correction}{open}`. Line 999. With noise `√(2κ)Σξ(t)G`, unit white noise, printed `H_eff = H₀ + H₁ − iκ²ΣG²`; proposed `−iκΣG²`. Reason: dimensions (`κ` a rate), and the average of `exp(−i√(2κ)W_tG)`. Lean: Gaussian characteristic function, `E exp(−i√(2κ)W_t g) = exp(−κtg²)`.
- **S1911.2** line 294: `G^a_xG^b_y = 0` for `x ≠ y`, "the spatial overlap is zero"; the commutator is meant. Refutation: two sites with nonzero charges. Line 292: `λ^a` called structure constants; they are generators. Clarification.
- **S1911.3** lines 410–412: the two forms of `H_free` differ by the outer links `j = 0` and `j = L`. To prove, for one link with two fermions in the four modes: `J_L² + J_R² = (3/2)(1 − n_{L↑}n_{L↓} − n_{R↑}n_{R↓})`, hence `(g₀²/2)(…) = 2g₁²(…)`, `g₁² = (3/8)g₀²`: easy, looks right.
- Slip: 460 "decreases with the isospin number … but decreases with `Lg`".
**To prove (looks right).** `Tr(U₁₂U₂₃U₃₁) ∝ Γ⁰Γ⁰Γ⁰ + ΣεΓ^aΓ^bΓ^c − Σ(Γ⁰Γ^aΓ^a + …)` for `U = Γ⁰ + iΣσ^aΓ^a` (672–680): easy trace identity.
**In Lean, more general.** For any finite family of partial flips with positive weights and `H(λ) = Σ w(−f + λf²)` (`Net/PartialFlip.lean`): at `λ = 1` the ground space consists of the functions constant on the classes connected by flips, so its dimension is the number of classes; the equal-weight superposition of the text (573–580) is unique only within one class. For `λ > 1` the ground space consists of the functions supported on the configurations without a flip, if there are any. For closed flows on any finite lattice with two states on a link, there is at least one ground state at `λ = 1` for every distribution of static charges (`Examples/QuantumLinkFlip.lean`).
**Verdict.** The projector network for a finite group is in the scope of `docs/sources/gauge_invariant_peps.md`.

---

## C. What is open

Theory: T8; T9; T7; the blocks of section 3; the massless gap (S1407.3); the second-order Hamiltonian of 1211.2241; the bosonic loop method with S1702.1.
Undecided, and decidable by short identities (no note yet): S1505.1, S1505.2, S1811.1–3, S1407.1, S1407.2, S1911.1–3, S1412.1, S1607.1, S1607.2.
Numerical or experimental, no target: 1412.0596, 1511.00794, 1611.01458, 1611.04791, 2104.08170, 1810.12838; the preparation and noise parts of 1407.4995; the step from atoms to the exchange in 1204.6574.
