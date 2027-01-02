# Extraction notes: arXiv:2006.10038v2 (A), arXiv:2304.05916 (B)

Reading notes on `Papers/2006.10038/main.tex` (A: Bender, Emonts, Zohar, Cirac, 2020; key `bezc20`) and `Papers/2304.05916/main.tex` (B: Bender, Emonts, Cirac, 2023; key `bec23`). Line numbers refer to these files. Both were read completely. Items marked "[not in paper]" are the reader's. A doubtful formula is "suspected" until the stated proposition is proved or refuted in Lean; what Lean has decided is marked as such.

**Citations (checked 2026-12-24).** Paper A is the source of `Gauge/Lattices/SquareTorusHeight.lean`, `Gauge/Lattices/SquareTorusPoisson.lean`, `Examples/CompactQEDTorus.lean`, `Examples/ThetaModular.lean` and of the notes `bezc20_coulomb_energy.tex`, `bezc20_plaquette_constraint.tex`, `bezc20_theta_modular.tex`. Paper B is not cited in a Lean file or a gap note.

## 1. Paper A: compact QED on the torus in plaquette variables

### 1.1 The model (lines 125–178)

- `L × L` torus, link `(x,i)` from `x` to `x + e_i`, `U = e^{iθ}`.
- `kogutsusskind` (127–131): `H = (g²/2) Σ E² + (1/2g²) Σ_p (2 − U_p − U_p†)`, `U_p = U_{x,1} U_{x+e1,2} U†_{x+e2,1} U†_{x,2}`, `x` the lower left corner. This is the library's `squarePlaquette`.
- `[E,U] = U`, `[θ,E] = i`: `U` raises the flux by one, as in `Models/PureFlux/Defs.lean` with `F = ℤ`, `u = 1`.
- Gauss law (143–146): `Σ_i (E_i(x) − E_i(x−e_i)) = Q(x)`, i.e. `Λ.divergence E = Q`, the library's sign.
- Plaquette variables `L_p, U_p` with the relations of a link (152–159); two loops around the torus `θ_1, L_1, θ_2, L_2`; the winding sector is conserved; the paper takes `L_1 = L_2 = 0` (160–162).
- `Hamiltonianref` (163–172): `H = E_C + g⁻² Σ_p (1 − cos θ_p) + (g²/2) Σ_p Σ_i (L_p − L_{p−e_i} + ε_p − ε_{p−e_i})²`.
- `globalconstraint` (174–176): `∏_p U_p |phys⟩ = |phys⟩`.

### 1.2 The appendix `appformulation` (609–699)

Backward and forward differences `∇⁻_i f(x) = f(x) − f(x−e_i)`, `∇⁺_i f(x) = f(x+e_i) − f(x)`; `Δ = Σ_i ∇⁻_i∇⁺_i`; `curl n = (∇⁻_2 n, −∇⁻_1 n)`; `rot E = ∇⁺_1 E_2 − ∇⁺_2 E_1`.

| Line | Formula | Reading |
|---|---|---|
| 618–621 | `E^L_i = −∇⁺_i φ` | looks right (index `i` missing on `∇` in print) |
| 622–630 | `div E^L = Q`, `−Δφ = Q` | looks right |
| 632–634 | `φ = (1/L) Σ_y Q(y) Σ_{k≠0} e^{2πi k(x−y)/L}/(4 − 2cos − 2cos)` | **error, decided**: prefactor `1/L²` (A1) |
| 641–645 | `E^T_i = ε_ij ∇⁻_j ε` | looks right; it is the field raised by `U_p`: `L_p` enters `E_1(x)` with `+` and `E_2(x)` with `−` |
| 646–651 | `−Δε = rot E` | looks right, sign included (`rot curl = −Δ`, `rot E^L = 0`) |
| 653–657 | solution for `ε` | **error, decided**: prefactor `1/L²` (A1) |
| 659 | `rot` of the string is `+1` above, `−1` below | looks right |
| 660 | `Ẽ_1(k = 0) = d/L` | looks right in the convention `Ẽ(k) = L⁻¹ Σ_x` (line 194); the mean field is `d/L²` |
| 663–671 | `ε_const` | looks right for every `d_2`, `d_2 = 0` included |
| 673–676 | `curl ε_const + (d/L) δ_{x_2,d_2} = d/L²` | looks right (first component; the second is 0) |
| 680–685 | decomposition of `E` | looks right |
| 686–687 | `L(x)`, `L_poly` have integer eigenvalues | looks right in the sense of 1.3; `L(x)` is defined only up to a common integer |
| 690–696 | `H_E = E_C + (g²/2) Σ (…)²` in the sector `L_poly = 0` | looks right |
| 697 | `E_C = (g²/2)(d²/L² + Σ E_i^L)` | **error, decided**: `E_i^L` should be squared (A2) |
| 698–699 | orthogonality of the three parts | looks right |

"Looks right" is the reader's judgement, not a verification: Lean decides. The entries a formalization uses are listed as propositions in section 2.2.

### 1.3 The exact theorem behind the appendix

All integrality is contained in one statement about integer fluxes. The non-integer fields `ε, ε_const, ε_poly, E^L` occur only in the evaluation of the energy, not in the parametrization.

**Theorem 1, proved** (`LGT.SquareTorus.isDivergenceFree_iff`, `heightEquiv`, `sectorEquiv`, `divergence_eq_iff_exists_sector`) **(integer Hodge decomposition of the torus) [not in paper in this form].** For an additive group `X`, the map `(X^P/X) × X × X → {E : E → X | div E = 0}`, `(n, a, b) ↦ curl n + a·(row d_2) + b·(column d_1)`, is an isomorphism, with `a = Σ_{x_2} E_1(x_1,x_2)` for every `x_1` and `b = Σ_{x_1} E_2(x_1,x_2)` for every `x_2`. For an integer `S` with `div S = Q`, `(n,a,b) ↦ S + curl n + …` is a bijection onto the solutions of the Gauss law. `curl n = Σ_p n_p · flow(p)`.
Proof: subtract the loops so that the row and column fluxes vanish, integrate twice; the argument of `torus_exists_eq_mul_of_flat` in additive form, on the dual lattice.

**Theorem 2, proved** (`LGT.CompactQED.hamiltonianKS_comp_sectorInclusion`, `hamiltonianKS_comp_sectorInclusion_poissonSolution`) **(the exact Hamiltonian; all charges and all winding sectors) [charges beyond a pair and sectors `≠ 0` not in paper].** Let `T` be the integer field `S + a·row + b·column`, `m_i` its mean over the `L²` links of direction `i`, `ε` the solution of zero mean of `−Δε = rot T`, `φ` that of `−Δφ = Q`. On the sector `(a,b)`, `E = T + curl n` and
`Σ_e E_e² = L²(m_1² + m_2²) + Σ_e (∇φ)_e² + Σ_p Σ_i (n_p + ε_p − n_{p−e_i} − ε_{p−e_i})²`,
and `U_p` acts by `n ↦ n + δ_p`. Hence the Kogut–Susskind Hamiltonian on that sector is `Hamiltonianref`, with `E_C = (g²/2)(L² m² + Σ E_L²)`. For the paper's string `m = (d/L², 0)`. In a sector `(a,b) ≠ 0` with the string, `m = (d/L² + a/L, b/L)` and `ε` changes; the paper restricts to `(0,0)` and does not say this.

`ε` is rational, so Theorem 2 can be proved over any ordered field, and it needs no Fourier series: existence of the Poisson solution on a connected graph is enough. The formula with `Σ_{k≠0}` is a separate statement.

Corollaries. (i) (proved without the mean, `sum_sq_coulombField_le`; with it by `sum_sq_add_curl`) `Σ E² ≥ L² m² + Σ E_L²` with the static charges, a Coulomb lower bound that is exact in the electric theory. (ii) `Σ_p L_p` does not enter: `H` commutes with `n ↦ n + 1`.

### 1.4 The global constraint is not a constraint on a Hilbert space

`globalconstraint` is an identity for link variables (`∏_p U_p = 1`, every link occurring once in each direction). In plaquette variables it is imposed on functions of `(L_p) ∈ ℤ^P`, and there the shift `n ↦ n + 1` has infinite orbits: the only vector of `ℓ²(ℤ^P)`, and the only finitely supported function, fixed by it is 0. This is why the wave function carries `δ(Σθ_p − 2πN_p)` (207–211). The relations `[L_p, U_{p'}] = δ U_{p'}` and `∏ U_p = 1` are contradictory if both hold on the physical space (commuting `L_p` with `∏U = 1` gives `0 = 1`). So one works on functions of `ℤ^P/ℤ(1,…,1)`: the shifts `U_p` and the differences `L_p − L_{p'}` act there, `L_p` alone does not. Classification: convention (the authors' intended meaning is clear), but the Lean statement must use the quotient or fix `n_{p_0} = 0`.

### 1.5 The variational part (180–320, 440–500, 701–905)

Read completely; doubtful formulas are A3–A9 below, now decided in Lean. The second forms of the sums (`elinfinitesum`, `maginfinitesum` and lines 835–846, 885–891) and the Gram matrix are formalized with their corrections; the gradients of the energy, the second form of `⟨|N_k|²|N_k'|²⟩` (866–870), that of the `sinh` average (894–898, with the phase of `bezc20_half_shift_phase.tex`) and the TDVP equation (497–500) are proved as printed (`Examples/CompactQED{Gradient,DualMoments,EquationsOfMotion}.lean`). The low-`γ` prefactor (after 275) was read without finding a reason for doubt, which is no confirmation.

## 2. Paper A: suspected errors and propositions for Lean

Format: file name and proposed verdict; printed; proposed; reason for doubt; the proposition that decides. The verdict line is conditional: it applies only once Lean has settled the proposition. `P = ZMod L × ZMod L`, `L ≥ 2`; `Λ = LGT.squareTorus L`, whose links are `(x, false)` (direction 1) and `(x, true)` (direction 2), `Gauge/Lattices/SquareTorus.lean`. `Δf(x) = Σ_i (f(x+e_i) + f(x−e_i) − 2f(x))`. `D(k) = 4 − 2cos(2πk₁/L) − 2cos(2πk₂/L)`. `[k·x] = exp(2πi(k₁x₁ + k₂x₂)/L)`, in Lean `ZMod.stdAddChar`.

**Earlier evidence.** Before the instruction to leave the decision to Lean, some items were compared numerically on small lattices. The items concerned are marked (n). This settles nothing and must not be quoted in a note.

### 2.1 Suspected

**Decided in Lean**: A1 and A2 are errors (`docs/paper-gaps/bezc20_coulomb_energy.tex`), A4 is an error (`bezc20_theta_modular.tex`; the corrected relation is proved for every `g`), A3 is a convention (`bezc20_plaquette_constraint.tex`). A5 (`bezc20_poisson_summation_electric.tex`), A6 (`bezc20_half_shift_phase.tex`), A7 (`bezc20_magnetic_second_moment.tex`) and A8 (`bezc20_gram_matrix_sign.tex`) are errors; A9 is an omission of the static part (`bezc20_electric_field_static_part.tex`), while the two printed forms of the field agree. None of the suspicions was unfounded. The entries below are kept as they were written before the decision.

**A1. `bezc20_torus_poisson_prefactor.tex`, `\gapnote{local-correction}{open}`.** Lines 632–634 and 653–657. (n)
- Printed: for `Q : P → ℝ` with `Σ Q = 0`, the solution of `−Δφ = Q` is `φ(x) = (1/L) Σ_y Q(y) Σ_{k≠0} [k·(x−y)]/D(k)`; the same prefactor in the solution of `−Δε = rot E`, `rot E(x) = E_2(x+e_1) − E_2(x) − E_1(x+e_2) + E_1(x)`.
- Proposed: `1/L²` in both.
- Reason: `Σ_k [k·(x−y)] = L² δ_{xy}` on an `L × L` torus. With the unitary transform of line 194, `Q̃(k) = L⁻¹Σ_y …`, one factor `1/L` is hidden in `Q̃`; it was probably lost when `Q̃` was written out. The appendix of paper B (line 920) has the form with `Q̃`.
- Lean: `poisson_torus : (∑ y, Q y = 0) → ∀ x, -Δ (fun x ↦ (1/L^2) * ∑ y, Q y * ∑ k ∈ univ.erase 0, stdAddChar (k·(x−y)) / D k) x = Q x`, over `ℂ`. Refutation of the print: `L = 2`, `Q = δ_{(0,0)} − δ_{(1,0)}`, `x = (0,0)`: the printed `φ` has `−Δφ(x) ≠ Q(x)` (a `decide`/`norm_num` computation with `cos π = −1`). Alternatively: the two prefactors give functions differing by the factor `L ≠ 1`, and `Q ≠ 0`.
- Definitions: `ZMod.stdAddChar`, `AddChar.sum_eq_zero_of_ne_one`-type orthogonality in Mathlib; nothing in LGTLean. `D(k) ≠ 0` for `k ≠ 0` is needed.

**A2. `bezc20_coulomb_energy_square.tex`, `\gapnote{local-correction}{open}`** (may be merged with A1 into `bezc20_coulomb_energy.tex`). Line 697. (n)
- Printed: `E_C = (g²/2)(d²/L² + Σ_{x,i} E_i^L(x))`, `E_i^L(x) = −(φ(x+e_i) − φ(x))`.
- Proposed: `E_C = (g²/2)(d²/L² + Σ_{x,i} E_i^L(x)²)`.
- Reason: `E_C` is what remains of `Σ E²` after the orthogonal decomposition three lines earlier; and the sum of a discrete gradient over a closed lattice vanishes, so the printed Coulomb energy would not depend on `φ`.
- Lean: (i) `∑ x, ∑ i, (φ (x + e i) − φ x) = 0` for every `φ : P → ℝ` (`Finset.sum` shifted by `Equiv.addRight`); (ii) the energy identity P3 below, which contains the squared form; (iii) for the refutation, `L = 2`, `Q` as in A1: `∑ x, ∑ i, E_i^L(x)^2 ≠ 0`.

**A3. `bezc20_plaquette_constraint.tex`, `\gapnote{local-correction}{open}`** (a convention, one page). Lines 152–159 and 174–176.
- Printed: operators `L_p, U_p` for every plaquette with `[L_p, U_{p'}] = δ_{pp'} U_{p'}`, and physical states with `∏_p U_p |phys⟩ = |phys⟩`.
- Proposed: the wave functions are functions of `n ∈ ℤ^P / ℤ(1,…,1)`. On them `U_p` (the shift by `δ_p`) and the differences `L_p − L_{p'}` act, and `∏ U_p = 1` is an identity. `L_p` alone does not act.
- Reason: in the electric basis `ℓ²(ℤ^P)` the product `∏ U_p` is the shift by `(1,…,1)`, whose orbits are infinite. The authors' meaning is clear from the factor `δ(Σθ_p − 2πN_p)` in the wave function (207–211).
- Lean: (i) `f : (P → ℤ) →₀ ℂ`, `(∀ n, f (n + 1) = f n) → f = 0`; the same for `lp (fun _ ↦ ℂ) 2`; (ii) in any nontrivial algebra over `ℚ`, `[L, U] = U` for one `p`, `[L, U_{p'}] = 0` for the others and `∏ U = 1` imply `False`. (i) is short; one of the two is enough for the note.
- Definitions: `Finsupp`, `QuotientAddGroup`; `PureFlux.raise`.

**A4. `bezc20_theta_modular.tex`, `\gapnote{local-correction}{open}`.** Line 272.
- Printed: `θ(z|Ω) = det(−iΩ)^{−1/2} e^{−iπ z·Ω·z} θ(Ω⁻¹z | −Ω⁻¹)`, `θ(z|Ω) = Σ_{N∈ℤ^g} exp(2πi(z·N + ½ N·Ω·N))`.
- Proposed: `e^{−iπ z·Ω⁻¹·z}`.
- Reason: Mathlib states the case `g = 1` with `exp(−πi z²/τ)`.
- Lean: `g = 1`. Mathlib's `jacobiTheta₂_functional_equation (z τ : ℂ) : jacobiTheta₂ z τ = 1/(-I*τ)^(1/2) * cexp (-π*I*z^2/τ) * jacobiTheta₂ (z/τ) (-1/τ)` is the corrected form (in `Mathlib/NumberTheory/ModularForms/JacobiTheta/TwoVariable.lean`). Refutation of the print: some `z, τ` with `Im τ > 0`, `jacobiTheta₂ (z/τ) (−1/τ) ≠ 0` and `z²τ − z²/τ ∉ 2ℤ`. The case `τ = i`, `z` real and small, suffices once the theta value is shown to be nonzero (at `z = 0` it is a sum of positive terms; use continuity). The following formulas of the paper (after 275) do not carry the misprint.

**A5. `bezc20_poisson_summation_electric.tex`, `\gapnote{local-correction}{resolved}`.** Lines 306–312, second form of `elinfinitesum`. (n)
- Printed: `⟨|N_k|²⟩ = (1/2π) γ_k⁻¹ (4 − 2cos(2πk₁/L) − 2cos(2πk₂/L)) − γ_k⁻² ⟨|N_k − ε_k|²⟩'`, with `⟨·⟩'` the average over `ℤ^P/ℤ(1,…,1)` with weight `exp(−π Σ_k |N_k − ε_k|²/γ_k)`.
- Proposed: without the factor `(4 − 2cos − 2cos)`.
- Reason: the first form has no lattice Laplacian in it; that factor belongs to the electric energy, where it stands outside the average (line 301).
- Lean: done for every `L`, all widths `γ_k = γ_{−k} > 0` and every real `ε` (`electric_eq`). The print is wrong at every `k ≠ 0` with `4 − 2cos − 2cos ≠ 1` (`electric_ne_printed`), and for `L ≥ 2` there is one (`exists_symbol_ne_one`).

**A6. `bezc20_half_shift_phase.tex`, `\gapnote{local-correction}{resolved}`.** Lines 315, 811, 842. (n)
- Printed: `½^p_k = (1/2L) e^{−ip·k}`, inserted into `N_k − ε_k − ½^p_k`, with `N_k = L⁻¹ Σ_p e^{ip·k} N_p` (line 194).
- Proposed: `½^p_k = (1/2L) e^{+ip·k}`.
- Reason: it should be the transform of the configuration `½δ_p`, which arises from `(−1)^{N_p} = e^{2πi·½·N_p}`.
- Lean: done at `γ^I = 0`. The corrected form holds for every `ε` (`magnetic_eq`); the printed one fails for every `p ≠ −p` with `ε = −½δ_{−p}` (`exists_magnetic_ne_printed`). For `ε = 0` and `γ^I = 0` the sign is harmless by the reflection `N_p ↦ N_{−p}`.

**A7. `bezc20_magnetic_second_moment.tex`, `\gapnote{local-correction}{resolved}`.** Lines 890–891 (same summation as A5). (n)
- Printed: the second form of `⟨(−1)^{N_p} |N_k|² cosh(π Σ Re N_{k'} b^p_{k'})⟩` has two terms, both with prefactor `−γ_k⁻²`.
- Proposed: a third term `+(1/2πγ_k) ⟨(−1)^{N_p} cosh(…)⟩`.
- Reason: for `b = 0` and without `(−1)^{N_p}` it must reduce to A5, whose term `1/(2πγ_k)` is absent.
- Lean: done at `γ^I = 0` (`magnetic_moment_eq`); there the print fails at `p = 0` for every `L`, `ε` and `k ≠ 0` (`magnetic_moment_ne_printed`). The formula with `cosh` for `γ^I ≠ 0` is not formalized; it needs the complex shift `ε + ½ + ib/2`, which `ManyBody.GaussianSum.IsDualPair.exists_tsum_eq` allows.

**A8. `bezc20_gram_matrix_sign.tex`, `\gapnote{local-correction}{open}`.** Line 903. (n)
- Printed: `(1−r²)(1−r'²) − 4rr' + 2ir(1−r'²) − 2ir'(1−r²)`, `r = γ^I_k/γ^R_k`, `r' = γ^I_{k'}/γ^R_{k'}`.
- Proposed: `+4rr'`.
- Reason: a Gram matrix entry of tangent vectors with complex coefficients is a product `z·conj z'`; the other three terms are those of `z = 1 − r² + 2ir`, `z' = 1 − r'² + 2ir'`.
- Lean: `(1 − r^2 + 2*I*r) * (1 − r'^2 − 2*I*r') = (1−r^2)*(1−r'^2) + 4*r*r' + 2*I*r*(1−r'^2) − 2*I*r'*(1−r^2)` by `ring_nf`, `I^2 = −1`. A sharper decision needs no identification of `z`: for `k = k'` the bracket must be real and `≥ 0`; printed it is `(1−r²)² − 4r²`, negative at `r = 1`. That the prefactor `⟨|N_k|⁴⟩ − ⟨|N_k|²⟩²` is nonnegative is then the only input, but the remaining `δ_{kk'}` term must be added, so this does not alone contradict the print.

**A9. `bezc20_electric_field_static_part.tex`, `\gapnote{clarification}{open}`.** Lines 844–846.
- Printed: `⟨E_{x,1}⟩` equals the transverse part `ε_p − ε_{p−e_2} + …`.
- Proposed: add the static field `E^C_1(x) = E^L_1(x) + d/L²`.
- Reason: the decomposition 680–685 has three parts, and the figure text (558) quotes a nonzero Coulomb field on a link.
- Lean: the first component of P2; nothing separate.

**Without a note** (slips that no formalization meets): `f_1` (228–232) has `e^{+2πiεN}` where the definition suggests `e^{−2πiεN}`; line 342 `ξ̃(z) ≡ ξ(θ/2)`; line 459 lets `U†` raise `m`, line 156 lets `U` raise it; the index `i` missing at 618–621.

**Line 447, `−½ < ε < ½`: true, now proved.** For the solution of mean zero of `−Δε = rot S`, `S` the flux `a(x)` on the links of one row with `0 ≤ a ≤ 1`, not `a = 1` on the whole row (the string of length `d < L` is the case `a ∈ {0,1}`), and every `L`: `LGT.SquareTorus.abs_lt_half_of_string`, and for the Fourier sum `abs_poissonSolution_lt_half` (`Gauge/Lattices/SquareTorusString.lean`). The reflection at the row of the string changes the sign of `ε`, and at a maximum next to the string the equation gives `5M ≤ 3M + 1`. The bound is for one string on one row; charges in several rows are not treated.

### 2.2 Formulas used by the formalization: all proved

P1: `isDivergenceFree_iff`, `curl_add_loopFlux_inj`. P2: `eq_zero_of_divergence_of_rot`, `eq_coulombField_add_curl_add_meanField`. P3: `sum_sq_add_curl`. P4 is not stated separately: the mean field of a string is `coulombEnergy_string`, and an explicit `ε_const` is not needed when `ε` is the zero-mean solution. P5: `coe_sectorEquiv`. P6: `hamiltonianKS_comp_sectorInclusion`.

**P1 (613–616, 159–160).** For an additive commutative group `X` and `E : P × Bool → X`: `(∀ v, Λ.divergence E v = 0) ↔ ∃ n : P → X, ∃ a b : X, E = Σ_p n_p • flow(plaquette p) + a·row + b·column`; `n` is unique up to a constant, `a` and `b` are unique. Uses `LGT.Lattice.divergence`, `squarePlaquette`, `Path.divergence_flow_loop`, `cyclicPrefixProd` (its additive version), `torus_exists_eq_mul_of_flat`.

**P2 (680–685).** For real `E` with `div E = Q`: `E_1(x) = −∇⁺_1φ(x) + ∇⁻_2 ε(x) + m_1`, `E_2(x) = −∇⁺_2φ(x) − ∇⁻_1 ε(x) + m_2`, with `−Δφ = Q`, `−Δε = rot E` and `m_i` the mean of `E_i`. This is the uniqueness statement: a real field with `div = 0`, `rot = 0` and zero means vanishes.

**P3 (690–699).** `Σ E² = L²(m_1² + m_2²) + Σ (∇⁺φ)² + Σ (∇⁻ε)²`.

**P4 (663–676).** `ε_const(x) = (d/L²)(x_2 − d_2)` for `x_2 ≥ d_2` and `d/L − (d_2 − x_2)d/L²` for `x_2 < d_2` (representatives `0 ≤ x_2 < L`) satisfies `∇⁻_2 ε_const + (d/L)δ_{x_2,d_2} = d/L²`.

**P5 (686–687).** The integer coordinates `n` of P1 are `L(x)`, up to a common integer; the non-integer shifts cancel in the differences.

**P6 (163–172).** The Hamiltonian identity: Theorem 2 of section 1.3.

## 3. Paper B: variational Monte Carlo for compact QED with fermions

- `eq:full_hamiltonian` (118–127): `H_E + g_mag Σ(1 − cos θ_p) − t Σ ψ†_{x,α} e^{iθ} ψ_{x+e_i,α} + h.c. + Σ (m(−1)^x + μ_α) ψ†ψ`, on the torus, several flavours. Up to `t ↦ −t`, the constant `g_mag·L²` and the flavour index this is `FluxMatter` with fermions on `squareTorus L`.
- Gauss law (143–155): `G_x = div E − Q_stag`, `G_x|phys⟩ = q_x|phys⟩`.
- Ansatz: `∫Dθ Ψ_G(θ) U_GS(θ)|Ψ_0⟩|θ⟩`, `U_GS = exp(iψ†ξ(θ)ψ)`, `ξ(θ) = V(θ) ξ̃ V(θ)†`, `h_GM(θ) = VΛV†` (266–290).

### 3.1 Exact statements

| Statement | Paper | Lean |
|---|---|---|
| The Hamiltonian with several flavours | 118–127 | `LGT.CompactQED.fermionHamiltonian`, on every lattice (`Models/FluxMatter/CompactQEDFlavours.lean`) |
| Elimination of the Gauss law for given static charges: the fluxes of the links outside a spanning tree remain | not in the paper; the ansatz satisfies the law instead | proved: `LGT.SpeciesMatter.hamiltonian_comp_closedEmbed`, `mem_range_closedEmbed_iff` (`Models/FluxMatter/ClosedFluxElimination.lean`), `LGT.CompactQED.fermionHamiltonian_comp_closedEmbed` |
| Isospin conservation | 678 | proved: `LGT.CompactQED.commute_flavourGenerator` (every matrix on the flavours that commutes with the mass and chemical potentials), `commute_flavourNumber` |
| Gauge covariance of the ansatz | asserted (290) | the algebraic step, with the covariance of `ξ(θ)` as hypothesis: `LGT.FermionFock.secondQ_gauge` (`Realization/FermionVariation.lean`) |
| On a bipartite lattice the eigenvectors of `h_GM(θ)` form pairs `±λ`, `w_± = (w_e ± w_o)/√2` | asserted (301–309) | proved: `LGT.PairRotation.mulVec_sign_mulVec`, `sum_sign_mul_norm_sq` |
| The electric energy of the ansatz is the sum of `gg` and `ff`; the cross term vanishes for real `α`, `β` | derived (380–430, 750–796) | proved: `LGT.FermionFock.norm_deriv_sq`, `integral_electric`; `∫⟨Ψ,−Ψ''⟩ = ∫‖Ψ'‖²` over a period: `LGT.integral_inner_neg_deriv_two` |
| `f = V(α − e^{iξ̃} α e^{−iξ̃})V†`, `α = −iV†∂V`, and `α_{kl}` for `λ_k ≠ λ_l` | derived (433–446, 765–784) | proved, with a differentiable `V` as hypothesis: `hasDerivAt_secondQ_conj`, `generator_conj`, `connection_apply` |
| `⟨(ψ†fψ)²⟩ = Tr((1−Γ)f)² + Tr((1−Γ)fΓf)` | stated (455–462) | proved: `expect_oneBody_mul_oneBody_filled` |
| Heisenberg model at second order for `N_f = 2` | asserted (321–323, 838–845) | the effective Hamiltonian of second order in general: `Net/Feshbach/SecondOrder.lean`; for this model the coefficient `8 t²/g²` and an error per site: `Models/FluxMatter/FlavourExchange.lean`, `LGT.FluxMatter.exists_unitary_heisenberg`, on the torus `exists_unitary_heisenberg_hypercubic`; with finitely many fluxes `LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_sub_heisenberg_mul_le` |

"Its eigenstates are gauge-invariant" (287) means covariant: `V(θ^g) = gV(θ)` up to phases and up to a rotation in degenerate eigenspaces. `ξ̃` is not diagonal (it mixes `w_{k+}` and `w_{k−}`), so covariance of `ξ(θ)` also needs the relative phase of `w_{k±}`, fixed by the form `(w_e ± w_o)/√2`, and nondegenerate `|λ_k|`, which holds almost everywhere only. A formal statement would take the covariance as hypothesis, or define `ξ = f(h)` and `ξ = i·sign·f(h)` through the functional calculus, for which covariance is immediate [not in paper].

### 3.2 Suspected errors

All entries but the last are decided.

| Line | Printed | Proposed | Why doubtful | Lean-ready proposition | Proposed note |
|---|---|---|---|---|---|
| 150 | `Q_x = Σ_α(ψ†ψ − ½(1 + (−1)^x))` | `½(1 − (−1)^x)` | the state `\|D⟩` with the odd sites filled and without flux is said to have no static charges (259–264) | **confirmed**: `LGT.CompactQED.gaussOp_oddFilling`, `gaussOp_oddFilling_ne_zero_of_printed` (`Models/FluxMatter/CompactQEDFlavours.lean`), on every lattice, for any number of flavours | `bec23_staggered_charge.tex`, local-correction |
| 678, 690–694 | `μ_1N_1 + μ_2N_2 = ½μ_+N − ½μ_−ΔN` | `+½μ_−ΔN` | stated definitions `ΔN = N_1 − N_2`, `μ_± = μ_1 ± μ_2` | **confirmed**: `LGT.CompactQED.chemical_two_flavours`, `chemical_printed_iff` (the printed form holds only for `μ_1 = μ_2`). By the exchange of the flavours the printed energies are those of `−ΔN` | `bec23_isospin_sign.tex`, local-correction |
| 212 | Villain: `e^{γ(1−cos θ)} → Σ_N e^{−γ(θ−2πN)²/2}` | `e^{−γ(1−cos θ)}` | left side grows, right side is bounded as `γ → ∞` | **confirmed**: the corrected statement holds uniformly in `θ`, `LGT.tendstoUniformly_exp_cos_sub_villainWeight`; the printed one fails at every `θ ∉ 2πℤ`, `tendsto_exp_cos_printed`, `tendsto_villainWeight_zero` (`Examples/VillainApproximation.lean`) | `bec23_villain_sign.tex`, local-correction |
| 268 (and 286) | `U_GS = exp(½ i ψ†ξψ)` | no `½` | the appendix (750–760) and `f` (424–430) rotate by `e^{iξ}`; `ξ̃ = −(π/4)σ_y` is the full rotation only without `½` | **confirmed**: `LGT.PairRotation.rotation_one_mulVec_oddMode`, `rotation_half_mulVec_not_eigenvector` (`Examples/CompactQEDPairRotation.lean`) | `bec23_pair_rotation.tex`, local-correction |
| 274, 483 | `H_GM = ψ†h_GMψ`; later `⟨H_GM⟩ = −t∫ψ†h_GMψ` | one convention | the choice decides which eigenvectors are filled (314–316, 808–815) | **confirmed**: the printed angle fills `w_+`, the ground state of `−tψ†hψ` and not of `ψ†hψ`; the text says `w_−`. `rotation_one_mulVec_oddMode`, `rotation_neg_one_mulVec_oddMode`, `pair_energy` | `bec23_pair_rotation.tex` |
| 821–822 | `½(1 − σ_x) → ½(1 + σ_z)`; "weak to strong coupling" | direction reversed (`ξ_i = 0` is `\|D⟩`) | `\|D⟩` is the strong-coupling state by 259–264 | the matrices are **right** for the printed angle (`rotation_one_conj`); the direction is reversed (`rotation_zero`, `rotation_mulVec_oddMode`) | `bec23_pair_rotation.tex` |
| 885–900 | exchange terms summed over all `x, y` | over `x ≠ y`, with the additional `−2Σ_x⟨S^z_x⟩\|f_{12,xx}\|²` | `x = y` belongs to both cases of 885–886 | **confirmed**: `LGT.FermionFock.expect_oneBody_mul_self_spin`, `printed_sub_expect_one`, `exists_printed_ne` (`Realization/FermionExchange.lean`) | `bec23_heisenberg_exchange.tex`, local-correction |
| 920 | `4 − 2cos k_x − 2cos k_x` | second `k_y` | Laplacian on the square lattice | as in A1 | not needed |

Slips: 131 "clockwise" for a counterclockwise formula; 802 `ψ_x` for `ψ_x†`. Line 762 ("the derivative of `f` … vanishes"): `∂²U_F = (i ψ†f'ψ − (ψ†fψ)²)U_F`, and `f'` need not vanish at a given `θ`, but its term is imaginary and together with the cross term it is the derivative of a periodic function; the energy does not contain it (`norm_deriv_sq` uses no assumption on `f'`). No note.

## 4. Candidate theorems

| # | Statement | Status |
|---|---|---|
| 1 | Theorem 1: divergence-free fluxes on the torus are `curl n` plus two loops, `n` unique up to a constant, for any additive group | proved: `isDivergenceFree_iff`, `heightEquiv` |
| 2 | The solutions of the Gauss law for static `Q` are parametrized, sector by sector, by `ℤ^P/ℤ`; `U_p` is a shift | proved: `sectorEquiv`, `range_sectorInclusion`, `raise_comp_sectorInclusion` |
| 3 | Theorem 2: `H_KS` on each sector is `Hamiltonianref` | proved: `hamiltonianKS_comp_sectorInclusion` |
| 4 | Fourier solution of the Poisson equation with `1/L²` | proved: `poissonSolution`, `neg_laplacian_smul_fourierSum_iff` |
| 5 | Coulomb bound `Σ E² ≥ Σ E_L²` for `div E = Q` | proved: `sum_sq_coulombField_le` |
| 6 | The same on any finite cell complex: `H¹` in place of the windings [not in paper] | open |
| 7 | The magnetic basis: the Fourier transform is unitary from `ℓ²(ℤ^P/ℤ(1,…,1))` onto the square-integrable functions of the plaquette angles with `Σ_pθ_p = 0`; `U_p` becomes multiplication by `e^{iθ_p}` and `L_p − L_{p'}` a differential operator (lines 152–178, 207–211; used in the paper without a statement) | done: `Realization/MagneticBasis.lean` for every free group of fluxes of finite rank, `Examples/CompactQEDMagneticBasis.lean` for the torus; for `ℤ_N` and any incidence matrix `Reduction/FluxDuality.lean` |
| 8 | Poisson summation for a positive definite quadratic form on `ℤ^g` with a complex shift, and its first two moments; decides A4 for every `g`, A5, A6 and A7 | the summation formula is done for every `g` and every complex symmetric matrix with positive definite real part (`Net/PoissonSummation.lean`), which gives the corrected form of A4; the first two moments in `Net/PoissonMoments.lean`, the lattice of sum zero and its dual in `Net/ZeroSumLattice.lean`, and A5–A7 in `Examples/PeriodicGaussianSums.lean` are done |

## 5. Verdict

Paper A is worth formalizing: first **Theorem 1 with Theorem 2 as its corollary**, on `squareTorus L`, for arbitrary static charges and all winding sectors, on finitely supported functions of `(ℤ^P/ℤ) × ℤ × ℤ`. Order: P1 (no analysis, any group `X`), then P2–P4 with an abstract Poisson solution, then P6. The magnetic basis (7) is done (`Realization/MagneticBasis.lean`, `Examples/CompactQEDMagneticBasis.lean`). For the gap notes: A1 and A2 first (they stand in the statement of the Hamiltonian), A3 as the convention of the quotient, A4 because Mathlib already contains the corrected case `g = 1`. A5–A9 concern only the variational calculation; they are decided in `Examples/CompactQED{Gaussian,Magnetic,HalfShift,Gram,Field}.lean`. Of paper B the Hamiltonian, the elimination of the Gauss law, the flavour symmetry and the energy formulas of the ansatz are formalized (3.1); the numerical results are not a target.
