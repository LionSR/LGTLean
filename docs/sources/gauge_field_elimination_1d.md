# Extraction notes: arXiv:1305.3765v2, arXiv:1707.06434v2, arXiv:1505.04441v3

Reading notes on the sources `Papers/1305.3765/MPSSchwinger.tex` (A), `Papers/1707.06434/SU2_nolinks.tex` (B) and `Papers/1505.04441/SU2.tex` (C) (fetch with `scripts/fetch_papers.py`), made as preparation for the formalization. Line numbers refer to those files. These notes are not verified: items marked "[my check]" or "[not in paper]" are the reader's own derivations, and every claim must be checked against the source before a Lean statement or a paper-gap note relies on it.

Extraction from A = /home/user/lgtlean/Papers/1305.3765/MPSSchwinger.tex, B = /home/user/lgtlean/Papers/1707.06434/SU2_nolinks.tex, C = /home/user/lgtlean/Papers/1505.04441/SU2.tex (the only .tex in that directory; the rest is .eps/.bbl/.sty). Items tagged "[my check]" or "[not in paper]" are mine, not the papers'.

## 1. Paper A (U(1), Schwinger)

- **Fermionic H** (A:243-248, `eq:Hferm`): H = −(i/2a) Σ_n (φ†_n e^{iθ_n} φ_{n+1} − h.c.) + m Σ_n (−1)^n φ†_n φ_n + (a g²/2) Σ_n L_n². No summation ranges printed.
- **Lattice** (A:250-256): open chain, sites n = 0..N−1; θ_n on the link between n and n+1; [θ_n, L_m] = i δ_nm; g L_n = E_n; compact formulation, L_n has integer eigenvalues.
- **Gauss law** (A:257-261, `eq:Gaussferm`): L_n − L_{n−1} = φ†_n φ_n − ½[1 − (−1)^n]. The offset subtracts 1 on odd sites.
- **Rescaling** (A:262-264): W = 2H/(a g²), x = 1/(g²a²), μ = 2m/(g²a).
- **Background field** (A:266): Gauss fixes L_n up to a constant α "which can be added to L_n". No θ-angle or l_0 notation appears.
- **Jordan–Wigner** (A:269-270): φ_n = Π_{k<n}(iσ^z_k) σ^−_n, σ^± = ½(σ^x ± iσ^y).
- **Spin H** (A:272-276, `eq:Hspin`): x Σ_{n=0}^{N−2}[σ⁺_nσ⁻_{n+1} + σ⁻_nσ⁺_{n+1}] + (μ/2) Σ_{n=0}^{N−1}[1 + (−1)^n σ^z_n] + Σ_{n=0}^{N−2}(L_n + α)².
- **Gauss law in spins** (A:277): L_n − L_{n−1} = ½[σ^z_n + (−1)^n].
- **Eliminated H** (A:279-284, `eq:H`): same hopping and mass terms, plus Σ_{n=0}^{N−2}[ℓ + ½ Σ_{k=0}^{n}((−1)^k + σ^z_k)]². So L_n = ℓ + ½Σ_{k≤n}((−1)^k + σ^z_k), with ℓ "the boundary electric field, on the link to the left of site 0" (A:285).
- **Basis and boundary** (A:288-299):
  - Basis |ℓ⟩ ⊗ |i_0…i_{N−1}⟩; ℓ ∈ ℤ is "the only gauge degree of freedom left" and is non-dynamical with OBC.
  - ℓ = 0 is chosen.
  - Zero total charge Σσ^z = 0, even N; imposed numerically by a penalty (A:589-590).
  - Even site in |1⟩ = fermion, odd site in |0⟩ = antifermion (A:293-294).
- **Dimension**: not stated explicitly; 2^N per ℓ is implicit in A:288-291. No residual constraint is discussed; Σσ^z = 0 is a chosen sector.
- **Truncation and exactness**: no link truncation anywhere. The elimination is presented as exact but only asserted, citing Banks et al. and Hamer97 (A:175-177, 271, 277-278). Long-range, non-decaying interaction: A:967.

## 2. Paper B (SU(2), links eliminated)

- **KS Hamiltonian** (B:107-113, `hamiltonian`): H = (1/2a) Σ_{k=1}^{N−1} Σ_{ℓ,ℓ'} (ψ^ℓ†_k U^{ℓℓ'}_k ψ^{ℓ'}_{k+1} + H.c.) + m Σ_{k=1}^{N} Σ_ℓ (−1)^k ψ^ℓ†_k ψ^ℓ_k + (a g²/2) Σ_{k=1}^{N−1} J_k².
- **Link space** (B:116): basis |j ℓ ℓ'⟩; L body-fixed, R space-fixed; J² = ΣL^τL^τ = ΣR^τR^τ with eigenvalue j(j+1), j = 0, ½, 1, ….
- **Gauss law** (B:118-123, `gauss_law`): G^τ_k = L^τ_k − R^τ_{k−1} − Q^τ_k, with G|φ⟩ = 0. No commutators given.
- **Dimensionless form** (B:125-130, `hopping_operator`, `mass_flux_operator`): W = xV + W_0, x = 1/(ag)², μ = 2√x m/g. Strong-coupling vacuum: odd sites doubly occupied, even sites empty, zero flux (B:130-133).
- **Colour-neutral basis (Hamer)** (B:148-155, `gauss_law_reduced_basis`): |n⟩⊗|j⟩⊗|n⟩⊗…, n ∈ {0,1,2}; j_{k+1} = j_k if n_{k+1} ∈ {0,2}, and j_k ± ½ if n_{k+1} = 1.
- **Reduced basis** (B:160-172, `jk_recursion`, `eq:redbasis`): OBC only. Site states {|0⟩, |1_−⟩, |1_+⟩, |2⟩}; ĵ_k = j_0 + Σ_{p=1}^{k} ½(|1_+⟩⟨1_+|_p − |1_−⟩⟨1_−|_p); j_0 is the left-boundary flux.
- **Physical states and dimension** (B:174; appendix B:342-370, `phys_subspace`): for j_0 = 0, physical iff l_{k,+} ≥ l_{k,−} for all k (i.e. all j_k ≥ 0). d_phys = 4^N(1 − Σ_{k=1}^{N} C_k/4^k), C_k Catalan. Hamer's basis has dimension 3^N(2j_max+1)^{N−1} (B:372).
- **Reduced W_0** (B:383-394, `mass_flux_operator_dimless_newbasis`, `eq:nk`, `eq:qk`): μ Σ_{k=1}^{N}(−1)^k n̂_k + Σ_{k=1}^{N−1}(j_0 + Σ_{l≤k} q̂_l)(j_0 + Σ_{l≤k} q̂_l + 1), with n̂ = |1_−⟩⟨1_−| + |1_+⟩⟨1_+| + 2|2⟩⟨2| and q̂ = ½(|1_+⟩⟨1_+| − |1_−⟩⟨1_−|).
- **Reduced hopping** (table B:398-429, `tab:transitions_no_gauge`; operator B:431-449, `hopping_dimless_newbasis`):
  - |0⟩|2⟩ ↔ |1_∓⟩|1_±⟩ and |1_∓⟩|1_±⟩ ↔ |2⟩|0⟩: (−1)^{j_k−j_{k−1}−1/2} √((2j_k+1)/(2j_{k−1}+1)).
  - |1_±⟩|0⟩ ↔ |0⟩|1_±⟩: +1.
  - |2⟩|1_±⟩ ↔ |1_±⟩|2⟩: −1.
  - Operator form uses O_1 = |0⟩⟨1_−|, O_2 = |0⟩⟨1_+|, O_3 = |1_−⟩⟨2|, O_4 = |1_+⟩⟨2| and c^+_k = √((2j_k+2)/(2j_k+1)), c^−_k = −√(2j_k/(2j_k+1)), evaluated at link k−1.
  - Source: Hamer 1982a via Fig. `fig:sc_ex`(c), which is a PDF figure, not in the TeX (B:140). There is no Clebsch–Gordan or 6j derivation of these coefficients in the paper.
- **Isometry to the full basis** (B:533-564, `eq:Vloc`, `mmdag`): M_loc is built from Clebsch–Gordan coefficients with factor 1/√(2(j+q_α)+1). M_loc†M_loc = identity on the physical subspace is proved by CG orthogonality (B:547-562). M = M_loc^{(1)}…M_loc^{(N)}.
- **Truncation** (B:157): keep j ≤ j_max, d_link = 2j_max+1; full-basis link dimensions 5, 14, 30, 55 for j_max = ½, 1, 3/2, 2.
- **Exactness of truncation** (B:98, 199): in the sector j_0 = 0 = j_N, "j_max is upper bounded by N/2 × 1/2", so the treatment is exact once j_max ≥ N/4.
- **Boundary and charges**: no external charges. Numerics use j_0 = 0 and j_N = 0 (B:188). Penalties P_1 (j < 0), P_2 (fermion number = N), P_3 = λ_3(Σq̂)² (B:452-470).

## 3. Paper C (SU(2), links kept)

- **Hamiltonian** (C:61-67, `KogutSusskindHamiltonian`): H = ε Σ_n (ψ†_n U_n ψ_{n+1} + h.c.) + m Σ_n (−1)^n ψ†_n ψ_n + (g²/2) Σ_n J_n², ψ_n = (ψ_{r,n}, ψ_{g,n}). No ranges, no lattice spacing.
- **Gauss law** (C:68-72): G^α_n = L^α_n − R^α_{n−1} − Q^α_n, Q^α_n = ½ψ†_nσ^αψ_n, physical states G^α_n|φ⟩ = q^α_n|φ⟩.
- **Commutators** (C:72): [L^α,L^β] = −iε^{αβγ}L^γ, [R^α,R^β] = +iε^{αβγ}R^γ, [L,R] = 0, [G^α_n,G^β_m] = −iδ_nm ε^{αβγ}G^γ_n, [H,G^α_n] = 0.
- **Truncation** (C:85): Zohar2015 method; "only the trivial and the fundamental representation are kept, resulting in dimension 5 for the links". Matrix elements of the truncated U are [not in paper].
- **Static charges** (C:72 and footnote, 122, 163): they label the sector q^α_n and are not in H. They are created by applying the non-invariant U_n…U_{n+l−1} to the strong-coupling or interacting vacuum, giving q^y = ±½ at n and n+l.
- **Vacuum** (C:74-78): |2⟩|0⟩|0⟩|0⟩|2⟩… (site, link, site, …), odd sites doubly occupied.
- **Jordan–Wigner and spin form** (C:245-277, `jordan_wigner_trafo`): ψ_r = i[Π_{l<n} iσ^z_{r,l} iσ^z_{g,l}]σ^−_{r,n}; ψ_g = −[Π…]σ^z_{r,n}σ^−_{g,n}; (Q^α_n)² = ⅛(1 − σ^z_rσ^z_g) for each α.
- The gauge field is not eliminated; the boundary flux is unspecified.

## 4. Candidate theorems

| # | Statement | Status in paper | Algebraic? | Link space needed |
|---|---|---|---|---|
| 1 | A: for fixed ℓ ∈ ℤ the Gauss-law subspace has basis {0,1}^N, with L_n diagonal = ℓ + ½Σ_{k≤n}((−1)^k + σ^z_k) | asserted (A:277-296) | yes | ℤ-labelled, infinite |
| 2 | A: under that identification W becomes `eq:H` | asserted by citation | yes | infinite |
| 3 | A: JW maps `eq:Hferm` to `eq:Hspin` | asserted (A:269-276) | yes | any |
| 4 | A: H preserves ℓ (A:295-296) and Σσ^z (implicit, A:298, 589) | asserted | yes | infinite |
| 5 | B: colour singlets are labelled exactly by (n_k, j_k) obeying `gauss_law_reduced_basis` | asserted via Hamer (B:140-155) | yes | Peter–Weyl ⊕_j V_j⊗V_j, infinite |
| 6 | B: bijection between those labels and α-strings with all ĵ_k ≥ 0 | asserted (B:162-174) | combinatorial | none |
| 7 | B: d_phys formula, including the identity Σ_l C_l binom(k,2l) 2^{k−2l} = C_{k+1} | proved in appendix; identity quoted (B:362-364) | combinatorial | none |
| 8 | B: M_loc†M_loc = 1 on the physical subspace | proved (B:547-562) | yes | finite per j |
| 9 | B: M†WM equals reduced W_0 + xV | W_0 immediate; V asserted (Hamer) | yes | infinite untruncated |
| 10 | B: j ≤ N/4 in sector j_0 = 0 = j_N, hence truncation exact for j_max ≥ N/4 | asserted (B:199) | combinatorial | compares both |
| 11 | B: Π_j M = M Π̃_j (B:588-628), and S(ρ) = Σ p_j log₂(2j+1) + S(ρ̃) (B:630-689) | diagrammatic sketch plus computation | not purely (entropy) | finite |
| 12 | B: the MPO bond dimension of H grows linearly with j_max | asserted (B:199) | yes | finite |
| 13 | C: the commutators above and the sector decomposition | asserted (C:72) | yes | untruncated, or truncated per Zohar2015 |
| 14 | C: G\|φ_SC⟩ = 0 (C:78); U-string on the vacuum gives charges at n, n+l (C:122) | "easy to check" / asserted | yes | 5-dimensional suffices |
| 15 | C: spin forms of H, Q^α and (Q^α)² | "simple calculation" (C:254-277) | yes | any |
| 16 | The physical subspace (all j_k ≥ 0) is invariant under reduced V | [not in paper]; [my check] holds since c^− = 0 at j = 0 | yes | none |

## 5. Convention differences

- **Site and link indexing**: A has sites 0..N−1 with boundary link "−1" = ℓ; B has sites 1..N, links 1..N−1, boundary j_0, and uses j_N. C gives no ranges, but its vacuum starts with |2⟩, so the first site is odd.
- **Staggered mass**: all use (−1)^n, so the first site has +m in A and −m in B and C. The vacuum fills odd sites in all three.
- **Hopping**: A uses −(i/2a)(φ†e^{iθ}φ − h.c.); B uses (1/2a)(ψ†Uψ + H.c.); C uses ε(…) with no a. A and B are related by φ_n → i^n φ_n [not in paper].
- **Gauss law**: A is a difference of the one flux L with a staggered offset. B and C use L on the outgoing link minus R on the incoming link, with no offset because Q is traceless. C fixes [L,L] with a minus sign; B gives none and names L "body-fixed", C "left".
- **Electric term**: A has (L_n + α)²; B has the Casimir j(j+1); C has (g²/2)J², not rescaled.
- **Sector selection**: A uses Σσ^z = 0; B uses j_N = j_0 plus fermion number N; C uses q^α_n.
- **Occupied state** is σ^z = +1 in A and C (from ψ ∝ σ^−).

## 6. Imprecisions and gaps

- **A, hopping sign and link operator** [my check]: direct JW substitution gives −x(σ⁺_n e^{iθ_n} σ⁻_{n+1} + h.c.). `eq:Hspin` prints +x and no e^{iθ_n} while still containing L_n. The removal of e^{iθ} and the sign change (a unitary) are unstated.
- **A, mass constant** [my check]: m(−1)^n φ†φ gives (μ/2)Σ[(−1)^n + (−1)^nσ^z]; the paper prints "1 +", a constant shift of μN/2 for even N.
- **A, α versus ℓ**: `eq:Hspin` has α, `eq:H` has only the integer ℓ; a non-integer background is not covered by `eq:H`.
- **A, right boundary**: the Gauss law at site N−1 involves L_{N−1}, which is not in H; its status (free link or fixed) is unstated. This decides whether total charge is a constraint or a sector.
- **A, minor**: A:292 "i_m = {0,1} labeling the ±1 eigenstates" conflicts in order with A:293-294, which needs |1⟩ ↔ σ^z = +1. A:253 has θ_n = −a q A (q for g). A:543 has an S_R index typo.
- **B, singular coefficients** [my check]: c^±_k is singular at j_k = −½, so V is undefined on some unphysical states of the 4^N space on which the penalty method works.
- **B, penalty** (B:454): Θ(0) must be 0; unstated.
- **B, summation range** (B:438): Σ_{k=1}^{N} should be N−1.
- **B, charge definition** (B:123): Q has a stray index ℓ'' and a missing ℓ' sum.
- **B, appendix wording**: B:360 swaps 1_+ and 1_− in the Dyck condition; B:353 has "t_{k−1} = C_k" where B:362 has t_k = C_{k+1}.
- **B, ordering of M**: Π M_loc is written in opposite orders at B:544/564 and B:644.
- **B, truncated M_loc**: the output flux j + q_α can exceed j_max in `eq:Vloc`. How truncation acts on V (compression?) is unstated.
- **B, what d_phys counts**: it includes all j_N, i.e. a dangling right half-link (B:535-539). With only links 1..N−1 the true singlet space is the j_N = 0 sector, whose dimension is [not in paper].
- **B, "exactly the square"** (B:174) refers to 4^N = (2^N)², not to d_phys.
- **C, Gauss eigenvalues** [my check]: simultaneous eigenvalues q^α_n of non-commuting G^α_n force q = 0. Sectors with q^y = ±½ need an irrep labelling [not in paper].
- **C, missing data**: no summation ranges or boundary flux; the truncated U (non-unitary) is not written.
