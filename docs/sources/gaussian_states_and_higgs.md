# Extraction notes: arXiv:1805.05190v2, arXiv:1702.05492v3

Reading notes on the sources `1805.05190/LGTSU2_U1_prd.tex` (A) and `1702.05492/NJP.tex` (B), made as preparation for the formalization. Line numbers refer to those files. A was read in full; of B, the model (lines 102–235) and the appendices on the Higgs model and the Hamiltonian formulation (from line 777), not the sections on the atomic simulator. Items marked "[not in paper]" are the reader's own; "[checked]" means rederived by hand, "[numerical]" also checked on small matrices. Every claim must be checked against the source before a Lean statement or a paper-gap note relies on it.

## 1. Paper A: elimination of a nonabelian gauge field on an open chain

- **Hamiltonian** (A, `HU`, line 152): `H = ε Σ_n (φ†_n U_n φ_{n+1} + h.c.) + m Σ_n (−1)^n φ†_n φ_n + (g²/2) Σ_{n<N} L_n²`, sites `1..N`, any compact group with a unitary representation.
- **Generators** (A, `eq:commutation_LU_RU`): `[L^a, U] = T^a U`, `[R^a, U] = U T^a`, `[R_a,R_b] = i f R`, `[L_a,L_b] = −i f L`, `R = U^{Adj} L`. The sign of `L` is opposite to 1409.3085. With these relations `U^{Adj}` is the transpose of the matrix `Ad(U)_{ba}` defined by `U T^a U† = T^b Ad(U)_{ba}`; the appendix uses it consistently [checked].
- **Gauss law** (A, `GU`): `G_n = L_n − R_{n−1} − 𝒬_n`, `𝒬_n = Q_n + q_n`, the static charge `q_n` being an operator (`σ/2` on a spin) in the nonabelian case.
- **Transformation** (A, `thetamod`, `tranf`, lines 602–640): `Θ = W_1 W_2 ⋯`, `W_k = exp(i θ_k · Σ_{m>k} 𝒬_m)`, that is the matter at `n` is rotated by `D(g_n) = U_1 ⋯ U_{n−1}`. Group-valued, so stated without the angles `θ`: on wave functions of the links, `Θ` acts at the configuration `(u_1, …, u_{N−1})` by the gauge transformation of the matter with `g_n = u_1 ⋯ u_{n−1}` [not in paper].
- **Transformed operators** [checked]: `Θ φ†_n U_n φ_{n+1} Θ† = φ†_n φ_{n+1}`; `Θ L_n Θ† = L_n − U^{Adj}_{n−1} ⋯ U^{Adj}_1 Σ_{m>n} 𝒬_m`; the Gauss law becomes `L_n = R_{n−1}` for `n > 1`; on physical states `Θ L_n² Θ† = (R_0 + Σ_{m≤n} 𝒬_m)²` (`L1`, `HQT`).
- **Coulomb form** (A, `He`): for `R_0 = 0` and total charge zero, `Σ_n (Σ_{m≤n} 𝒬_m)² = −½ Σ_{n,m} |n−m| 𝒬_n · 𝒬_m` [checked]. On the open chain with `R_0 = 0` the Gauss law at the last site already forces total charge zero.
- **Two static charges of `SU(2)`** (A, lines 347–470): `P_1 = σ_1^z σ_2^z P_z`, `V_1 = (1 − i σ_1^y σ_2^z P_z)/√2`, `P_2 = σ_2^x P_x`, `V_2 = (1 − i σ_2^y P_x)/√2`; `V_1 P_1 V_1† = σ_1^x`, `V_2 P_2 V_2† = −σ_2^z`, and for an even number of fermions the Hamiltonian `V_2 V_1 H_Θ V_1† V_2†` commutes with `σ_1^x`, `σ_2^z` (`HSU2dec`). All terms of `H_1` and `HSU2dec` [checked], the first identity [numerical].

Suspected errors in A.

1. Lines after `ansatz`: on the Dirac sea, an eigenstate of every `P_c` "with the same eigenvalue (either +1 or −1)", the ansatz "becomes the singlet state between static charges for `s_1 = s_2 = −1`". The singlet has `s_2 = −1` and `s_1 = −p`, `p = ±1` the eigenvalue of `P_z`, which is `(−1)^k` for `k` doubly occupied sites. So the statement holds for `k` even and fails for `k` odd, where the singlet has `s_1 = +1` [checked] [numerical, 3 sites, `k = 0..3`]. The numerics of the paper have `N = 40`, `k = 20`, and are not affected.
2. Section "Decoupling the gauge field", last sentence: `L_n = Θ†G_nΘ = 0` should read `Θ G_n Θ†`, with the `Θ` of `H`. A misprint.

## 2. Paper B: the abelian Higgs model

- **Hamiltonian** (B, `eq:my_Hamiltonian`, line 150): `H = (1/2R²) Σ Q_n² − (R²/2) Σ (φ†_n U†_{n,k} φ_{n+k} + h.c.) + (g²/2) Σ E² − (1/2g²) Σ_p (U_p + h.c.)`, integer charges `Q_n` on the vertices, `φ†_n` raising `Q_n`, `U†` raising `E`.
- **Gauss law** (B, `eq:gauss_law`): `G_n = Σ_k (E_{n,k} − E_{n−k,k}) − Q_n`, static charges `q_n` its eigenvalues. `[H, G_n] = 0` [checked].
- **Charge 2 and higher** (B, appendix, lines 830–890): matter in the representation `q > 1`; the phases are quoted from Fradkin and Shenker, not derived.
- **String breaking** (B, lines 222–233): described in words. No bound is stated.
- Unitary gauge: not in B; it is arXiv:1905.00652, `LGTLean/Reduction/ScalarMatterRemoval.lean`.

Suspected error in B: the transfer operator in the appendix has `exp[−a_τ (R²a^{d−2}/2) Σ cos(…)]`; from `e^{−S}` with the printed action the exponent is positive. The Hamiltonian that follows has the right sign [checked]. A misprint.

## 3. Targets

| # | Statement | Status in the source | Library |
|---|---|---|---|
| 1 | `Θ` for a matrix group on an open chain: a gauge-invariant state goes to (state of the matter) ⊗ (constant function on the links), and `H` goes to `HQT` | derived in A | abelian case `Models/Schwinger/GaugeRemoval.lean`; `SU(N)` fermions `Models/YangMills/Fermions.lean` |
| 2 | The Coulomb form `He` | sketched in A | — |
| 3 | **String breaking at every coupling** [not in paper]: `E(q at x, −q at y) ≤ E(0) + q²/R²` on every finite lattice, whatever the distance | only described | method of `Examples/StringTensionUpper.lean` |
| 4 | Decoupling of two static `SU(2)` charges, `HSU2dec` | derived in A | — |

Proof of 3. The operator `S` that lowers `Q_x` by `q` and raises `Q_y` by `q` is a product of powers of the `φ`. It commutes with the hopping and the magnetic terms and with `E`, and sends the sector without static charges to the sector with `q` at `x` and `−q` at `y`. For a unit vector `ψ`, `⟨Sψ, H Sψ⟩ = ⟨ψ, Hψ⟩ + q²/R² + (q/R²) ⟨Q_y − Q_x⟩`. Charge conjugation commutes with `H` and changes the sign of the last term, so it is at most zero for `ψ` or its conjugate. [numerical: ring of four sites, `R ∈ {0.6, 1, 1.5}`, `g ∈ {0.8, 1.5, 3}`; the bound holds and is nearly attained at strong coupling.] With matter in the representation `k`, the same proof covers static charges divisible by `k` only, in agreement with the phases quoted in B. Beside the lower bound of `Examples/StrongCouplingUntruncated.lean` for the theory without matter, this is the difference between confinement and screening as two theorems.
