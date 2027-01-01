# Extraction notes: arXiv:1805.05347v2, arXiv:1905.00652v2 (Zohar, Cirac)

Reading notes on the sources `Papers/1805.05347/Fermions.tex` (A) and `Papers/1905.00652/Fermions.tex` (B) (fetch with `scripts/fetch_papers.py`), made as preparation for the formalization. Line numbers refer to those files. These notes are not verified: items marked "[not in paper]" are the reader's own derivations, and every claim must be checked against the source before a Lean statement or a paper-gap note relies on it.

Both files read in full, with Read only. A = `/home/user/lgtlean/Papers/1805.05347/Fermions.tex`, B = `/home/user/lgtlean/Papers/1905.00652/Fermions.tex`. Citations are `file:lines` plus `\label`. "[not in paper]" marks my own checks.

## 1. Setting

**A**
- 2+1d square lattice; other dimensions "analogous" (A:61, 457). G = U(N), SU(N), fundamental (A:78-79).
- Direct for any G with an element represented as −𝟙: U(N), SU(2N), ℤ_{2N} (A:54-55, 471-473, 501-514). SU(2N+1), or no gauge field, needs an auxiliary ℤ₂ link qubit, since no P exists (A:366).
- Matter: N fermion modes ψ_{x,m} per vertex (A:68).
- Link: L_α, R_α and an N×N operator matrix U, commuting across links. `LaRa` (A:69-75): [L_α,U_{nm}]=Σ(T_α)_{mn'}U_{n'n}, [R_α,U_{nm}]=ΣU_{mn'}(T_α)_{n'n}.
- H = H_M+H_E+H_B+H_I `Hdef` (A:88-118):
  - H_M = MΣ(−1)^{|x|}ψ_x†ψ_x `HM`
  - H_E = λ_EΣJ_ℓ², J²=ΣL_α²=ΣR_α²
  - H_B = λ_BΣ_p Tr(U_aU_bU_c†U_d†)+h.c. `HB`
  - H_hor/vert = εΣψ_x†U_ℓψ_y+h.c., x left/down `Hhorvert`
- Gauss `Gauss` (A:123-134): (G_{x,α}−Q_{x,α})|Ψ⟩=0, G=L_h+L_v−R_{h'}−R_{v'}, Q=ψ†T_αψ `Charge`. Which links are h, h' is fixed only by Fig. 1e. U(N) staggered charge declared of "no relevance" (A:135).

**B**
- ℤ^d, any d (B:82). U(1), then U(N) and SU(N), fundamental, one N-component staggered spinor per vertex (B:495).
- Excluded: several species or flavours, non-staggered matter, larger matter representations (B:296, 404, 683). SU(N) has Cartan rank N−1 < N (B:688), so it needs an auxiliary field.
- U(1): [φ,E]=i `phiE`, U=e^{iφ}, [E,U]=U (B:85-97). H_KS (B:101-104). H_int=Σ(ε(x,i)a†(x)U(x,i)a(x+e_i)+h.c.) (B:109-111). D(x)=Σ_i(E(x,i)−E(x−e_i,i)); D|ψ⟩=Q|ψ⟩ `GaussD` (B:119-148), zero static charge.
- Hard-core bosons (B:299-326): n=(σ_z+1)/2, Q=n−s `Qdef` (s=0 even, 1 odd), G=D+s `Gdef`, G|ψ⟩=n|ψ⟩ `GaussG`, H_M=MΣ(−1)^s n.
- Non-abelian (B:443-536):
  - Tr τ_aτ_b=δ/2 `trTT`, τ_0=𝟙/√(2N)
  - [L_a,L_b]=−ifL_c, [R_a,R_b]=ifR_c, [L,R]=0
  - `ULR`: [L_a,U_mn]=(τ_a)_{mm'}U_{m'n}, [R_a,U_mn]=U_{mn'}(τ_a)_{n'n}
  - H_KS=(g²/2)ΣJ²−(1/2g²)Σ(Tr(UUU†U†)+h.c.)
  - Q_a=ψ†τ_aψ, Q_0=√(N/2)(Σ_m n_m/N−s)
  - H_M=MΣ(−1)^s n_m, H_int=Σ(εψ_m†(x)U_mn(x,i)ψ_n(x+e_i)+h.c.)
  - D_a(x)=Σ_i(L_a(x,i)−R_a(x+e_i,i)) [sic], D_a|ψ⟩=Q_a|ψ⟩ `GNA`

## 2. Transformations

**A: fermions to hard-core bosons**
1. Hypothesis per link: P=e^{iπE} with PU+UP=0 `PU`, [P,E]=0 `PE`, [P,L_α]=[P,R_α]=0 (A:143-171). P is the gauge action of the element z ↦ −𝟙 (A:471).
2. Auxiliaries (A:210-220): type I mode χ_x with c_x=χ_x+χ_x†; type II Majoranas α,β,γ,δ per vertex, one per incident link; f_h=(α_h−iγ_h)/2, f_v=(β_v−iδ_v)/2; vacua Ω_I, Ω_II.
3. 𝒰=Π_x𝒰_x, 𝒰_x=V_4V_3V_2V_1 `Ulocdef`, with V_1=(icα)^{E_h}, V_2=(icβ)^{E_v}, V_3=(icγ)^{E_{h'}}, V_4=(icδ)^{E_{v'}} `VVdef` (A:223-236). V_i=P_i^{(1−C_i)/2}, C_i=icζ_i `VVV` (A:523-533). Unitary; [𝒰_x,𝒰_y]=0 because each is fermion-even (A:239).
4. Effects:
   - ψ, L, R unchanged (A:243).
   - V_iUV_i†=C_iU `VUV`; V_icV_i†=P_ic `ctrans`; 𝒰ζ_i𝒰†=P_iζ_i; 𝒰f_rf_r†𝒰†=f_rf_r† (A:536-566).
   - 𝒰U_r𝒰†=iξ_r(1−2f_rf_r†)c_xU_rc_y `Urtrans`, with ξ_h=e^{iπ(E_{x,2}+E_{x,3}+E_{x,4}+E_{y,4})}, ξ_v=e^{iπ(E_{x,3}+E_{x,4})} `sgnfactors` (A:244-255).
5. Type II stays in vacuum; project f f†→1 (A:262). η_m=cψ_m `etadef`; ψ_m†ψ_n=η_m†η_n `psieta` (A:265-273).
6. Auxiliary ℤ₂ (A:380-444, open boundaries):
   - U'=ZU.
   - Constraints: `Gauss`; A_xe^{iπn_x}|Ψ⟩=|Ψ⟩ with A_x=X_hX_vX_{h'}X_{v'} `Gauss2`, `Ax`; Π_{ℓ∈p}Z_ℓ|Ψ⟩=|Ψ⟩ `Gauss3`.
   - P'=X, E'=(1−X)/2.
   - Isometry W:|Ψ⟩↦2^{−N_v/2}Σ_L e^{iπn_L}|Ψ⟩⊗|L⟩ over the loop basis.

**B: matter removal**
1. General scheme (B:198-258): commuting local unitaries u(x) `ucomm` with u^q|q⟩=|0⟩ `udef0`; 𝒰(x)=u(x)^{D(x)} `Uxdef`, 𝒰=Π `Udef`, giving 𝒰|ψ⟩=|0⟩_matter⊗(gauge) `Utrans`. If [Q,u]=−u `udef`, then 𝒰Q𝒰†=Q+D `Qtrans`.
2. Scalar (B:264-292): u=e^{−iθ}; H̃_int=2R_0²Σε cos φ.
3. Hard-core (B:328-400):
   - Redundant constraint G(G−1)|ψ⟩=0 `GG`; projectors P_g(x).
   - H_int^phys=Σ(εP_1(x)σ_+(x)U(x,i)σ_−(x+e_i)P_0(x+e_i)+h.c.) `Hspinphys`.
   - H_M^phys=MΣ(−1)^sG=2MΣ(−1)^{s(x)}E(x,i)+const `HMM`.
   - u=σ_x, 𝒰(x)=σ_x^{G(x)}; 𝒰σ_z𝒰†=(−1)^Gσ_z; `ztrans`; `GGG`; n|ψ̃⟩=0; `spinintrans`.
4. U(1) fermions (B:418-434): a Majorana u breaks `ucomm`, so apply A first; ξ, ξ_p commute with G (asserted).
5. U(N) (B:540-660), after A:
   - E=√(2N)L_0 `Edef`; Λ_{μm}=(T_μ)_{mm}, ΛΛ^T=½.
   - G_m=2Λ_{μm}D_μ+s `Gmdef`, G_m|ψ⟩=n_m|ψ⟩ `Gm`.
   - `UGab`: [G_k(x),U_mn(y,i)]=δ(x,y)δ_{km}U_mn−δ(x,y+e_i)δ_{kn}U_mn.
   - u_m=η_m+η_m†; 𝒰(x)=u_N^{G_N}⋯u_1^{G_1}.
6. SU(odd N) (B:690-747): U'=UZ; Π_i[X(x,i)X(x−e_i,i)]|ψ⟩=(−1)^{Σn_m}|ψ⟩ `Z2`; Λ'_{μm}=δ_{μm}−δ_{Nm}; D_μ|ψ⟩=(n_μ−n_N)|ψ⟩ `Dmus`; G_N=½(1−X(x)(−1)^{D(x)}) `GNs`; G_μ=D_μ+G_N.
7. SU(N), any N (B:752-833): auxiliary U(1), U'=Ue^{iφ}, no dynamics; ⟨φ=0|H_{U(N)}|φ=0⟩=H_{SU(N)}; group-averaged |Ψ⟩ `Psi`. Must be done before bosonization.

## 3. Results

**A**
- H̃_E=H_E; H̃_M=MΣ(−1)^{|x|}η_x†η_x (A:280-283).
- H̃_hor/vert=−iεΣξ_rη_x†U_rη_y+h.c. (A:286-291).
- H̃_B=λ_BΣξ_p Tr(U_aU_bU_c†U_d†)+h.c., ξ_p=e^{iπ(E_a+E_b+E_e+E_f)} `HBtr` (A:294-301).
- Meson: M̃=−i^Lξ_M η_x†U_1⋯U_Lη_y `mestr` (A:310-315).
- Gauss law unchanged with Q̃=η†T_αη `Qtransf` (A:192-195, 304); same group G; local; 90° rotation symmetry broken (A:196).
- "Eliminated" means ψ→η: commuting across sites, η²=0, N per site (A:186-187). Type II factors out.
- Type I is fixed by e^{iπΣη†η}|Ψ̃⟩=e^{iπχ†χ}|Ψ̃⟩ `statphys` (A:356-360, 568-577), derived using the ℤ₂ part of the Gauss law. It is then removed by a local Jordan–Wigner map plus W̃=e^{iπσ^x_{N+1}Σσ^z_m/4} (A:617-645).
- ℤ₂ case: `Gauss2` unchanged; `Gauss3` becomes Y_aY_bZ_cZ_dX_eX_f|Ψ̃⟩=−|Ψ̃⟩ (A:408-410). Periodic boundaries: only the sector n_h=n_v=0 (A:446).

**B**
- U(1) (B:391-400): H_KS+2MΣ(−1)^sE+Σ(εP_1(x)U(x,i)P_0(x+e_i)+h.c.). Matter is fully removed (product state, n=0). No Gauss law remains; the gauge-only constraint G(G−1)=0 `GGG` does. Range extends to neighbouring links. With fermions, ξ and ξ_p are added.
- U(N) (B:664-677): H'_KS+2MΣ(−1)^sE+Σ(εξ(x,i)(−1)^{Σ_{k<m}G_k(x)}P^m_1(x)U_mn(x,i)P^n_0(x+e_i)(−1)^{Σ_{k<n}G_k(x+e_i)}+h.c.).
- The signs (−1)^{ΣG} come from on-site anticommutation of the η_m; ξ comes from A (B:680-681).

## 4. Algebraic inputs

- **A, 𝒰:** only `PU`, P commuting with L, R and other links, link operators commuting across links, and the CAR. Unitarity of U, det U and the group-element basis are not used [not in paper].
- **A, dependence on E:** V_i and ξ depend on E only through P [not in paper]. This matters for SU(2N), where E∝L_0 does not commute with the other L_α while P does. V_i†=V_i needs P²=1.
- **A, `statphys`:** needs the Gauss law restricted to z.
- **A, group dependence:** z↦−𝟙 holds for U(N), for SU(N) only with N even, and for ℤ_{2N}.
- **A, ℤ₂ extension:** Z-basis loop basis, open boundaries, dim 2^{N_v} (A:418).
- **A, spins:** uses fermion-parity evenness (A:621, 645).
- **B, core:** integer-valued commuting G_m with `UGab`; charge spectrum nondegenerate, i.e. one mode per Cartan direction; Gauss law used twice, for `Hspinphys` and for `Utrans`. 𝒰 uses G only through (−1)^G [not in paper].
- **B, U(N):** uses only the left/right maximal-torus action. 2Λ_{μk}L_μ generates the k-th diagonal U(1) and has integer spectrum [not in paper].
- **B, SU(odd):** oddness enters via (−1)^{Nn_N}=1−2n_N (B:730).
- **Truncation and finite groups** [not in paper]:
  - A survives irrep/flux truncation, since `PU` is preserved, and holds for finite G with central z.
  - B's U(N) step needs torus charges; for a finite group G_m is defined only modulo the torus order.
  - B's scalar case needs an infinite charge ladder (B:251).
  - B's auxiliary U(1) step uses |φ=0⟩ and δ(0)^{N_L−N_V} (B:801-809). That is not in a finitely supported flux space and fails algebraically as written. Confirmed non-algebraic; its dual (`⟨{φ=0}|` on finitely supported flux wave functions) is algebraic and formalized (`Reduction/FermionElimination/AuxiliaryU1.lean`).

## 5. Candidate theorems

1. A: `PU`, `PE` exist for U(N), SU(2N), ℤ_{2N} (App. A). Proved by construction; algebraic.
2. A: 𝒰 is unitary and the 𝒰_x commute. Proved; algebraic.
3. A: `VUV`, `ctrans`, invariance of f f†. Proved; algebraic.
4. A: `Urtrans` with `sgnfactors`. Sketched (A:550-551); algebraic.
5. A: H̃ terms, `HBtr`, `mestr`. Sketched or asserted; ξ_p and ξ_M are defined only by figures.
   Formalized from `Urtrans` on each link (`plaquette_transform`, `meson_transform`); the derived
   ξ_p and ξ_M are the links marked in Fig. 2d, 2e (U_L carries no mark in 2e).
6. A: Gauss-law invariance and `statphys`. Short proof; algebraic.
7. A: local spin representation removing c (A:624-642). Computed; algebraic. Formalized for any number of modes per vertex (`LGT.GaugeSystem.etaRep`, `LGT.GaugeSystem.etaAnn_mul_etaRep_eq_str_mul_jwAnn`, `LGT.GaugeSystem.globalConj_fermionicHamiltonian_mul_etaRep_eq`; W̃ as `LGT.FermionElimination.wTilde_mul_eta_of_string`); composed with the matter removal for the one-mode U(1) model (`LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep_matterRemoval`).
8. A: W isometry and W†H'W=H (A:437-443). Loop-counting argument; matrix elements asserted; combinatorial.
9. A: transformed plaquette constraint (A:409). Asserted.
10. B: `Utrans` from `ucomm`, `udef0` and the Gauss law (B:219-232). Proved; algebraic. Formalized generically (`LGT.controlledMatterPerm_apply_of_gaussLaw`) and for hard-core matter (`LGT.FluxMatter.matterRemoval_comp_embedFlux`).
11. B: hard-core `ztrans`, n|ψ̃⟩=0, `spinintrans`, final H. Short proofs or asserted; algebraic. Formalized (ztrans, GGG, n|ψ̃⟩=0, the final Hamiltonian).
12. B: `HMM`. One-line telescoping.
13. B: `Gmdef`, `Gm`, `UGab`. Proved; algebraic.
14. B: U(N) transformed hopping and final H (B:652-677). Asserted ("eventually one obtains").
15. B: SU(odd) G_N, G_μ. Derived; the transformation itself is asserted (B:745).
16. B: SU(N)→U(N) isometry. Heuristic; not algebraic as printed. Formalized in dual form: `LGT.GaugeSystem.evalPhiZero_comp_fermionicHamiltonian`, `evalPhiZero_comp_gauge_inl`, `evalPhiZero_mem_physical`, `u1Extension_globalConj_fermionicHamiltonian`; the normalized isometry ψ ↦ Ψ is replaced by the evaluation at φ = 0 (Local fix, `zc19_auxiliary_u1_average.tex`). The isomorphism of physical spaces needs total charge zero and holds exactly on forests (`LGT.GaugeSystem.injOn_evalPhiZero_physical_iff`, `exists_mem_physical_evalPhiZero_eq`, `Reduction/FermionElimination/AuxiliaryU1Physical.lean`); lines 828–833 are false on lattices with loops (false-source).
17. B: 𝒲 in 1+1d, 𝒲E𝒲†=E−Σ_{y<x}Q(y) (B:184–190). Asserted. Formalized (`LGT.Schwinger.gaugeRemoval`); the direction is inverted and the range should be y≤x, see `zc19_gauge_removal_direction.tex`.

For `ℤ₂` (item 8) the eliminated form is proved with an explicit isometry from the links: `LGT.FluxMatter.fermionicHamiltonian_comp_z2Embed`, `LGT.FluxMatter.mem_range_z2Embed_iff`. The torus of arXiv:2206.08909 (`main.tex`, L.118-256) is `LGT.Z2Fermion.exists_spin_equivalence`; imprecisions there: the sign of the magnetic term (L.250), $\Pi_0$ for $\Pi_{-1}$ (L.237), dropped additive constants.

## 6. Imprecisions

- **B projector placement** [not in paper]: by `UGab`, U(x,i) lowers G(x+e_i), so U·P_0(x+e_i)=P_{−1}(x+e_i)·U. `Hspinphys`, `spinintrans` and the final Hamiltonians (B:336, 386, 399, 631, 673) therefore vanish on, or leave, the constrained space as printed. The consistent form is P_1(x)P_0(x+e_i)·σ_+Uσ_−, both projectors on the left. With that, I verified 𝒰T𝒰†=P_1P_0U⊗|↓⟩⟨↓|⊗|↓⟩⟨↓|.
- **B:257:** 𝒰(D−Q)𝒰†=−Q by `Qtrans`, not 0. The transformed law is Q|ψ̃⟩=0, not "0=0". Confirmed; local fix recorded.
- **B typos:** B:627 "=1" should be 0; B:528 R_a(x+e_i,i) should be R_a(x−e_i,i); B:285 θ(x+e_i)−θ(x+e_i); B:706 "m=1,...,m"; B:826 garbled; B:635 G(x) undefined (presumably Σ_mG_m); index i reused (B:655).
- **B:189:** y<x against the Gauss law's y≤x; boundary convention unstated.
- **B, SU(odd):** N silently becomes the odd rank. Λ' is not `trTT`-normalized. A's `Gauss3` constraint is not mentioned. G_N is ℤ₂-valued, so `UGab` holds only within the constrained space [not in paper].
- **B, auxiliary U(1):** the (SU(N)×U(1))/ℤ_N quotient is ignored. A:475 likewise writes "U(N)=SU(N)×U(1)".
- **A typos:** index garbling in `La` (A:73); P=e^{i2πiL_z} (A:158); ⊕_x should be ⊗_x (A:189); "PU'+U'P'" (A:406); "X operators" should be Z (A:404); 𝓛 vs Λ; H' vs H^aux (A:388). T_0 is normalized with N but exponentiated with 2N (A:479-497). ℤ_{2N}: P=X^{N/2} should be X^N (A:513).
- **A, odd-N U(N)** [not in paper]: the staggered Q_0 gives e^{iπD}=(−1)^{n}(−1)^{Ns}, so `statphys` gets a sublattice sign. The paper dismisses staggering (A:135).
- **A:** H_B in H' is not replaced by U'; it agrees only by `Gauss3`. 𝒰_x∝𝒰^fer_x (A:349-353) is heuristic.
- **A versus B:** A carries an explicit −i in the hopping (A:288); B absorbs it into ξ (B:432, 576). A uses T_α, h/v and Fig. 1e; B uses τ_a, (x,i). B cites ξ for general d, but A defines it only in 2+1d through figures.
