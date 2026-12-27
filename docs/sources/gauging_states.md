# Extraction notes: arXiv:1407.1025v2, arXiv:2209.07355v2

Reading notes on the sources `Papers/1407.1025/gauge_manualbib.tex` (A) and `Papers/2209.07355/GaugingMPOsymmetries.tex` (B) (fetch with `scripts/fetch_papers.py`), made as preparation for the formalization. Line numbers refer to those files. These notes are not verified: items marked "[not in paper]" are the reader's own derivations, and every claim must be checked against the source before a Lean statement or a paper-gap note relies on it.

Extraction from A = /home/user/lgtlean/Papers/1407.1025/gauge_manualbib.tex and B = /home/user/lgtlean/Papers/2209.07355/GaugingMPOsymmetries.tex. A's content is lines 90–285 plus the supplement at 1267–1275 (the rest is bibliography); A has no theorem environments, so every "claim" below is inline prose. Items marked [not in paper] are my own checks.

## 1. A — Setting
- **Graph** (A:98): a graph Λ, matter on vertices with H_v, oriented edges. E_v^+ is the set of outgoing edges, E_v^- incoming; edge e points from v_{e+} to v_{e-}.
- **Matter symmetry** (A:100–101): G "finite or compact"; U_v a unitary representation on H_v; U_Λ(g)=⊗_v U_v(g); input state has U_Λ(g)ψ=ψ.
- **Gauge field** (A:101–104): H_e=ℂ[G] (footnote: L²(G) for Lie groups), basis |g⟩, with L_e(h)|g⟩=|hg⟩ and R_e(h)|g⟩=|gh⁻¹⟩.
- **Local gauge transformation at v** (A:105): U_v(g) ⊗_{e∈E_v^+} R_e(g) ⊗_{e'∈E_v^-} L_{e'}(g), i.e. R on edges whose tail is v, L on edges whose head is v.
- **Gauss projector** (A:105–109): P_v = ∫dg_v of the above (Haar measure). [P_v,P_{v'}]=0 because [L_e,R_e]=0; P_Γ=∏_{v∈Γ}P_v; P=P_Λ projects onto H^phys.
- **Gauging map** (A:111–115, `eq:gauging`): G|ψ⟩ = P(|ψ⟩⊗_e|1⟩_e) = ∏_v∫dg_v U_v(g_v)|ψ⟩ ⊗_e |g_{v_{e-}} g_{v_{e+}}⁻¹⟩_e.
- **Normalization**: never stated. Neither ∫dg=1 nor the norm of |g⟩ is fixed; χ^reg(g)=δ(g−1) (A:227) suggests a delta-normalized basis.

## 2. A — Claims about the gauging map
- **Image is gauge invariant**: G maps into H^phys by construction (A:111).
- **G U(g) = G** (A:116): one-line argument via g_v→g_v g; hypothesis "every edge is connecting two vertices" (footnote: dangling edges give a rough boundary).
- **G†G = ∫dg U_Λ(g)**, the projector onto the trivial representation (A:116): "one can in fact check", no proof.
- **Non-symmetric states**: states in a non-trivial representation are annihilated (A:116), as a consequence of the previous item.
- **Injectivity on symmetric states**: not stated as such; only "G†Gψ=ψ" for symmetric ψ (A:118).
- **Operator gauging** (A:118–128): for Γ "containing both vertices of all of its edges, but not necessarily all edges of its vertices",
  - 𝒫_Γ[O] = ∫∏_{v∈Γ}dg_v W O W†, with W=∏_{v∈Γ}U_v(g_v)∏_{e∈Γ}L_e(g_{v_{e-}})R_e(g_{v_{e+}});
  - 𝒢_Γ[O] = 𝒫_Γ[O ⊗_{e∈Γ}|1⟩⟨1|_e].
- **Asserted properties of 𝒫_Γ, 𝒢_Γ** ("note", "one can check", "easy to show"):
  - [𝒫_Γ[O],P_v]=0 for all v∈Λ, and 𝒫_Γ[1]=1 (A:125);
  - 𝒢_Γ[O] is diagonal on the gauge field, and 𝒢_Γ[O]⊗|1⟩ = ⊗|1⟩ ⊗ ∫dg U_Γ(g)OU_Γ(g)† (A:129–132);
  - G O|ψ⟩ = 𝒢_Γ[O] G|ψ⟩ when [O,U_Γ(g)]=0 for all g (A:133);
  - same support as O plus the edges of Γ (A:133);
  - inverse on symmetric operators: tr_g[𝒢_Γ[O]⊗|1⟩⟨1|] = ∫dg U_Γ O U_Γ† = O (A:133–137).
- **G O G† rejected** as the operator map because it is non-local (A:118).
- **Zero coupling** (A:139): the gauged state has no magnetic flux and "produces equivalent expectation values as the original theory" (asserted).
- **Filtering** (A:139–143, `eq:filter`): Ψ→∏_e exp(−βℰ_e²/2)Ψ; ℰ_e is not defined in general.
- **Ungauging** (A:143): set β=0 and project the links onto |1⟩ to get ∫dg U_Λ(g)ψ = ψ for symmetric ψ ("easy to check").
- **Gauged parent Hamiltonian** (A:191–228): see section 3.
- **Minimal coupling** (A:237–241): for O=Σ_i O^i_{v−}O^{i†}_{v+} with U(g)O^iU(g)†=φ^{ji}(g)O^j, 𝒢_Γ[O]=Σ_{jk}O^j_{v−}Φ^{jk}_e O^{k†}_{v+}, Φ^{jk}=∫dg φ^{jk}(g)|g⟩⟨g|. Wilson lines along paths, with path independence on flux-free states, are asserted.
- **Not claimed anywhere**: a general disentangling unitary (only ℤ₂ CNOT, A:261); any gap statement; a ground-space dimension for the gauged Hamiltonian (only a citation in the supplement, A:1273).

## 3. A — PEPS part
- **Tensors** (A:147–150, `eq:tensor`): A_v maps ⊗_{e∈E_v^-}𝕍_e → H_v ⊗_{e'∈E_v^+}𝕍_{e'}, with 𝕍_e=ℂ^{D_e}.
- **Injectivity** (A:151): "there exists a finite region Γ⊂Λ" with the boundary-to-bulk map injective. The supplement (A:1271) instead uses a partition of Λ into compact sets with each A_Γ injective (left inverse A_Γ^{(−1)}A_Γ=1).
- **Virtual symmetry** (A:151–155, `eq:intertwiner`): cited from Ref. 1367-2630-12-2-025010 — a symmetric injective PEPS has (projective) representations V_e with A_v[⊗_{e'∈E_v^-}V_{e'}(g)] = U_v(g)[⊗_{e∈E_v^+}V_e(g)]A_v. They can be made unitary for compact G.
  - The fundamental theorem enters only here. The gauging argument itself takes `eq:intertwiner` as hypothesis (A:173).
- **Projector as a tensor network** (A:163–170): virtual spaces 𝕍'_e=ℂ[G];
  - X_v=∫dg U_v(g)⊗_{out}|g)⊗_{in}(g|;
  - X_e=∫dg₋dg₊ L_e(g₋)R_e(g₊)⊗|g₋)(g₊|.
- **Gauged tensors** (A:173–180), bonds 𝕎_e=𝕍_e⊗𝕍'_e:
  - B_v=∫dg U_v(g)A_v⊗_{out}|g)⊗_{in}(g|;
  - B_e=∫dg₊dg₋ |g₋g₊⁻¹⟩⊗1_{D_e}⊗|g₋)(g₊|.
- **Virtual invariance** (A:181–188): B_v and B_e are invariant under V_e⊗R'_e ("one can check"), hence the PEPS is not injective.
- **G-injectivity definition** (A:1273): a partition such that each A_Γ has a pseudo-inverse with A_Γ^{(−1)}A_Γ=∫dg V_{∂Γ}(g); stated there for discrete G.
- **"Proof" of G-injectivity** (A:191–209) — a sketch:
  - Take Γ on which A is injective, with orthonormal basis φ_i of the range and virtual preimages φ̃_i; U_Γ(g)φ_i=Σ_j u_{ji}(g)φ_j with u_{ji}(g)=(φ̃_j|V_{∂Γ}(g)|φ̃_i).
  - Γ excludes the gauge spaces on ∂Γ; Γ° is the interior; each v∈ΔΓ=Γ∖Γ° is assumed to have exactly one edge in ∂Γ (footnote: the corner case is ignored — "avoided on the hexagonal lattice but not on the square lattice").
  - Boundary vectors Φ̃_{i,{g_v}}=φ̃_i⊗|g_{v_e}) map to explicit bulk states Φ_{i,{g_v}} (A:193–199).
  - "One can show" these are orthogonal unless {g'_v}={g_v g}, with overlap u_{ii'}(g) (A:200–204).
  - Settled in Lean, corners included: `States/PEPS/GaugedRegion.lean`, `docs/paper-gaps/hvscv15_corners.tex`.
  - Conclusion: the preimage of each bulk state is its G-orbit under ⊗_{e∈∂Γ}V_e(g)⊗R'_e(g), "in line with the concept of G-injectivity" (A:205–209). No pseudo-inverse is constructed.
- **Parent Hamiltonian** (A:191, 209–228):
  - h^m_Γ=1−Σ|φ_i⟩⟨φ_i|;
  - h^{g,m}_Γ=1−Σ_i∫∏_{v∈ΔΓ}dg_v|Φ⟩⟨Φ| is a projector annihilating Ψ(B) ("we can still check");
  - 1−h^{g,m}_Γ = 𝒢_Γ[1−h^m_Γ]∏_{v∈Γ°}P_v (A:218);
  - on gauge-invariant states, h^{g,m}_Γ=𝒢_Γ[h^m_Γ]+(1−𝒫_Γ[⊗_{e∈Γ}|1⟩⟨1|]) (`eq:gaugedhamiltonian`);
  - the second term penalises flux through any plaquette in Γ; for one plaquette it is 1−∫∏dg_e|g_e⟩⟨g_e|χ^reg(∏g_e) (`eq:plaquette`), the quantum-double magnetic term, with the same ground space as the Kogut–Susskind term (asserted).
- **Filtering** preserves bond dimension and G-injectivity; filtered parent terms are e^{β/2Σℰ²}h e^{β/2Σℰ²} (A:230–234, asserted).
- **Product state → quantum double for general G**: [not in paper]. Only for ℤ₂: gauging ∏|+⟩ followed by CNOTs gives Ψ_TC⊗|+⟩ (A:253–265, the β=0 case).
- **SPT states** (A:241): only "one can check" that the prescription reproduces Ref. PhysRevB.86.115109, plus a pointer to arXiv:1412.5604 for twisted G-injectivity. No statement or proof.
- **ℤ₂ gauge–Higgs example** (A:249–283):
  - Exact: U_v(−1)=σ^x, L=R=τ^x; P_v=(1+σ^x_v∏_{e∈E_v}τ^x_e)/2; the state Ψ_{β_z,β_x} (bond dimension 4); the commuting CNOTs (matter control, gauge target) turn the Gauss law into σ^x_v=1 and give Ψ̃=∏_e e^{β_xτ^x/4}e^{β_zτ^z/4}Ψ_TC⊗|+⟩ (bond dimension 2).
  - Numerical: fidelities, the phase diagram and expectation values; the critical behaviour is "not exactly reproduced".

## 4. B — brief
- **Setting** (B:363–395): 1D chain, on-site recap with û_g^{[i]}=R_g^{[i]_l}⊗u_g⊗L_g^{[i]_r}, 𝒫_i=|G|⁻¹Σ_g û_g, and three properties:
  1. û𝒢=𝒢 and [û,Γ[O]]=0;
  2. 𝒢U_g=𝒢;
  3. Γ[O]𝒢ψ=𝒢Oψ if [O,U_g]=0.
- **MPO hypotheses** (B:450–522): finite G; injective tensors T_g with bond dimension χ_g; U_gU_h=U_{gh}, a representation only on U_e·H; assumed fusion tensors W_{g,h} with `eq:fusiontensors` and `orthoMPOG`; associativity up to ω (`eq:3cocycle`), a 3-cocycle modulo coboundaries.
- **Extra hypotheses** (B:588–633): a vector |v⟩∈ℂ^{χ_e} (`eq:vectore`) and matrices Z_g (`eq:Zmatrix`, `eq:Zmatrixdef`). Non-anomalous means a phase choice exists making ω≡1 (`3cocytriv`, `eq:trivial3ortho`, B:650–679).
- **Construction**: edge space ⊕_gℂ^{χ_g} (B:688); û_g built from T_g and two fusion tensors (`eq:locsym`, B:691–707).
- **Proved pictorially**:
  - û_{g₁}û_{g₂}=û_{g₁g₂} (B:709–773);
  - [û^{[i]}_g,û^{[i+1]}_{g'}]=0 (`eq:commU`, B:775–842), using Z_g and `3cocytriv`;
  - 𝒫=∏_i|G|⁻¹Σ_gû_g^{[i]} and 𝒢ψ=𝒫(ψ⊗_i|v⟩) (B:844–852), explicit form `eq:gaugeop`;
  - 𝒢U_g=𝒢 (`MPOgaugedinv`, B:883–988); states with U_gΨ=β_gΨ, β non-trivial, are annihilated (B:990).
- **Operators**: Γ[O]=S∘ℰ_Λ[O] (B:994–1001); compatibility `compgau` (B:1004–1008), proved in App. A for a three-site operator only (B:1654–1916).
- **Ungauging holds only up to proportionality** (B:1010–1012).
- **Normal subgroup N** (B:1015–1083): Û_gÛ_h=Û_{gh} (`eq:Uhatgrouprop`) and Û_g𝒢_N=𝒢_NU_g (`eq:UhatGNprop`), leaving a G/N symmetry; proofs at B:1919–2094. Formalized: `LGT.MPOGauging.uhat_mul`, `uhat_mul_gaugingMap`, `uhat_mul_localOp_mul_gaugingMap` (`States/MPOGauging/ResidualSymmetry.lean`).
- **Reductions and examples**: on-site case gives û_g=R_g⊗u_g⊗L_g (B:1085–1116); MPS case 𝒢ψ_A=ψ_{ÃB}, Ã=A⊗1_G (`eq:gaugedmps`, `Btensor`, B:1118–1231; for MPO symmetries `LGT.MPOGauging.gaugingMap_mulVec_mpv`, `gaugedBond_apply`, with `L` in place of the printed `L⁻¹`); quantum-double boundary MPO example (B:1233–1414).
- **Anomalous case** (B:1417–1465, 1633–1634) — an observation, not a no-go theorem:
  - with non-trivial ω, the û_g of `eq:locsym` "no longer satisfy the group product relations";
  - the alternative ǔ_g (`symop`, from `rawrels`) does satisfy ǔ_gǔ_h=ǔ_{gh}, but on a shared edge "we cannot ensure that ǔ^{[i]}_g and ǔ^{[i+1]}_h commute" (B:1459);
  - splitting the edge space makes the symmetry a tensor product ⊗_iǔ^{[i]}, so the result is a trivial gauge theory;
  - only weak statements survive: ⟨Ω|𝒢_ΩU_g|Ψ⟩=⟨Ω|𝒢_Ω|Ψ⟩ and ⟨Ω|Γ[O]𝒢_Ω|ψ⟩=⟨Ω|𝒢_ΩO|ψ⟩ (B:1469–1518).
- **Fusion-category analogue** in App. B (B:2110–2300; `gaugeCstate`: Ǒ_a𝒢_φψ=d_a𝒢_φψ).

## 5. Prerequisites from a library
- Group-averaging projector (normalized Haar or counting measure); commuting L and R regular representations (A:105–109).
- On a connected graph, the edge labels g_{v−}g_{v+}⁻¹ determine {g_v} up to global right multiplication (A:116, 200).
- Injective PEPS: parent Hamiltonian, uniqueness of the ground state, stability under blocking (A:151, 1271; cited).
- Symmetric injective PEPS ⇒ virtual (projective) representations (A:151; cited).
- G-injectivity, stability under blocking, D(G) ground-space structure (A:1273; cited).
- Unitarizability of finite-dimensional representations of compact groups (A:155).
- For B: existence of fusion tensors for injective MPO representations (B:342, 465); the cohomology class of ω (B:504–522); existence of |v⟩ and Z_g ("triple-line" representation, B:633); action tensors and L-symbols (B:530–577).

## 6. Candidate theorems
All are purely algebraic and finite-dimensional for finite G unless noted.
1. **P_v are commuting projectors; P projects onto the Gauss-invariant subspace** (A:105–109). Any graph. Asserted. Formalized for finite G (`LGT.GaugeSystem.isProj_gaugeProjector`, `Rep/GaussProjector.lean`).
2. **Explicit formula `eq:gauging`** (A:113–115). Asserted. Formalized (`LGT.GroupElement.gaugingMap_eq_sum`).
3. **G U_Λ(g)=G; the image is gauge invariant** (A:111–116). No dangling edges. Argued. Formalized (`gaugingMap_globalAction`, `gaugingMap_mem_physical`).
4. **G†G = c·∫dg U_Λ(g)** (A:116), hence the kernel is the complement of the invariants and G is injective on symmetric states. Needs a connected graph. Asserted. Formalized with the factor `|G|^{1-|V|}` on connected lattices (`ungauge_gaugingMap`, `injOn_gaugingMap`; `hvscv15_gauging_normalization.tex`).
5. **[𝒫_Γ[O],P_v]=0, 𝒫_Γ[1]=1** (A:125). Asserted. Formalized for finite G (`gaugeTwirl_one`, `commute_gaussProjector_gaugeTwirl`, `commute_gaugeProjector_gaugeTwirl`).
6. **`𝒢_Γ[O](⊗|1⟩)=c_Γ(⊗|1⟩)⊗Avg_G(O)`** and **G O = 𝒢_Γ[O] G for symmetric O** (A:129–133). Asserted. The intertwining is formalized in reduced form (`gaugingMap_apply_of_commute`, `gaugingMap_siteEnd_of_mem_invariants`); the twirl form is `operatorGauging_tmul_vacuum_of_connected` and `gaugingMap_apply_eq_operatorGauging`, with the factor |G|^{|Γ|-1} and Γ connected.
7. **Partial-trace inverse of 𝒢_Γ on symmetric operators** (A:133–137). Asserted. Formalized as a compression (`ungauge_operatorGauging_tmul_vacuum`, `injOn_operatorGauging`).
8. **Minimal-coupling formula for hopping terms** (A:237–241). Asserted. Formalized (`gaugingMap_matterHopping`).
9. **Virtual V⊗R' invariance of B_v, B_e and Ψ(B)=Gψ(A)** (A:173–188), given `eq:intertwiner`. Asserted. Formalized for finite G (`gaugedVertex_invariant`, `gaugedLink_invariant`, `gaugingMap_peps`); scope `hvscv15_gauging_normalization.tex`.
10. **Gauged injective PEPS is G-injective** (A:189–209). Hypotheses: injective region, one-boundary-edge condition, `eq:intertwiner`. Sketched. Formalized for finite G on connected regions, with the corner case (`isGInjective_blockedMap_gauged_iff`, `isGInjective_blockedMap_gauged_comp_mergeLabels`); `hvscv15_corners.tex`.
11. **Gauged parent Hamiltonian identities and the plaquette form** (A:209–228). Sketched.
12. **ℤ₂: CNOT disentangler, Gauss law → σ^x_v=1, gauged |+⟩^{⊗V} = toric code ⊗ |+⟩** (A:257–265). Exact, asserted. Formalized (`Examples/Z2GaugeHiggs.lean`); the gauged state is the generic gauging map (`LGT.Z2GaugeHiggs.gaugeAverage_vacuum_eq_gaugingMap`, `cnot_gaugingMap_plus`).
13. **B: û group law and neighbour commutation under ω≡1 plus |v⟩, Z_g** (B:709–842). Pictorial proof.
14. **B: 𝒢U_g=𝒢 and compatibility `compgau`** (B:883–1008, App. A). Proved pictorially, three-site case only.
15. **B: G/N residual symmetry** (B:1073–1083). Proved in appendix. Formalized for MPO symmetries (`States/MPOGauging/ResidualSymmetry.lean`) and for on-site symmetries of a finite group on any lattice (`residualAction_mul`, `residualAction_gaugingMap`, `residualAction_gauge_gaugingMap`) (`gk22_onsite_scope.tex`).
16. **B: on-site reduction and gauged-MPS tensor** (B:1085–1231). Proved pictorially. Formalized on the ring for on-site symmetries (`LGT.MPS.gaugingMap_mpv`, `gaugingMap_mpv_of_intertwine`), with `V_g⁻¹V_h` in place of the action tensors and L-symbols.

## 7. Imprecisions and likely gaps
- **Normalization of G†G** (A:116). [not in paper] With an orthonormal |g⟩ and normalized counting measure, G†G=|G|^{1−|V|}Π_triv on a connected graph. With delta-normalized |g⟩ the factor is |G|^{|E|−|V|+1}, exact only on trees. The same constant affects A:129–137 and "G†Gψ=ψ" (A:118). B concedes only "∝" (B:1011).
- **Compact Lie groups**: |1⟩∉L²(G), δ(g−1) and X_v are formal (A:101, 171, 227). Only finite G is rigorous as written.
- **Connectedness** of Λ (for G†G) and of Γ (for a single-g average in A:131) is unstated. [not in paper] For disconnected Γ the average is per component.
- **Projective V_e** (A:151): then V_e⊗R'_e is projective, which the G-injectivity definition does not address.
- **u_{ji}(g)=(φ̃_j|V_{∂Γ}(g)|φ̃_i)** (A:191) implicitly needs A_Γ isometric, or a dual basis, and is sensitive to the V(g) versus V(g⁻¹) convention.
- **The G-injectivity argument** (A:193–209): relies on "one can show", on the excluded corner case (which fails on the square lattice per the footnote), and on an implicit requirement that boundary vertices be linked by edges inside Γ (A:200). It gives a fibre description on a spanning set, not the pseudo-inverse identity of A:1273.
- **Two different definitions of injectivity**: "exists a region" (A:151) versus "partition" (A:1271).
- **A:218–221** drops ∏P_v "safely", so equality holds only on gauge-invariant states. The plaquette claim assumes "all edges oriented similarly" (A:227).
- **Figure reference**: Ψ(B) is cited as panel (g) at A:173 but the caption labels it (f) (A:159).
- **B**: nearly all proofs are diagrams. û_e and U_e are projectors, not identities, so 𝒫 projects inside a subspace. The prefactor of S (B:1001) is ambiguous. `compgau` is shown only for three sites. Existence of |v⟩ and Z_g is an assumption. The anomaly "obstruction" is not a theorem.
