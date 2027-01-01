# Extraction notes: arXiv:2410.18947v2, arXiv:1511.08426v2

Reading notes on the sources `Papers/2410.18947/main.tex` (A) and `Papers/1511.08426/GIPEPS.tex` (B) (fetch with `scripts/fetch_papers.py`), made as preparation for the formalization. Line numbers refer to those files. These notes are not verified: items marked "[my observation]", "[my derivation]" or "[not in paper]" are the reader's own, and every claim must be checked against the source before a Lean statement or a paper-gap note relies on it.

**Files.** A = `/home/user/lgtlean/Papers/2410.18947/main.tex` (1178 lines; the only text file; `figures/*.tex` are TikZ diagrams, read only to fix leg conventions; the only appendix is graph definitions, L1058–1170). B = `/home/user/lgtlean/Papers/1511.08426/GIPEPS.tex`. "L" = line.

Key finding: A never invokes the Fundamental Theorem of PEPS/MPS. Its proofs use only left inverses of injective blocked tensors, a self-contained "Fundamental Lemma", and one cited lemma (union of injective regions).

## 1. A — setting
- **Graph:** arbitrary oriented graph Γ=(V,E), E⊆V×V, no loops, double or antiparallel edges (A L643–645, L1083–1088). Finite graph and finite dimension are not stated [implicit]. Example: square lattice on a torus (L304–308).
- **PEPS:** A_v ∈ ⊗_{o∈E_v^o} V_o ⊗ H_v ⊗ ⊗_{t∈E_v^t} V_t^*, Ψ = tr_E ⊗A_v (L642–664). One space per edge, no bond matrices.
- **gPEPS** (L755–805, `eq:27`): PEPS on the barycentric subdivision Γ_b (`def:barycentric`, `eq:7`, L1157–1169). Matter H_v on vertices, gauge H_e on edges. Half-edges e^o=(o(e),e), e^t=(e,t(e)); B_e ∈ V_{e^t}⊗H_e⊗V_{e^o}^*.
- **Gauge invariance** (L811–830): representations U_v on H_v and L_e, R_e on H_e (homomorphisms to GL, footnote L325–327; not unitary, not regular). Û_v := ⊗_{e∈E_v^o} R_e ⊗ U_v ⊗ ⊗_{e∈E_v^t} L_e, and Û_v(g)Ψ=Ψ for all g, v. Exact invariance ("disregarding static charges", L335). [L_e,R_e]=0 is required only in the example (L332–333).
- **Group:** "finite, or compact Lie" appears only in the example (L325); Section 6 says only Rep G. The proofs use no property of G [my observation, not in paper].
- **Tensor hypotheses:**
  - `def:inj-nbhd` (L836–852): e has invertible neighborhoods if there are disjoint subgraphs Λ^o, Λ^t ⊆ Γ_b∖{e} with o(e)∈Λ^o, t(e)∈Λ^t and injective blocked tensors.
  - Blocked injectivity (`lem:blocking`, L701–728): the map from all boundary virtual spaces (including both ends of "internal boundary" edges of non-full subgraphs) to ⊗_{v∈V′}H_v is injective.
  - Edge tensors are "assumed LRI" (L945, L994, L1045). `def:lri` (L201–229): left-injective = V_t→V_o⊗H injective; right-injective = V_o^*→H⊗V_t^* injective; unital = Σx_iB^i=1 (needs V_o=V_t).
  - Single A_v are not assumed injective.
- **Scope:** one fixed graph and state; tensors may vary by site (L351–355); no family and no translation invariance.

## 2. A — statements
- **Remark** (L230–232): injective ⇒ unital ⇒ LRI. No proof.
- **Lemma `lem:injective`** (L245–257; proof L258–269): for injective T, T contracted with B on an incoming leg is injective ⇔ B left-injective (`eq:6`); on an outgoing leg ⇔ B right-injective (`eq:22`). Tool: inverse of T (`eq:25`).
- **Lemma `lem:fundamental`** (L532–574; proof L575–632):
  - Hypotheses: A_L, A_R injective MPS tensors; X≠0 arbitrary, closing the ring A_L–B–A_R–X, possibly with extra open legs.
  - (a) If B is right-injective and (U_L⊗L) on (A_L, B) fixes the ring state (`eq:19`), with U_L, L invertible, then there is a unique invertible V_L with L·B = B with V_L^{-1} on its V_o leg.
  - (b) If B is left-injective and (R⊗U_R) on (B, A_R) fixes the state (`eq:20`), then there is a unique invertible V_R with R·B = B∘V_R on its V_t leg.
  - Proof: invert A_R and B·A_R to get `eq:21`, defining V_L (`eq:18`); re-insert and invert A_L, A_R to get `eq:1`; uniqueness from right-injectivity; invertibility via `eq:2`.
  - Called "a slightly stronger variation of the Fundamental Theorem of injective MPS" [Molnár et al., arXiv:1804.04964] (L150–151, L530), but the proof is self-contained.
- **Lemma `lem:union-injective`** (L740–745): Γ_1, Γ_2 injective regions ⇒ Γ_1∪Γ_2 injective. No proof; "rephrasing [1804.04964, Lemma 4]" (L738).
- **Theorem `thm:1`** (L853–870; proof L871–938): Ψ_Γ(A,B) gauge-invariant and e has invertible neighborhoods ⇒ there exist representations V_{e^o}, V_{e^t} with L_e(g)B_e = B_e with V_{e^t}(g)^{-1} on the V_{e^t} leg, and R_e(g)B_e = B_e∘V_{e^o}(g).
  - Proof: "WLOG" Λ^{t/o} are full, connected and contain all Γ_b-neighbours of t(e)/o(e) other than e (L872–876). Junk Λ^j is the full subgraph on the remaining vertices. Ψ is a ring T_{Λ^t}–B_e–T_{Λ^o}–T_{Λ^j}; apply `lem:fundamental`.
  - Homomorphism property comes from uniqueness, argued only in the example (L456–459).
- **Theorem `thm:2`** (L955–971; proof L972–997): if all edges at v have invertible neighborhoods, then U_v(g)∘A_v = A_v∘(⊗_{f∈E_v^o} V_{f^o}^{-1}(g) ⊗ ⊗_{e∈E_v^t} V_{e^t}(g)), with A_v: ⊗V_{f^o}^*⊗⊗V_{e^t}→H_v.
  - Proof: Λ_{v_0} := ∪_{e∈E^t_{v_0}}Λ^o_e ∪ ∪_{f∈E^o_{v_0}}Λ^t_f is injective by `lem:union-injective`; invert it (`eq:8`); move L, R to virtual legs by `thm:1`; invert the incident B's "assumed LRI".
- **Corollary** (unlabelled, L1011–1025): Ψ_Γ(A) normal on a "big enough" Γ, B_e unital, gPEPS gauge-invariant ⇒ all intertwiner relations. Proof: definition of "big enough" plus `thm:2`.
- **Corollary** (unlabelled, L1026–1041): normal PEPS with U_v(g)Ψ=Ψ for all v on a big enough Γ ⇒ U_v(g)∘A_v = A_v. Proof: gPEPS with B=𝟙, trivial H_e.
- No propositions. Square-lattice example: L304–486 (`eq:local-sym`, `eq:11`, `eqB`, `eq:13`). Demonstration: L488–526.
- **Logical order:** `eq:25` → `lem:injective` → `lem:fundamental` → `thm:1` → (+`lem:union-injective`) `thm:2` → corollaries.

## 3. A — relation to earlier work
- **Kull–Molnár–Zohar–Cirac:** only "previously addressed … for MPS; we aim at extending their results to higher dimensions, arbitrary lattices, geometries or graphs" (L113, L138–139, L363–366). No comparison of hypotheses is given. New hypotheses named: injectivity after blocking (L142), LRI edge tensors and invertible neighborhoods (L1045). Any detailed 1D comparison is [not in paper].
- **Zohar–Burrello:** `eqB` and `eq:13` "can be recognised as the symmetry conditions … [ZB] … guarantee a construction of a gauge-invariant PEPS; here we prove the opposite direction" (L486; also L133–135, L526). A does not re-prove sufficiency.

## 4. B — construction (no theorem environments anywhere)
- **Setting:** 2D square lattice, translation invariant, boundaries neglected (B L76, L255). G "finite or Lie"/compact Lie (L83, L204, L774). Unitary right Θ_g and left Θ̃_g.
- **Matter space:** span|jm⟩; Θ_g|jm⟩=D^j_{nm}(g)|jn⟩ (`grouptransformation`, L112–114); Θ̃_g|jm⟩=D^j_{mn}(g)|jn⟩ (L131–133).
- **Link space:** |jmn⟩=|jm⟩⊗|jn⟩ (L150–166), group-element basis via `FTrans` (L189–193); Θ acts on n, Θ̃ on m (L155–161). Truncation = keeping a subset of irreps (L176, L334, L439).
- **Global step:** fiducial |A(x)⟩=A^p_{lrud}|p⟩|lrud⟩ (`phindef`, L250–253); maximally entangled bonds |H⟩, |V⟩ (`Hstate`, `Vstate`, L260–267); |ψ⟩=⟨{HV}|Φ(A)⟩. Bond invariance Θ̃^rΘ^{l†}|H⟩=|H⟩ (`eqinv`, L291–298). Vertex condition `eqsym1` (L306–311): Θ^p_g|A⟩ = Θ^{l†}_gΘ̃^r_gΘ̃^u_gΘ^{d†}_g|A⟩. Global invariance verified at L316–322.
- **Gauging:** link fiducial |B(x,k)⟩=B^p_{ab}|p⟩|ab⟩ (`eqBten`, L352–355), two bond projections per link (L366–370).
  - Gauss operator `GaussOp` (L393–400): Θ_g(x)=Θ^p(x)Θ̃^{L†}(x,1)Θ̃^{D†}(x,2)Θ^R(x−e_1,1)Θ^U(x−e_2,2).
  - Link conditions `eqsym2` (L403–411): Θ̃^{L/D}_g|B⟩=ϑ^{l/d}_g|B⟩ and Θ^{R/U}_g|B⟩=ϑ̃^{r/u}_g|B⟩.
  - Local invariance `Lsym` verified at L414–432 from `eqsym1`, `eqsym2` and bond invariance.
- **Solutions:** B=β^{j}δδδδ (`eqBten2`, L434–437; "straightforward", unproved, called "general"). Clebsch–Gordan vertex tensor `CGtensor` (L325–329), shown to satisfy `eqsym1` in `app:A` (L789–866) via Clebsch–Gordan series, completeness and unitarity.
- **Other content:** unified C tensor (`eqCdef`, `eqsym3`, L446–489); degeneracy spaces and F-moves (`sec:Apr`, L515–561).
- **Examples:** bosonic U(1) (L336–337, L443–444); fermionic PEPS (`sec:fermions`, L576–765) for U(1) with E∈{0,±1}, SU(2) with j∈{0,½}, and j_max=1; double point groups "should be possible" (L718).
- **Beyond direct verification:** nothing. No injectivity, no converse, no uniqueness.

## 5. Prerequisites
1. An injective tensor has a left inverse (A `eq:25`).
2. Contraction of blocked tensors over a vertex partition of Γ_b reproduces Ψ (A L886–900).
3. A `lem:injective`.
4. Union of two injective regions, possibly overlapping or non-full, is injective (A L740–745 = [1804.04964, Lemma 4]) — the only imported PEPS result.
5. Tensor products and restrictions of injective maps (to justify "full, connected").
6. For the corollaries: normality ⇒ disjoint injective regions around every edge; "normal" is undefined on general graphs in A.
7. Barycentric subdivision and the boundary definitions (A L1117–1169).

## 6. Candidate theorems
1. `lem:injective` — proved.
2. `lem:fundamental` (a), (b), with uniqueness and invertibility — proved.
3. `thm:1`, including the homomorphism property — proved modulo the gaps in §7.
4. `thm:2` — proved modulo the gaps.
5. Corollary on normal A with unital B — sketch only. Formalized with the source's hypotheses (`exists_intertwiners_of_gaugeOp_eq_of_isNormal`), normal and big enough defined by `IsNormal`/`IsBigEnough` (local fix `bgmpzc24_big_enough.tex`, resolved); the form for invertible neighbourhoods is `exists_intertwiners_of_gaugeOp_eq_of_unital`.
6. Corollary on local onsite symmetry ⇒ U_v A_v=A_v — proved from `thm:2`. A direct form (an injective region containing all neighbours of v but not v) is [not in paper]. Formalized from `thm:2` (`vertexTensor_invariant_of_onsite_symmetry`); for a normal state on a big enough graph, `vertexTensor_invariant_of_onsite_symmetry_of_isNormal`.
7. Sufficiency on arbitrary oriented graphs: `thm:1` and `thm:2` relations for any invertible V(g) ⇒ gauge invariance. B proves the square-lattice case (L414–432); the graph version is [not in paper].
8. Global version: B L316–322 — proved. Formalized (`network_global_invariant`; gauged form `gaugeOp_const_gpeps`, `gaugeOp_const_eq_noncommProd`).
9. `eqBten2` satisfies `eqsym2` — unproved in B. A's finite-group B=Σ_{g,h}|gh⟩⊗|g)(h| with U(g)=Q(L⊗L⊗R^†⊗R^†)Q^† (A L516–524) is asserted, not proved.
10. `CGtensor` satisfies `eqsym1` — proved in B `app:A`.
11. `lem:union-injective` — cited only.

## 7. Imprecisions and formalization gaps
- **LRI missing from theorem statements.** `thm:1` and `thm:2` omit it, though the proofs need it. Tracing the legs [my derivation]: `thm:1` needs B_e right-injective for L and left-injective for R; `thm:2` needs right-injective B_e for incoming e and left-injective B_f for outgoing f.
- **Typo:** A L584 says "left-injective" where the hypothesis and L612, L625 use right-injective.
- **The "WLOG" at A L872–876 is not justified by `def:inj-nbhd`.** The gauge operator at t(e) acts on every incident edge-vertex, so those must lie in Λ^t. Adding one is fine under LRI. But if it already lies in Λ^o it must be removed, and `lem:injective` does not give injectivity after removal (caption L945–950 asserts it). The definition needs strengthening.
- **`thm:2` proof:**
  - Says "every e∈E" (L973) versus "edges at v" in the statement.
  - Asserts Λ_{v_0} contains no Γ_b-neighbour of v_0 (L1005–1006); the definition forces only v_0∉Λ_{v_0}.
  - "Tracing out the remaining degrees of freedom" needs the remainder ≠0.
- **Nonvanishing:** `thm:1` needs T_{Λ^j}≠0 (X≠0 in the lemma); Ψ≠0 is never assumed.
- **Dual action:** "V^{-1}(g)" on V_{f^o}^* in `thm:2` means the transpose (contragredient) action; fixed only by the diagrams.
- **Lie groups:** continuity of V is not discussed. The V's are unique only under LRI.
- **Corollaries:** "normal" and "big enough" are informal; unital forces V_{e^o}=V_{e^t}. The formalization takes invertible neighbourhoods (with the far-region correction) as the definition of big enough; unital is used only through LRI.
- **Example orientation:** caption says "left to right" (A L294–295), but Û_v (L343–347) and `eq:11` put R on the left/top edges.
- **Demonstration:** |gh⟩ is ambiguous (group product or |g⟩|h⟩).
- **B conventions:**
  - Θ̃_g as written acts by D(g)^T (an anti-homomorphism); g↦Θ̃_g^† is the homomorphism entering `GaussOp`.
  - B's "right" Θ^R sits on incoming links, where A has L_e [my matching].
- **B typos:** "dim(g)" (L191), D^J for D^K (L818), |C(n)⟩ (L481).
- **B scope:** untruncated compact groups give infinite-dimensional spaces (1/√D, L261); multiplicity-free Clebsch–Gordan coefficients are implicit in `app:A`; the fermionic sections lie outside the tensor-product setting. Formalized without truncation when all sums are finite (`LGT.PEPS.rowGaugeOp_gpeps`), for `U(1)` (`LGT.PEPS.U1.integerState_invariant`) and `SU(2)` with all spins (`LGT.PEPS.SU2CG.gpeps_cgTensor_rowInvariant`). The states with square-summable coefficients are physical vectors of the `ℓ²` space (`LGT.PEPS.l2State_mem_physicalL2_iff`); criteria in `LGT.PEPS.U1.memℓp_integerState_iff` and `LGT.PEPS.SU2CG.memℓp_spinState_iff`.
